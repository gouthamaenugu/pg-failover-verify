"""Small plaintext Kafka 3.9 wire client for the single-broker lab."""

from dataclasses import dataclass
import itertools
import socket
import struct
import time


API_VERSIONS = {
    18: 0,  # ApiVersions
    3: 0,   # Metadata
    0: 3,   # Produce
    2: 1,   # ListOffsets
    1: 4,   # Fetch
    10: 0,  # FindCoordinator
    8: 2,   # OffsetCommit
    9: 2,   # OffsetFetch
}
MAX_FRAME = 64 * 1024 * 1024
EARLIEST, LATEST = -2, -1


class ProtocolError(ValueError):
    pass


class KafkaError(RuntimeError):
    def __init__(self, api, code):
        super().__init__(f"Kafka {api} error {code}")
        self.code = code


def _check_error(api, code):
    if code:
        raise KafkaError(api, code)


def _pack(fmt, *values):
    return struct.pack(">" + fmt, *values)


def _text(value):
    if value is None:
        return _pack("h", -1)
    encoded = value.encode("utf-8")
    return _pack("h", len(encoded)) + encoded


def _array(items):
    entries = list(items)
    return _pack("i", len(entries)) + b"".join(entries)


def _topic(topic, partitions):
    return _array([_text(topic) + _array(partitions)])


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    @property
    def remaining(self):
        return len(self.data) - self.pos

    def take(self, length):
        if length < 0 or length > self.remaining:
            raise ProtocolError("truncated or invalid Kafka field")
        start = self.pos
        self.pos += length
        return self.data[start:self.pos].tobytes()

    def read(self, fmt):
        layout = struct.Struct(">" + fmt)
        values = layout.unpack(self.take(layout.size))
        return values[0] if len(values) == 1 else values

    def text(self):
        length = self.read("h")
        return None if length == -1 else self.take(length).decode("utf-8")

    def count(self, nullable=False):
        count = self.read("i")
        if count == -1 and nullable:
            return 0
        if not 0 <= count <= self.remaining:
            raise ProtocolError("invalid Kafka array count")
        return count

    def int_array(self):
        return [self.read("i") for _ in range(self.count())]

    def varint(self, bits=32):
        unsigned = 0
        for shift in range(0, bits, 7):
            byte = self.read("B")
            unsigned |= (byte & 127) << shift
            if not byte & 128:
                if unsigned >= 1 << bits:
                    break
                return (unsigned >> 1) ^ -(unsigned & 1)
        raise ProtocolError("invalid Kafka varint")

    def varbytes(self):
        length = self.varint()
        return None if length == -1 else self.take(length)

    def finish(self):
        if self.remaining:
            raise ProtocolError("unexpected trailing Kafka data")


def _varint(value, bits=32):
    if not -(1 << (bits - 1)) <= value < 1 << (bits - 1):
        raise ValueError("Kafka varint is out of range")
    unsigned = (value << 1) ^ (value >> (bits - 1))
    data = bytearray()
    while unsigned >= 128:
        data.append((unsigned & 127) | 128)
        unsigned >>= 7
    data.append(unsigned)
    return bytes(data)


def _varbytes(value):
    return _varint(-1) if value is None else _varint(len(value)) + value


def _crc_table():
    table = []
    for byte in range(256):
        for _ in range(8):
            byte = (byte >> 1) ^ (0x82F63B78 if byte & 1 else 0)
        table.append(byte)
    return table


_CRC32C = _crc_table()


def crc32c(data):
    checksum = 0xFFFFFFFF
    for byte in data:
        checksum = (checksum >> 8) ^ _CRC32C[(checksum ^ byte) & 0xFF]
    return checksum ^ 0xFFFFFFFF


@dataclass(frozen=True)
class Record:
    offset: int
    key: bytes | None
    value: bytes | None


def encode_batch(records, *, timestamp_ms):
    """Encode non-idempotent, uncompressed magic 2 records."""
    encoded = []
    for delta, (key, value) in enumerate(records):
        record = b"\0" + _varint(0, 64) + _varint(delta) + _varbytes(key) + _varbytes(value) + b"\0"
        encoded.append(_varint(len(record)) + record)
    if not encoded:
        raise ValueError("cannot produce an empty Kafka batch")
    body = _pack("hiqqqhii", 0, len(encoded) - 1, timestamp_ms, timestamp_ms,
                 -1, -1, -1, len(encoded)) + b"".join(encoded)
    batch = _pack("ibI", -1, 2, crc32c(body)) + body
    return _pack("qi", 0, len(batch)) + batch


def decode_batches(data, *, start_offset=0):
    batches = Reader(data)
    records = []
    while batches.remaining:
        base_offset, batch_size = batches.read("qi")
        header = Reader(batches.take(batch_size))
        _, magic, checksum = header.read("ibI")
        if magic != 2:
            raise ProtocolError("unsupported Kafka record version")
        body = header.take(header.remaining)
        if crc32c(body) != checksum:
            raise ProtocolError("Kafka record batch CRC32C mismatch")
        batch = Reader(body)
        attributes, last_delta, _, _, _, _, _, count = batch.read("hiqqqhii")
        if attributes & 0x37 or not 0 <= count <= batch.remaining or last_delta < 0:
            raise ProtocolError("unsupported or invalid Kafka record batch")
        previous_delta = -1
        for _ in range(count):
            item = Reader(batch.take(batch.varint()))
            item.read("b")
            item.varint(64)
            delta = item.varint()
            if not previous_delta < delta <= last_delta:
                raise ProtocolError("Kafka record offsets out of order")
            previous_delta = delta
            key, value = item.varbytes(), item.varbytes()
            count_headers = item.varint()
            if not 0 <= count_headers <= item.remaining:
                raise ProtocolError("invalid Kafka record header count")
            for _ in range(count_headers):
                item.take(item.varint())
                item.varbytes()
            item.finish()
            if base_offset + delta >= start_offset:
                records.append(Record(base_offset + delta, key, value))
        batch.finish()
    return records


def encode_request(api, version, correlation, client_id, body):
    request = _pack("hhi", api, version, correlation) + _text(client_id) + body
    if len(request) > MAX_FRAME:
        raise ProtocolError("Kafka request too large")
    return _pack("i", len(request)) + request


def _recv_exact(sock, length):
    response = bytearray()
    while len(response) < length:
        chunk = sock.recv(length - len(response))
        if not chunk:
            raise ProtocolError("Kafka closed an incomplete response")
        response.extend(chunk)
    return bytes(response)


def read_response(sock, correlation):
    size = struct.unpack(">i", _recv_exact(sock, 4))[0]
    if not 4 <= size <= MAX_FRAME:
        raise ProtocolError("invalid Kafka response length")
    response = Reader(_recv_exact(sock, size))
    if response.read("i") != correlation:
        raise ProtocolError("Kafka correlation ID mismatch")
    return response


def _partition(response, topic, partition):
    if (response.count() != 1 or response.text() != topic or
            response.count() != 1 or response.read("i") != partition):
        raise ProtocolError("unexpected Kafka response topic or partition")


class KafkaClient:
    """Explicit partition assignment and manual offset storage; production is never retried implicitly."""

    def __init__(self, host="localhost", port=9092, *, timeout=8, client_id="pg-failover-verify"):
        self.bootstrap = (host, port)
        self.timeout = timeout
        self.client_id = client_id
        self._ids = itertools.count(1)
        self._leaders = {}

    def _request(self, api, body=b"", *, address=None):
        correlation = next(self._ids) % (2**31)
        packet = encode_request(api, API_VERSIONS[api], correlation, self.client_id, body)
        with socket.create_connection(address or self.bootstrap, self.timeout) as sock:
            sock.sendall(packet)
            return read_response(sock, correlation)

    def api_versions(self):
        response = self._request(18)
        _check_error("ApiVersions", response.read("h"))
        versions = {}
        for _ in range(response.count()):
            api, minimum, maximum = response.read("hhh")
            versions[api] = (minimum, maximum)
        response.finish()
        return versions

    def metadata(self, topic):
        response = self._request(3, _array([_text(topic)]))
        brokers = {}
        for _ in range(response.count()):
            node_id = response.read("i")
            brokers[node_id] = (response.text(), response.read("i"))
        if response.count() != 1:
            raise ProtocolError("unexpected Metadata topic count")
        error_code, topic_name = response.read("h"), response.text()
        _check_error("Metadata", error_code)
        if topic_name != topic:
            raise ProtocolError("unexpected Metadata topic")
        leaders = {}
        for _ in range(response.count()):
            error_code, partition, leader = response.read("hii")
            _check_error("Metadata partition", error_code)
            response.int_array()  # replicas
            response.int_array()  # ISR
            if leader not in brokers:
                raise ProtocolError("partition leader missing from Metadata")
            leaders[partition] = brokers[leader]
        response.finish()
        self._leaders[topic] = leaders
        return leaders.copy()

    def _leader(self, topic, partition):
        if topic not in self._leaders:
            self.metadata(topic)
        return self._leaders[topic][partition]

    def produce(self, topic, partition, records):
        batch = encode_batch(records, timestamp_ms=time.time_ns() // 1_000_000)
        body = _text(None) + _pack("hi", -1, 5000)
        body += _topic(topic, [_pack("ii", partition, len(batch)) + batch])
        response = self._request(0, body, address=self._leader(topic, partition))
        _partition(response, topic, partition)
        code, offset, _, _ = response.read("hqqi")
        _check_error("Produce", code)
        response.finish()
        if offset < 0:
            raise ProtocolError("invalid Produce offset")
        return offset

    def list_offsets(self, topic, partition, timestamp=LATEST):
        body = _pack("i", -1) + _topic(topic, [_pack("iq", partition, timestamp)])
        response = self._request(2, body, address=self._leader(topic, partition))
        _partition(response, topic, partition)
        code, _, offset = response.read("hqq")
        _check_error("ListOffsets", code)
        response.finish()
        return offset

    def fetch(self, topic, partition, offset, *, max_wait_ms=250, max_bytes=1024 * 1024):
        body = _pack("iiiib", -1, max_wait_ms, 1, max_bytes, 0)
        body += _topic(topic, [_pack("iqi", partition, offset, max_bytes)])
        response = self._request(1, body, address=self._leader(topic, partition))
        response.read("i")  # throttle time
        _partition(response, topic, partition)
        code, high_watermark, _ = response.read("hqq")
        _check_error("Fetch", code)
        for _ in range(response.count(nullable=True)):
            response.read("qq")  # aborted transactions are unsupported by the lab producer
        length = response.read("i")
        records = [] if length == -1 else decode_batches(response.take(length), start_offset=offset)
        response.finish()
        return high_watermark, records

    def coordinator(self, group):
        response = self._request(10, _text(group))
        code, _ = response.read("hi")
        _check_error("FindCoordinator", code)
        address = (response.text(), response.read("i"))
        response.finish()
        return address

    def commit_offsets(self, group, topic, offsets):
        # Generation -1 selects Kafka's simple/manual offset management.
        body = _text(group) + _pack("i", -1) + _text("") + _pack("q", -1)
        body += _topic(topic, (_pack("iq", p, at) + _text("") for p, at in sorted(offsets.items())))
        response = self._request(8, body, address=self.coordinator(group))
        if response.count() != 1 or response.text() != topic:
            raise ProtocolError("unexpected OffsetCommit topic")
        partitions = set()
        for _ in range(response.count()):
            partition, code = response.read("ih")
            _check_error("OffsetCommit", code)
            if partition in partitions:
                raise ProtocolError("duplicate OffsetCommit partition")
            partitions.add(partition)
        response.finish()
        if partitions != offsets.keys():
            raise ProtocolError("incomplete OffsetCommit response")

    def fetch_offsets(self, group, topic, partitions):
        partitions = set(partitions)
        body = _text(group) + _topic(topic, (_pack("i", p) for p in sorted(partitions)))
        response = self._request(9, body, address=self.coordinator(group))
        offsets = {}
        for _ in range(response.count()):
            if response.text() != topic:
                raise ProtocolError("unexpected OffsetFetch topic")
            for _ in range(response.count()):
                partition, offset = response.read("iq")
                response.text()  # consumer metadata
                _check_error("OffsetFetch partition", response.read("h"))
                if partition in offsets:
                    raise ProtocolError("duplicate OffsetFetch partition")
                offsets[partition] = offset
        _check_error("OffsetFetch", response.read("h"))
        response.finish()
        if offsets.keys() != partitions:
            raise ProtocolError("incomplete OffsetFetch response")
        return offsets
