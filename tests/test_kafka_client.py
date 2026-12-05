import struct
import unittest
from unittest.mock import patch

from pg_failover_verify.kafka_client import (
    API_VERSIONS, KafkaClient, KafkaError, ProtocolError, Reader, Record, crc32c,
    decode_batches, encode_batch, encode_request, read_response,
)


def pack(fmt, *values):
    return struct.pack(">" + fmt, *values)


def string(value):
    return pack("h", len(value)) + value.encode("ascii")


def topic_response(partition_bytes, topic="orders"):
    return pack("i", 1) + string(topic) + pack("i", 1) + partition_bytes


class WireSocket:
    def __init__(self, response):
        self.response = response
        self.sent = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        return None

    def recv(self, length):
        size = min(length, 2)
        data, self.response = self.response[:size], self.response[size:]
        return data

    def sendall(self, data):
        self.sent = data


class KafkaWireTests(unittest.TestCase):
    def invoke(self, api, response, method, *, correlation=1):
        client = KafkaClient("bootstrap", 9092, client_id="fov")
        client._leaders["orders"] = {0: ("leader", 9092)}
        wire = WireSocket(pack("ii", len(response) + 4, correlation) + response)
        with patch("pg_failover_verify.kafka_client.socket.create_connection", return_value=wire) as connect:
            result = method(client)
        size, actual_api, version, actual_correlation = struct.unpack(">ihhi", wire.sent[:12])
        self.assertEqual((size, actual_api, version, actual_correlation),
                         (len(wire.sent) - 4, api, API_VERSIONS[api], correlation))
        self.assertEqual(wire.sent[12:17], string("fov"))
        return result, wire.sent[17:], connect.call_args.args[0]

    def test_api_versions_golden_request_and_fragmented_response(self):
        self.assertEqual(encode_request(18, 0, 1, "fov", b""),
                         bytes.fromhex("0000000d00120000000000010003666f76"))
        versions, body, node = self.invoke(18, pack("hihhhhhh", 0, 2, 0, 0, 11, 18, 0, 4),
                                           lambda client: client.api_versions())
        self.assertEqual(versions, {0: (0, 11), 18: (0, 4)})
        self.assertEqual(body, b"")
        self.assertEqual(node, ("bootstrap", 9092))

    def test_metadata_without_rack_or_controller_fields(self):
        response = pack("ii", 1, 1) + string("leader") + pack("i", 9092)
        response += pack("ih", 1, 0) + string("orders") + pack("ihiiiiii", 1, 0, 0, 1, 1, 1, 1, 1)
        result, body, _ = self.invoke(3, response, lambda client: client.metadata("orders"))
        self.assertEqual(body, pack("i", 1) + string("orders"))
        self.assertEqual(result, {0: ("leader", 9092)})

    def test_produce_acks_all_and_magic_two_batch_with_crc32c(self):
        response = topic_response(pack("ihqq", 0, 0, 45, -1)) + pack("i", 0)
        result, body, node = self.invoke(0, response, lambda client: client.produce("orders", 0, [(b"k", b"v")]))
        self.assertEqual(result, 45)
        self.assertEqual(node, ("leader", 9092))
        self.assertEqual(body[:8], pack("hhi", -1, -1, 5000))
        reader = Reader(body[8:])
        self.assertEqual((reader.read("i"), reader.text(), reader.read("i"), reader.read("i")), (1, "orders", 1, 0))
        batch = reader.take(reader.read("i"))
        reader.finish()
        self.assertEqual(decode_batches(batch), [Record(0, b"k", b"v")])

    def test_record_batch_with_two_keys_and_broker_assigned_base(self):
        self.assertEqual(crc32c(b"123456789"), 0xE3069283)
        wire = encode_batch([(b"\x00", b"one"), (None, None)], timestamp_ms=1)
        self.assertEqual(wire[12:17], b"\xff\xff\xff\xff\x02")
        logged = pack("q", 100) + wire[8:]
        self.assertEqual(decode_batches(logged), [Record(100, b"\x00", b"one"), Record(101, None, None)])
        self.assertEqual(decode_batches(logged, start_offset=101), [Record(101, None, None)])
        corrupt = logged[:-1] + bytes([logged[-1] ^ 1])
        with self.assertRaisesRegex(ProtocolError, "CRC32C"):
            decode_batches(corrupt)
        with self.assertRaises(ProtocolError):
            decode_batches(logged[:-7])

    def test_list_offsets_uses_v1_timestamp_and_scalar_offset(self):
        response = topic_response(pack("ihqq", 0, 0, -1, 46))
        result, body, _ = self.invoke(2, response, lambda client: client.list_offsets("orders", 0, -2))
        self.assertEqual(result, 46)
        self.assertEqual(body, pack("i", -1) + topic_response(pack("iq", 0, -2)))

    def test_fetch_reads_v4_aborted_array_and_record_bytes(self):
        batch = encode_batch([(None, b"test")], timestamp_ms=10)
        batch = pack("q", 14) + batch[8:]
        response = pack("i", 0) + topic_response(pack("ihqqii", 0, 0, 15, -1, -1, len(batch)) + batch)
        result, body, _ = self.invoke(1, response, lambda client: client.fetch("orders", 0, 14))
        self.assertEqual(result, (15, [Record(14, None, b"test")]))
        self.assertEqual(body, pack("iiiib", -1, 250, 1, 1048576, 0)
                         + topic_response(pack("iqi", 0, 14, 1048576)))

    def test_manual_offset_commit_schema(self):
        response = topic_response(pack("ih", 0, 0))
        with patch.object(KafkaClient, "coordinator", return_value=("coord", 9092)):
            result, body, host = self.invoke(8, response, lambda client: client.commit_offsets("g", "orders", {0: 15}))
        self.assertIsNone(result)
        self.assertEqual(host, ("coord", 9092))
        self.assertEqual(body, string("g") + pack("ihq", -1, 0, -1)
                         + topic_response(pack("iqh", 0, 15, 0)))

    def test_offset_fetch_schema_including_top_level_error(self):
        response = topic_response(pack("iqhh", 0, -1, -1, 0)) + pack("h", 0)
        with patch.object(KafkaClient, "coordinator", return_value=("coord", 9092)):
            result, body, _ = self.invoke(9, response, lambda client: client.fetch_offsets("g", "orders", [0]))
            with self.assertRaisesRegex(KafkaError, "OffsetFetch error 14"):
                self.invoke(9, pack("ih", 0, 14), lambda client: client.fetch_offsets("g", "orders", [0]))
        self.assertEqual(result, {0: -1})
        self.assertEqual(body, string("g") + topic_response(pack("i", 0)))

    def test_find_group_coordinator_schema(self):
        response = pack("hi", 0, 1) + string("coord") + pack("i", 9092)
        result, body, _ = self.invoke(10, response, lambda client: client.coordinator("g"))
        self.assertEqual(result, ("coord", 9092))
        self.assertEqual(body, string("g"))

    def test_rejects_truncated_or_wrong_correlation_and_bad_varint(self):
        for response in (pack("ii", 4, 9), pack("ii", 8, 1), pack("i", -1)):
            with self.subTest(response=response), self.assertRaises(ProtocolError):
                read_response(WireSocket(response), 1)
        with self.assertRaises(ProtocolError):
            Reader(b"\xff" * 5).varint()
