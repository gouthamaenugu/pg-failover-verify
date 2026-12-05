"""PG18 test_decoding output and timeline ancestry for the lab workload."""

from dataclasses import dataclass
import re


_LSN = re.compile(r"[0-9A-Fa-f]{1,8}/[0-9A-Fa-f]{1,8}")
_TRANSACTION = re.compile(r"(BEGIN|COMMIT)(?: ([0-9]+))?")
_CHANGE = re.compile(r"table (.+?): (INSERT|UPDATE|DELETE|TRUNCATE):(?: (.*))?", re.S)
_MESSAGE = re.compile(r"message: transactional: ([01]) prefix: (.*?), sz: ([0-9]+) content:(.*)", re.S)
_FIELD = re.compile(r"([^\s\[]+)\[([^\]]+)\]:")
_QUOTED = re.compile(r"'((?:[^']|'')*)'", re.S)


def lsn_int(value: int | str) -> int:
    if type(value) is int and 0 <= value < 2**64:
        return value
    if isinstance(value, str) and _LSN.fullmatch(value):
        high, low = value.split("/")
        return (int(high, 16) << 32) | int(low, 16)
    raise ValueError("invalid LSN")


def format_lsn(value: int) -> str:
    position = lsn_int(value)
    return f"{position >> 32:X}/{position & 0xFFFFFFFF:X}"


def parse_history(conn_tli: int, contents: str) -> dict[int, tuple[int, int]]:
    """Convert the complete contents of a timeline's history file into fork edges."""
    if type(conn_tli) is not int or not 1 <= conn_tli < 2**32:
        raise ValueError("invalid timeline")
    entries = []
    for line in contents.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        fields = line.split(maxsplit=2)
        if len(fields) < 2 or not fields[0].isascii() or not fields[0].isdecimal():
            raise ValueError("invalid timeline history line")
        entries.append((int(fields[0]), lsn_int(fields[1])))
    if (not entries and conn_tli != 1) or (entries and entries[0][0] != 1):
        raise ValueError("missing root in timeline history")
    forks = {}
    for (parent, fork_lsn), child in zip(entries, [tli for tli, _ in entries[1:]] + [conn_tli]):
        if parent >= child or (parent in forks and fork_lsn < forks[parent][1]):
            raise ValueError("invalid timeline history order")
        forks[child] = (parent, fork_lsn)
    return forks


def originTimeline(connTimeline: int, forks: dict[int, tuple[int, int]], commitLsn: int | str) -> int:
    position = lsn_int(commitLsn)
    timeline = connTimeline
    while timeline in forks:
        parent, fork_lsn = forks[timeline]
        if not 0 < parent < timeline:
            raise ValueError("invalid timeline ancestry")
        if position > lsn_int(fork_lsn):
            break
        timeline = parent
    return timeline


@dataclass(frozen=True, order=True)
class WalReceiptId:
    sysid: str
    origin_tli: int
    commit_lsn: int
    ordinal: int

    def as_json(self) -> list:
        return [self.sysid, self.origin_tli, self.commit_lsn, self.ordinal]


@dataclass(frozen=True)
class WalChange:
    ordinal: int
    table: str
    operation: str
    data: str


@dataclass(frozen=True)
class WalMessage:
    ordinal: int
    prefix: str
    content: str


@dataclass(frozen=True)
class WalTransaction:
    xid: int
    commit_lsn: int
    entries: tuple[WalChange | WalMessage, ...]


def parse_test_decoding(rows) -> list[WalTransaction]:
    """Read complete, non-streaming SQL decoding output in order."""
    transactions = []
    active = None
    entries = []
    for lsn, xid, data in rows:
        control = _TRANSACTION.fullmatch(data)
        if control:
            action, text_xid = control.groups()
            if text_xid is not None and int(text_xid) != xid:
                raise ValueError("test_decoding XID mismatch")
            if action == "BEGIN" and active is None and xid is not None:
                active, entries = xid, []
            elif action == "COMMIT" and active == xid and active is not None:
                position = lsn_int(lsn)
                if transactions and position <= transactions[-1].commit_lsn:
                    raise ValueError("test_decoding commit LSN is out of order")
                transactions.append(WalTransaction(xid, position, tuple(entries)))
                active = None
            else:
                raise ValueError("unexpected test_decoding transaction boundary")
            continue
        message = _MESSAGE.fullmatch(data)
        if message and message[1] == "0":
            continue
        if active is None or xid != active:
            raise ValueError("test_decoding entry outside its transaction")
        change = _CHANGE.fullmatch(data)
        ordinal = len(entries)
        if change:
            entries.append(WalChange(ordinal, change[1], change[2], change[3] or ""))
        elif message and len(message[4].encode("utf-8")) == int(message[3]):
            entries.append(WalMessage(ordinal, message[2], message[4]))
        else:
            raise ValueError("unsupported test_decoding entry")
    if active is not None:
        raise ValueError("incomplete test_decoding transaction")
    return transactions


def order_payload(change: WalChange) -> dict:
    """Extract the lab table's NEW tuple, retaining PG's literal escaping rules."""
    if change.operation not in {"INSERT", "UPDATE"}:
        raise ValueError("unsupported order operation")
    data = change.data.removeprefix("old-key: ").removeprefix("new-tuple: ")
    fields = {}
    pos = 0
    while pos < len(data):
        if data.startswith(" new-tuple: ", pos):
            fields.clear()
            pos += len(" new-tuple: ")
        field = _FIELD.match(data, pos)
        if field is None:
            raise ValueError("malformed test_decoding tuple")
        pos = field.end()
        quoted = _QUOTED.match(data, pos)
        if quoted:
            value = quoted[1].replace("''", "'")
            pos = quoted.end()
        else:
            end = data.find(" ", pos)
            end = len(data) if end < 0 else end
            value, pos = data[pos:end], end
        fields[field[1]] = value
        if pos < len(data) and not data.startswith(" new-tuple: ", pos):
            if data[pos] != " ":
                raise ValueError("malformed test_decoding field separator")
            pos += 1
    return {"order_id": int(fields["order_id"]), "status": fields["status"]}


def slot_is_ready(failover, synced, temporary, invalidation_reason) -> bool:
    return failover is True and synced is True and temporary is False and invalidation_reason is None


def standby_slot_ready(conn, slot: str) -> bool:
    row = conn.execute(
        """SELECT failover, synced, temporary, invalidation_reason
           FROM pg_replication_slots WHERE slot_name = %s AND slot_type = 'logical'""", (slot,)
    ).fetchone()
    return row is not None and slot_is_ready(*row)


def independent_source_oracle(conn) -> list[dict]:
    rows = conn.execute("SELECT order_id, status FROM public.orders ORDER BY order_id").fetchall()
    return [{"order_id": order_id, "status": status} for order_id, status in rows]


def connection_history(conn) -> tuple[str, int, dict[int, tuple[int, int]]]:
    sysid, tli = conn.execute(
        """SELECT system_identifier::text,
                  ('x' || left(pg_walfile_name(pg_current_wal_insert_lsn()), 8))::bit(32)::bigint
           FROM pg_control_system()"""
    ).fetchone()
    if tli == 1:
        return sysid, tli, {}
    history = conn.execute("SELECT pg_read_file(%s)", (f"pg_wal/{tli:08X}.history",)).fetchone()[0]
    return sysid, tli, parse_history(tli, history)
