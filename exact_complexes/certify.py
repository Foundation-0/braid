"""Produce (--make) or check (default) one canonical certificate on stdin."""

import re
import sys
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
from pathlib import Path

if __package__:
    from .geometry import diameter_counts, geometry_claims
    from .hodge import hodge_claims
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from geometry import diameter_counts, geometry_claims
    from hodge import hodge_claims


MAX_BYTES = 65536
NUMBER = re.compile(rb"-?[0-9]{1,37}(?:/[0-9]{1,37})?")


def number(token):
    if not NUMBER.fullmatch(token):
        raise ValueError("invalid number")
    value = Q(token.decode("ascii"))
    if str(value).encode("ascii") != token:
        raise ValueError("noncanonical rational")
    return value


def integer(x, lo, hi):
    if x.denominator != 1 or not lo <= x <= hi:
        raise ValueError("integer outside bounds")
    return int(x)


def grid(values, limit):
    scale = lcm(*(x.denominator for x in values))
    if scale > limit or any(abs(x) * scale > limit for x in values):
        raise ValueError("grid too large")


def encode(tag, fields):
    if any(type(v) not in (int, Q) for v in fields):
        raise ValueError("inexact field")
    return (tag + " " + " ".join(map(str, fields)) + "\n").encode("ascii")


def fields(raw):
    if type(raw) is not bytes or len(raw) > MAX_BYTES or not raw.endswith(b"\n"):
        raise ValueError("expected one bounded LF record")
    tag, *tokens = raw[:-1].split(b" ")
    if tag not in (b"H", b"L", b"G", b"K", b"A", b"D") or len(tokens) < 1 or len(tokens) > 1024:
        raise ValueError("bad tag or field count")
    return tag.decode("ascii"), [number(t) for t in tokens]


@lru_cache(maxsize=4)
def _counts(m):
    return tuple(diameter_counts(m))


def compute(tag, values):
    if tag == "D":
        return 1, list(_counts(integer(values[0], 1, 4)))
    if tag in ("H", "L"):
        if len(values) < 2:
            raise ValueError("missing face count")
        n = integer(values[0], 1, 6)
        f = integer(values[1], n, (1 << n) - 1)
        end = 2 + f + n
        if len(values) < end:
            raise ValueError("missing faces or colours")
        faces = [integer(x, 1, (1 << n) - 1) for x in values[2:2+f]]
        colors = [integer(x, 0, 2) for x in values[2+f:end]]
        chains = None
        if tag == "L":
            count = 3 * sum(s.bit_count() == 2 for s in faces)
            chains = values[end:end+count]
            grid(chains, 10000)
            end += count
        return end, hodge_claims(faces, colors, chains)
    if tag == "A":
        b = integer(values[0], 2, 4)
        end = 1 + (b + 3) * (b + 2) // 2
        grid(values[1:end], 100)
    else:
        end = 10
        grid(values[:end], 10000)
    return end, geometry_claims(tag, values[:end])


def make(raw):
    tag, values = fields(raw)
    end, claims = compute(tag, values)
    if len(values) != end:
        raise ValueError("wrong payload length")
    return encode(tag, values + claims)


def verify(raw):
    try:
        tag, values = fields(raw)
        end, claims = compute(tag, values)
        return values[end:] == claims
    except (ValueError, ZeroDivisionError):
        return False


def main():
    raw = sys.stdin.buffer.read(MAX_BYTES + 1)
    if sys.argv[1:] == ["--make"]:
        try:
            sys.stdout.buffer.write(make(raw))
            return 0
        except (ValueError, ZeroDivisionError):
            pass
    elif len(sys.argv) == 1 and verify(raw):
        print("ACCEPT")
        return 0
    print("REJECT")
    return 1


if __name__ == "__main__":
    sys.exit(main())
