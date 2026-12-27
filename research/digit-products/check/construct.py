"""Construct a second 28-term example and check all its digits.

Use 'python3 construct.py' to check it in memory, or add a new output
directory as a positional argument to save the first term and step.
No large integer conversion, optimization software or Lean is required.
"""
from collections import defaultdict
from pathlib import Path
import sys

if not __debug__:
    sys.exit("Run without -O to enable assertions.")
from verify_upper import decode, encode


def tour():
    """Hierholzer's algorithm on the directed multigraph of carry vectors."""
    outgoing = defaultdict(list)
    count = 0
    for row in Path(__file__).with_name("compact.txt").read_text().splitlines():
        mask, d, s, m = map(int, row.split())
        assert 1 <= d <= 9 and 0 <= s <= 9 and m > 0
        c = decode(mask)[:28]
        nxt = encode([(x + d + i*s)//10 for i, x in enumerate(c)])
        outgoing[mask].extend([(nxt, 10*d + s)] * m)
        count += m
    stack, circuit = [(0, 0)], bytearray()
    while stack:
        u, label = stack[-1]
        if outgoing[u]:
            stack.append(outgoing[u].pop())
        else:
            circuit.append(label)
            stack.pop()
    assert circuit.pop() == 0 and len(circuit) == count
    circuit.reverse()
    return circuit


def main():
    columns = tour()
    # Digits of n and p, low to high, then the terminating n digit 1.
    n, p = bytearray(), bytearray()
    for t in columns:
        d, s = divmod(t, 10)
        n.append(d)
        p.append(s)
    n.append(1)
    p.append(0)
    assert any(p)
    common = None
    for i in range(28):
        carry, counts = 0, [0]*10
        for d, s in zip(n, p):
            carry, z = divmod(carry + d + i*s, 10)
            counts[z] += 1
        assert carry == 0 and counts[0] == 0
        e = (counts[2]+2*counts[4]+counts[6]+3*counts[8],
             counts[3]+counts[6]+2*counts[9], counts[5], counts[7])
        if common is None:
            common = e
        assert e == common
    print("Verified 28 terms of", len(n), "digits each.")
    print("Common exponents of 2, 3, 5, 7:", *common)
    if len(sys.argv) == 2:
        out = Path(sys.argv[1])
        out.mkdir()
        for name, digits in [("start", n), ("step", p)]:
            text = bytes(48+d for d in reversed(digits)).lstrip(b"0")
            (out/(name+".txt")).write_bytes(text + b"\n")


if __name__ == "__main__":
    main()
