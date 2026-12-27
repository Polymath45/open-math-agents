"""Verify the certificate ruling out 29 terms, with the standard library.

Run 'python verify_upper.py' with upper28.txt in this script's directory.
The certificate has 29 rows of weights, one row (2,3,5,7) per term,
followed by pairs (carry mask, potential). Bit i of a mask is c[i+1]-c[i].
"""
from pathlib import Path

L = 29
rows = [[int(z) for z in line.split()] for line in
        Path(__file__).with_name("upper28.txt").read_text().splitlines()]
weights = rows[:L]
potential = dict(rows[L:])
assert all(len(w) == 4 for w in weights)
assert all(sum(column) == 0 for column in zip(*weights))
assert potential[0] == 0 and len(potential) == 124

# Build the table of scores by factoring each nonzero digit.
def score(i, digit):
    assert 1 <= digit <= 9
    v = 0
    for p, coeff in zip((2, 3, 5, 7), weights[i]):
        while digit % p == 0:
            digit //= p
            v += coeff
    assert digit == 1
    return v


def encode(c):
    assert c[0] == 0
    diff = [y-x for x,y in zip(c,c[1:])]
    assert all(z in (0,1) for z in diff)
    return sum(z << i for i,z in enumerate(diff))


def decode(mask):
    c = [0]
    for i in range(L-1):
        c.append(c[-1] + ((mask >> i) & 1))
    assert encode(c) == mask
    return c


def verify():
    ordinary = terminal = strict = 0
    for mask, value in potential.items():
        c = decode(mask)
        for d in range(1,10):
            for s in range(10):
                t = [c[i]+d+i*s for i in range(L)]
                if any(z % 10 == 0 for z in t):
                    continue
                nxt = encode([z // 10 for z in t])
                cost = sum(score(i,z % 10) for i,z in enumerate(t))
                delta = cost + value - potential[nxt]
                assert delta <= 0
                if mask == 0 and s > 0:
                    assert delta < 0
                    strict += 1
                ordinary += 1
        # After all digits of the initial term have been consumed, the
        # step has also ended because it is at most the initial term.
        # A carry reaching 10 would give a zero digit at some term.
        if c[-1] < 10:
            cost = sum(score(i, max(1,z)) for i,z in enumerate(c))
            assert cost + value <= 0
            terminal += 1
    print(ordinary, "ordinary transitions,", terminal, "valid endings,",
          strict, "strict departures")


if __name__ == '__main__':
    verify()
