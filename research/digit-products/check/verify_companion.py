"""Verify that arbitrary-step progressions of equal nonzero digit product
have maximum length 28. Use Python 3 with verify_upper.py, upper28.txt,
extend28.txt and cycle28.txt in the same directory.

The lower certificate is a circulation. It proves existence without writing
out an Euler tour of astronomical length. Its step has no requirement to
equal the common digit product. It does not exhibit a run of that length.
"""
from collections import Counter
from pathlib import Path

import verify_upper as upper


def read_rows(name):
    return [list(map(int, line.split())) for line in
            Path(__file__).with_name(name).read_text().splitlines()]


def extension():
    """Check the extra phase if n has fewer decimal digits than p."""
    extra = dict(read_rows('extend28.txt'))
    assert len(extra) == 27
    transitions = endings = 0
    for phase in (upper.potential, extra):
        for mask, value in phase.items():
            c = upper.decode(mask)
            if phase is extra and c[-1] < 10:
                # Both numbers exhausted. Each remaining nonzero quotient
                # is now a single digit. Quotient zero gives factor one.
                cost = sum(upper.score(i,max(1,z)) for i,z in enumerate(c))
                assert cost + value <= 0
                endings += 1
            # At every such place p has not run out, so each n+ip with
            # i >= 1 still has a digit. The initial term contributes 1.
            for s in range(10):
                t = [z+i*s for i,z in enumerate(c)]
                if any(z % 10 == 0 for z in t[1:]):
                    continue
                nxt = upper.encode([z // 10 for z in t])
                cost = sum(upper.score(i,t[i] % 10) for i in range(1, 29))
                delta = cost + value - extra[nxt]
                assert delta <= 0
                if phase is upper.potential and mask == 0 and s > 0:
                    assert delta < 0
                transitions += 1
    print(transitions, 'extra transitions and', endings, 'extra endings')


def factors(digit):
    assert 1 <= digit <= 9
    for prime in (2,3,5,7):
        count = 0
        while digit % prime == 0:
            digit //= prime
            count += 1
        yield count
    assert digit == 1


def circulation():
    """Verify balanced carries, reachability and all prime-exponent sums."""
    incoming, outgoing = Counter(), Counter()
    arcs = []
    total = [[0]*4 for i in range(28)]
    nonzero_step = False
    for mask, d, s, count in read_rows('cycle28.txt'):
        assert 1 <= d <= 9 and 0 <= s <= 9 and count > 0
        nonzero_step |= s > 0
        assert 0 <= mask < 2**27
        c = upper.decode(mask)[:28]
        t = [z + d + i*s for i,z in enumerate(c)]
        nxt = upper.encode([u // 10 for u in t])
        outgoing[mask] += count
        incoming[nxt] += count
        arcs.append((mask,nxt))
        for i,z in enumerate(t):
            for j,power in enumerate(factors(z % 10)):
                total[i][j] += count * power
    assert nonzero_step and incoming == outgoing
    assert all(v == total[0] for v in total)
    seen = {0}
    for _ in range(len(incoming)):
        seen.update(y for x,y in arcs if x in seen)
    assert seen == set(incoming)
    print(len(arcs), 'arcs,', len(seen), 'states,', sum(outgoing.values()),
          'digit columns in an Euler circuit')
    print('Common prime exponents', *total[0])


if __name__ == '__main__':
    upper.verify()
    extension()
    circulation()
