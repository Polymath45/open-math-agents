"""Independent check using only the Python standard library. Run with python3 verify.py."""
import math
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Run without -O to enable assertions.")
from verify_companion import upper, extension, circulation

def product(x):
    return math.prod(int(c) for c in str(x))

def nine():
    text = (Path(__file__).resolve().parents[1] / "DigitProducts" / "Nine.lean").read_text()
    def number(key):
        return int(re.search(rf"^def {key} : ℕ := ([0-9]+)$", text, re.M).group(1))
    n, p = number("start"), number("step")
    assert 0 < p <= n
    S = 2**900 * 3**340 * 7**72
    Q = 2**359 * 3**232 * 5**59 * 7**52
    assert p == 10**59 * S
    prefix = "7"*20 + "9"*54 + "8"*141
    suffix = "8"*59
    assert len(str(n)) == 769 and len(str(p)) == 553
    B = (n // 10**59) % 10**495
    for i in range(9):
        x = B + i*S
        assert len(str(x)) == 495 and product(x) == Q
        assert str(n + i*p) == prefix + str(x) + suffix
        assert product(n + i*p) == p
    assert product(n-p) != p and product(n+9*p) != p
    print("Verified 9 terms, 769 digits in the start and 553 in the step.")

if __name__ == "__main__":
    nine()
    upper.verify()
    extension()
    circulation()
    print("All checks passed.")
