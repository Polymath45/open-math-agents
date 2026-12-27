"""Search for a nine-term arithmetic progression with equal digit products.

Tested with Python 3.12, NumPy 2.3.5, SciPy 1.17.0 and g++.
Run from this directory, with about 1 GiB of RAM available.

    g++ -std=c++17 -march=native -Ofast -fPIC -shared merge_nine.cpp -o merge_nine.so
    OPENBLAS_NUM_THREADS=1 python find_nine.py > result.json

Floating point guides candidate selection. The final check evaluates the
digit product of each term with ordinary Python integers. Different numerical
libraries can change the chosen witness. Increase the seed range in main()
if needed.
"""
import ctypes as ct
import json
import math
import random
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

S = 2**900 * 3**340 * 7**72
L = 9
# Rows map digits to exponent vectors for primes 2, 3, 5, 7.
V = np.array([(0,0,0,0), (0,0,0,0), (1,0,0,0), (0,1,0,0), (2,0,0,0),
              (0,0,1,0), (1,1,0,0), (0,0,0,1), (3,0,0,0), (0,2,0,0)],
             dtype=np.int32)


def sample_columns(step):
    """Choose a carry path with approximately balanced products.

    Each column is a row of the resulting matrix, each term a column.
    Forward/backward weights evaluate an exponential family on the
    paths, tilted to equalize the expected prime exponents. We also
    reward columns with exactly one adjacent transition of size one.
    They can be edited independently at the end.
    """
    digits = list(map(int, str(step)[::-1])) + [0]
    n = len(digits)
    zero = (0,) * L
    src = {zero: 0}
    types, layers = {}, []
    for k, digit in enumerate(digits):
        edges, nxt = [], {}
        for carry, v in src.items():
            ds = [i * digit + carry[i] for i in range(L)]
            for a in set(range(1, 10)).difference(-b % 10 for b in ds):
                out = tuple((a + b) // 10 for b in ds)
                if k == n - 1 and out != zero:
                    continue
                j = nxt.setdefault(out, len(nxt))
                col = tuple((a + b) % 10 for b in ds)
                g = types.setdefault(col, len(types))
                edges.append((v, j, g))
        assert nxt
        src = nxt
        layers.append(edges)

    D = np.array(list(types))
    X = V[D]
    X = (X - X.mean(axis=1, keepdims=True)) * [1., 1.25, 2., 2.]
    X = X.reshape((len(types), -1))
    dy = np.abs(np.diff(D, axis=1))
    bonus = (dy.sum(axis=1) == 1) * (dy @ np.array([14,9,1,0,0,1,9,14]))
    r = max(max(x, y) for layer in layers for x, y, g in layer) + 1
    U, J, G, valid = np.zeros((4, n, max(map(len, layers))), dtype=np.int32)
    for k, layer in enumerate(layers):
        for z, (u, j, g) in enumerate(layer):
            U[k,z], J[k,z], G[k,z], valid[k,z] = u, j, g, 1

    def evaluate(theta, draw=False):
        # F and T are forward and backward messages. Normalize every
        # layer to keep all calculations within floating-point range.
        H = np.exp(X @ theta + bonus)[G] * valid
        F = np.zeros((n+1, r))
        F[0, 0] = 1
        Z = np.empty(n)
        for k in range(n):
            den = np.bincount(J[k], weights=H[k] * F[k, U[k]], minlength=r)
            Z[k] = den.sum()
            F[k+1] = den / Z[k]
        if draw:
            state, columns = 0, []
            for k in reversed(range(n)):
                w = H[k] * F[k, U[k]] * (J[k] == state)
                z = np.searchsorted(np.cumsum(w), random.random() * w.sum())
                columns.append(D[G[k,z]])
                state = U[k,z]
            return np.array(columns)
        T = np.zeros((n+1, r))
        T[n, 0] = 1
        for k in reversed(range(n)):
            T[k] = np.bincount(U[k], weights=H[k] * T[k+1, J[k]],
                               minlength=r) / Z[k]
        weight = H * F[np.arange(n)[:,None], U] * T[np.arange(1,n+1)[:,None], J] / Z[:, None]
        freq = np.bincount(G.ravel(), weights=weight.ravel(), minlength=len(types))
        return np.log(Z).sum(), freq @ X

    fit = minimize(evaluate, np.zeros(X.shape[1]), method='L-BFGS-B',
                   jac=True, options={'maxiter': 100})
    return lambda: evaluate(fit.x, draw=True)


def reserve(D):
    """Group single transitions by cut and sign. Keep at most 14 per cut."""
    y = np.diff(D, axis=1)
    ok = np.abs(y).sum(axis=1) == 1
    groups, centers = [], []
    for cut in range(L-1):
        g = np.flatnonzero(ok & (y[:,cut] == 1))
        h = np.flatnonzero(ok & (y[:,cut] == -1))
        while len(g) + len(h) > 14:
            if len(g) > len(h):
                g = g[:-1]
            else:
                h = h[:-1]
        groups.append((g, h))
        centers.append(np.array([0., .49, 0., 0.]) * (len(g) - len(h)))
    return groups, np.array(centers)


# Additive encoding of four coordinates for dictionary lookup.
# For the reserved columns the absolute value of each component is <=42.
key = np.array([1, 2**12, 2**24, 2**36], dtype=np.int64)
moves = np.diff(V[1:], axis=0) @ key


@lru_cache(maxsize=None)
def catalog(npos, nneg):
    """All achievable exponent differences at a single cut."""
    if npos + nneg == 0:
        return {0: b''}
    if nneg:
        old, options = catalog(npos, nneg-1), -moves
    else:
        old, options = catalog(npos-1, 0), moves
    choices = {int(z): bytes([j+1]) for j,z in enumerate(options)}
    return {row+w: digits+t for row,digits in old.items() for w,t in choices.items()}


def anchor_path():
    # Reserve many independent controls, spread across the eight cuts.
    random.seed(19)
    draw = sample_columns(S)
    best, score = None, -math.inf
    for _ in range(50):
        D = draw()
        groups, _ = reserve(D)
        value = sum(math.log2(1 + len(x) + len(y)) for x,y in groups)
        if value > score:
            score, best = value, D
    return best


def options(D):
    """Add a common offset to all nine integers in this decimal block.

    Build the offset from the low end. Reject a choice as soon as a digit
    is zero. At the end take its unique signed representative that causes
    no carry into the next block, if it exists.
    """
    x = np.zeros(1, dtype=np.int64)
    v = 1
    for i,d in enumerate(D[::-1]):
        carry = (a[:, None] + x[None, :]) // v if i else 0
        a = (a if i else 0) + d * v
        rem = d[:, None] + carry
        ok = np.ones((10, len(x)), dtype=bool)
        for j in range(L):
            ok &= (rem[j] + np.arange(10)[:, None]) % 10 != 0
        s,t = np.where(ok)
        x = x[t] + v*s
        v *= 10
        if len(x) > 500000:
            return None
    x = np.where(x + a.max() < v, x, x-v)
    x = x[(x + a.min() >= 0) & (x + a.max() < v)]
    y = x[:, None] + a[None, :]
    powers = 10**np.arange(len(D)-1, -1, -1)
    return ((y[:, None, :] // powers[None, :, None]) % 10).astype(np.int8)


def split(D, controls):
    """Cut the free columns into blocks having roughly 2**11 choices."""
    taken = np.zeros(len(D), dtype=bool)
    taken[np.concatenate([v for gh in controls for v in gh])] = True
    parts = []
    i = 0
    while i < len(D):
        if taken[i]:
            i += 1
            continue
        j = i
        while j < len(D) and not taken[j] and j-i < 15:
            nxt = options(D[i:j+1])
            if nxt is None:
                break
            j += 1
            block = nxt
            if len(block) >= 2**11:
                break
        assert j > i and np.any(np.all(block == D[i:j], axis=(1,2)))
        parts.append((i, j, block))
        i = j
    return parts


def tilted_distribution(X, h):
    """Balance the expected total log-prime exponents of the free blocks.

    Each family of alternatives gets a softmax distribution. Minimize
    the sum of its log normalizers plus the reserved columns' estimated
    contribution. The gradient is the imbalance in expected exponents.
    """
    W = np.array([1., 1.25, 2., 2.])
    H = np.cumsum(np.vstack([np.zeros(4), h]), axis=0)
    target = (H - H.mean(axis=0, keepdims=True)) * W
    centered = [((x - x.mean(axis=1, keepdims=True))*W).reshape((len(x),-1))
                for x in X]

    def objective(theta, get_probs=False):
        value = target.ravel() @ theta
        grad = target.ravel()
        probabilities = []
        for d in centered:
            w = d @ theta
            m = w.max()
            p = np.exp(w-m)
            s = p.sum()
            p /= s
            probabilities.append(p)
            value += m + np.log(s)
            grad = grad + p @ d
        return probabilities if get_probs else (value, grad)

    fit = minimize(objective, np.zeros(36), method='L-BFGS-B', jac=True,
                   options={'maxiter': 100})
    return objective(fit.x, True)


def setup():
    D = anchor_path()
    controls, h = reserve(D)
    parts = split(D, controls)
    X = [V[z].sum(axis=1) for i,j,z in parts]
    probs = tilted_distribution(X, h)
    # Partition into 16 groups with nearly equal Shannon entropy.
    entropy = [-(p * np.log2(p + 1e-300)).sum() for p in probs]
    total = np.zeros(16)
    groups = [[] for _ in range(16)]
    for k in np.argsort(entropy)[::-1]:
        j = total.argmin()
        total[j] += entropy[k]
        groups[j].append(k)
    return D, controls, parts, X, probs, groups


# C++ handles the large pairwise list intersections. All arrays passed to it
# are contiguous. A row is 32 signed 16-bit integers.
lib = ct.CDLL(str(Path(__file__).with_name('merge_nine.so').resolve()))
lib.merge2.argtypes = [ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p,
                      ct.c_int] + [ct.c_void_p]*4 + [ct.c_int, ct.c_void_p, ct.c_void_p]
lib.finalpair.argtypes = [ct.c_int, ct.c_int] + [ct.c_void_p]*6


def encode(x):
    # Use an invertible integer transformation of the four exponents.
    # For the first coordinate the values on digits 1 to 9 are
    # 0,1,2,2,2,3,3,3,4, so adjacent digits change it by 0 or 1.
    d = np.diff(x, axis=-2)
    return np.concatenate([d @ np.array([1,2,2,3]), d[...,3],
                           d[...,2], d[...,1]], axis=-1).astype(np.int16)


def choices(g,h):
    """Free-block targets canceled by the controls at this cut."""
    table = catalog(len(g), len(h))
    d = (np.array(list(table))[:, None] + key.sum()*128) // key % 4096 - 128
    vals = np.column_stack([d @ np.array([1,2,2,3]), d[:,3], d[:,2], d[:,1]])
    return {tuple(-x): v for x,v in zip(vals, table.values())}


def merge(x, y, index, target, mean, variance, cap):
    idx = np.array(index, dtype=np.int32)
    mu = np.array(mean, dtype=np.float32)
    w = (1 / (.7 + variance)).astype(np.float32)
    w[idx] = 0
    parents = np.empty((cap,2), dtype=np.int32)
    rows = np.empty((cap,32), dtype=np.int16)
    n = lib.merge2(len(x), len(y), x.ctypes.data, y.ctypes.data,
                   len(idx), idx.ctypes.data, target.ctypes.data, mu.ctypes.data,
                   w.ctypes.data, cap, parents.ctypes.data, rows.ctypes.data)
    return rows[:n], parents[:n]


def last(x, y, targets):
    sizes = np.array([len(d) for d in targets], dtype=np.int32)
    cuts = np.argsort(sizes).astype(np.int32)
    values = np.zeros((sizes.sum(),32), dtype=np.int16)
    n = 0
    for j,group in enumerate(targets):
        for v in group:
            values[n,j::8] = v
            n += 1
    result = np.zeros(2, dtype=np.int32)
    found = lib.finalpair(len(x), len(y), x.ctypes.data, y.ctypes.data,
                          cuts.ctypes.data, sizes.ctypes.data,
                          values.ctypes.data, result.ctypes.data)
    if found:
        return result


def run(data, seed, sample=390000, cap=220000):
    np.random.seed(seed)
    D, controls, parts, X, probs, groups = data
    K = [encode(x) for x in X]
    choices_idx, rows = [], []
    for group in groups:
        r = np.zeros((sample,32), dtype=np.int16)
        indices = []
        for j in group:
            if len(probs[j]) == 1:
                r += K[j][0]
                continue
            b = np.searchsorted(np.cumsum(probs[j]),
                                np.random.random(sample)).astype(np.int32)
            indices.append((j,b))
            r += K[j][b]
        rows.append(r)
        choices_idx.append(indices)

    # For every cut fix the first coordinate. For the three cuts with
    # fewest choices, fix the second coordinate too. Select modal targets.
    tabs = [choices(g,h) for g,h in controls]
    fix = np.argsort([len(t) for t in tabs])[:3]
    target = np.zeros(32)
    targets = []
    for i,t in enumerate(tabs):
        e,f = Counter((x[0],x[1]) for x in t).most_common()[0][0]
        t1 = {g:v for g,v in t.items() if g[0] == e and (i not in fix or g[1] == f)}
        targets.append(t1)
        target[i::8] = np.mean(list(t1), axis=0)

    # Merge 16 lists into 8, then 4, then 2. Each stage imposes a few
    # integer constraints. Distribute each target among pairs in proportion
    # to variance, carrying rounding errors to the next pair.
    stages = [[1,3,6], [0,4,7], [2,5] + list(8+fix)]
    back = []
    for idx in stages:
        mu = np.array([x.mean(axis=0) for x in rows])
        var = np.array([x.var(axis=0) for x in rows])
        total = mu.sum(axis=0)
        totvar = var.sum(axis=0)
        err = np.zeros(32)
        out, prev = [], []
        for i in range(0, len(rows), 2):
            v = var[i] + var[i+1]
            mean = mu[i] + mu[i+1] + (target-total)*(v+1)/(totvar+len(rows)//2)
            t = np.rint(mean+err).astype(np.int16)
            err += mean-t
            r,z = merge(rows[i], rows[i+1], idx, t, mean, v, cap)
            if not len(r):
                return None
            out.append(r)
            prev.append(z)
        rows = out
        back.append(prev)

    p = last(rows[0], rows[1], targets)
    if p is None:
        return None
    end = rows[0][p[0]] + rows[1][p[1]]
    if any(tuple(end[n::8]) not in targets[n] for n in range(8)):
        return None
    for level in back[::-1]:
        p = np.concatenate([prev[i] for prev,i in zip(level,p)])
    done = D.copy()
    for pairs,r in zip(choices_idx,p):
        for j,arr in pairs:
            i,k,mats = parts[j]
            done[i:k] = mats[arr[r]]
    for n,(g,h) in enumerate(controls):
        seq = targets[n][tuple(end[n::8])]
        vals = np.frombuffer(seq, dtype=np.uint8)
        done[g] = vals[:len(g),None] + (np.arange(9) > n)
        done[h] = vals[len(g):,None] + (np.arange(9) <= n)
    return done


def verify(D):
    words = [int(''.join(map(str, d))) for d in D.T]
    B = words[0]
    assert all(x == B + i*S for i,x in enumerate(words))
    products = [math.prod(map(int, str(x))) for x in words]
    Q = products[0]
    assert Q and all(p == Q for p in products)
    assert (S * 10**len(str(B))) % Q == 0
    return {'B': str(B), 'S': str(S), 'L': L}


def main():
    data = setup()
    for seed in range(123, 133):
        out = run(data, seed)
        if out is not None:
            print(json.dumps(verify(out)))
            return
    raise RuntimeError('No solution in trial seeds')


if __name__ == '__main__':
    main()
