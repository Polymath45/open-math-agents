"""Discover integer weights ruling out 29 terms by linear programming.

Run 'OPENBLAS_NUM_THREADS=1 python3 weights.py'. Use NumPy, SciPy, SymPy.
The LP optimum need not be unique. This script finds its own weights
independently of the published certificate. No files are required.
"""
import math
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
import sympy as sp
from sympy.polys.matrices import DomainMatrix

L = 29
V = np.array([(0,0,0,0), (0,0,0,0), (1,0,0,0), (0,1,0,0), (2,0,0,0),
              (0,0,1,0), (1,1,0,0), (0,0,0,1), (3,0,0,0), (0,2,0,0)])


def graph():
    # The second phase begins if n runs out of digits before the step.
    start = (False, (0,)*L)
    states = [start]
    index = {start: 0}
    edges = []
    for j, (tail,c) in enumerate(states):
        if max(c) < 10:
            edges.append((j, 0, c, False))  # terminal zero means no digit
        for d in (range(1) if tail else range(10)):
            for s in range(10):
                y = [v+d+i*s for i,v in enumerate(c)]
                z = tuple(x%10 for x in y)
                if 0 in z[int(d == 0):]:
                    continue
                dest = (d == 0, tuple(x//10 for x in y))
                if dest not in index:
                    index[dest] = len(states)
                    states.append(dest)
                edges.append((j, index[dest], z, j == 0 and s != 0))
    return states, edges


def matrix(states, edges):
    # Use adjacent differences of exponent vectors. This guarantees a
    # total score of zero whenever all term products coincide.
    M = np.zeros((len(edges), 4*(L-1)+len(states)+1), dtype=np.int64)
    for r,(j,k,z,strict) in enumerate(edges):
        M[r,:4*(L-1)] = np.diff(V[list(z)], axis=0).ravel()
        M[r,4*(L-1)+j] += 1
        M[r,4*(L-1)+k] -= 1
        M[r,-1] = int(strict)
    return M


def recover(M, x):
    # Identify a square system of active constraints at the LP vertex.
    # Solve it over the rationals and clear all denominators.
    active = M[np.abs(M@x) < 1e-7]
    fixed = np.abs(x) > 1-1e-7
    rows = qr(active[:,~fixed].T, pivoting=True, mode="economic")[2]
    T = active[rows[:sum(~fixed)]]
    H = DomainMatrix.from_Matrix(sp.Matrix(T[:,~fixed]))
    rhs = -(T[:,fixed]@np.rint(x[fixed]).astype(np.int64))
    y, den = H.solve_den(DomainMatrix.from_Matrix(sp.Matrix(rhs)))
    v = np.rint(x).astype(object)
    v[fixed] = [int(q)*int(den) for q in v[fixed]]
    v[~fixed] = [int(q) for q in y.to_Matrix()]
    if v[-1] < 0:
        v = -v
    v //= math.gcd(*v)
    # Final check is entirely over unbounded integers.
    assert v[-1] > 0 and max(M.astype(object)@v) <= 0
    return v


def main():
    states, edges = graph()
    M = matrix(states, edges)
    obj = np.zeros(M.shape[1])
    obj[-1] = -1
    lp = linprog(obj, A_ub=M, b_ub=np.zeros(len(M)), bounds=(-1,1),
                 method="highs-ds", options={"presolve":False})
    if not lp.success or lp.fun >= -1e-8:
        raise RuntimeError("No positive margin found")
    v = recover(M, lp.x)
    a = v[:4*(L-1)].reshape((-1,4))
    w = -np.diff(np.vstack([np.zeros(4,dtype=int), a, np.zeros(4,dtype=int)]), axis=0)
    assert not any(w.sum(axis=0))
    u = v[4*(L-1):-1]
    print(len(states), "states,", len(edges), "inequalities, certified margin", v[-1])
    print("Weights per term for primes 2, 3, 5, 7")
    for row in w:
        print(*row)
    print("Phase (0 ordinary, 1 tail), carry mask, potential")
    for (tail,c), score in zip(states, u):
        mask = sum((b-a)<<i for i,(a,b) in enumerate(zip(c,c[1:])))
        print(int(tail), mask, score-u[0])


if __name__ == "__main__":
    main()
