"""Exact certification: every self-dual threshold function of d variables has deficiency 1/m, m integer.
Usage: python certify_small.py d processes (refuses to run under -O). Run d = 1, ..., 9 in turn: a function with a
dummy variable is a function of d-1 variables and is certified there, not here.
Floating-point LP only guesses; every accepted fact is re-checked in integers.

Canonical functions = those with a weight vector 0 <= w_1 <= ... <= w_d (the sorted cone). Each has a
representative in the open cone 0 < w_1 < ... < w_d. Two representatives are joined by a generic path in
the open cone, crossing one wall w(S) = w(comp S) at a time. At a crossing the outgoing winner S is
shift-minimal, because every lower neighbour already scores strictly below half. So flipping every
shift-minimal winner of every accepted table reaches all canonical functions, provided each rejected
table is proved to have no weight vector in the sorted cone.
  accepted f : integers w, k with 2w(S) - sum(w) >= k on every winning S, q = (sum(w)+k)/2 = m*k with m
               integer, and, if w_1 > 0, a rational polyplex on {w(S) = q} whose sums over alpha_i = 1
               are all 1. Cover w/q and polyplex both weigh 2 - 1/m, so the deficiency is 1/m exactly.
  rejected f : integers y >= 0, not all 0, on winning sets with every suffix sum of
               sum y_S (2*1_S - 1) <= 0. Then f is infeasible IN THE SORTED CONE. (It may still be a
               threshold function in another variable order; that order is not canonical.)
"""
import sys, time
from multiprocessing import Pool
import numpy as np
import scipy
import flint
from flint import fmpz_mat
from scipy.optimize import linprog
if not __debug__: sys.exit('assertions are disabled; refusing to run')
d = int(sys.argv[1]); P = int(sys.argv[2]); N = 2**d; full = N - 1
X = ((np.arange(N)[:, None] >> np.arange(d)) & 1).astype(np.int64); SG = 2*X - 1
O = np.zeros((d, d))
for i in range(d-1): O[i, i] = 1; O[i, i+1] = -1
O[d-1, 0] = -1
DOWN = []
for i in range(d-1):
    m = np.nonzero((X[:, i+1] == 1) & (X[:, i] == 0))[0]; DOWN.append((m, m - 2**(i+1) + 2**i))
m = np.nonzero(X[:, 0] == 1)[0]; DOWN.append((m, m-1))

def shiftmin(f):
    ok = f.copy()
    for m, t in DOWN: ok[m] &= ~f[t]
    return np.nonzero(ok)[0]

def exact(A, b):
    """Rational solution of A y = b (full column rank) as (integers, common denominator), or None."""
    A = fmpz_mat([[int(v) for v in r] for r in A]); b = fmpz_mat([[int(v)] for v in b]); T = A.transpose()
    try: y = (T*A).solve(T*b)
    except ZeroDivisionError: return None
    n, den = y.numer_denom()
    n = [int(n[i, 0]) for i in range(n.nrows())]; den = int(den)
    return ([-v for v in n], -den) if den < 0 else (n, den)

def basic(Aeq, beq, Aub=None):
    """Vertex of {y>=0, Aeq y = beq, Aub y <= 0} guessed by HiGHS, then solved exactly."""
    k = Aeq.shape[1]
    r = linprog(np.zeros(k), A_eq=Aeq, b_eq=beq, A_ub=Aub, b_ub=None if Aub is None else np.zeros(len(Aub)), method='highs-ds')
    if r.status != 0: return None
    s = np.nonzero(r.x > 1e-9)[0]; A = Aeq[:, s]; b = list(beq)
    if Aub is not None:
        t = np.abs(Aub @ r.x) < 1e-9; A = np.vstack([A, Aub[t][:, s]]); b += [0]*int(t.sum())
    e = exact(A, b)
    return None if e is None else (s, e[0], e[1])

def work(b):
    f = np.unpackbits(np.frombuffer(b, np.uint8))[:N].astype(bool); M = shiftmin(f)
    r = linprog(np.ones(d), A_ub=np.vstack([-SG[M], O]), b_ub=np.r_[-np.ones(len(M)), np.zeros(d)], method='highs-ds')
    if r.status == 2:
        suf = np.array([[SG[s, i:].sum() for s in M] for i in range(d)])
        c = basic(np.ones((1, len(M)), int), [1], suf)
        assert c is not None, 'no Farkas guess'
        s, y, den = c
        assert min(y) >= 0 and sum(y) > 0 and all(f[M[j]] for j in s), 'Farkas sign'
        assert all(sum(int(suf[i, j])*v for j, v in zip(s, y)) <= 0 for i in range(d)), 'Farkas suffix'
        return 'no', None, None
    assert r.status == 0 and np.isfinite(r.x).all() and np.abs(r.x).max() < 10**6, 'LP guess'
    k = next((k for k in range(1, 13) if np.abs(k*r.x - np.rint(k*r.x)).max() < 1e-7), None)
    assert k is not None, 'weights guess'
    w = np.rint(k*r.x).astype(np.int64); T = int(w.sum()); v = X @ w      # true weights are w/k
    assert (w >= 0).all() and (np.diff(w) >= 0).all() and (2*v[f] - T >= k).all() and f.sum() == N//2, 'weights'
    assert (T + k) % (2*k) == 0, 'guessed quota is not an integer: inspect by hand'
    q = (T + k)//2                                                          # quota q/k = m
    if w[0] > 0:
        t = np.nonzero(v == q)[0]; c = basic(X[t].T, [1]*d); assert c is not None, 'no polyplex guess'
        s, y, den = c
        assert den > 0 and min(y) >= 0 and all(sum(c for j, c in zip(s, y) if X[t[j], i]) == den for i in range(d)), 'polyplex'
        # = cover weight T/q = 2 - k/q = 2 - 1/m, with cover w/q
        assert sum(y)*q == T*den, 'weight'
    out = []
    for s in M:
        if 0 < s < full:
            g = f.copy(); g[s] = False; g[full-s] = True
            out.append(np.packbits(g).tobytes())
    return 'yes', (q//k, w[0] > 0, w.tolist(), k), out

if __name__ == '__main__':
    t0 = time.time(); b0 = np.packbits(X[:, d-1] == 1).tobytes(); seen = {b0}; front = [b0]
    yes = ess = no = 0; best = (0, None, None)
    with Pool(P) as p:
        while front:
            new = []
            for kind, r, out in p.imap_unordered(work, front, chunksize=32):
                if kind == 'no': no += 1; continue
                yes += 1
                if r[1]: ess += 1; best = max(best, (r[0], r[2], r[3]))
                for b in out:
                    if b not in seen: seen.add(b); new.append(b)
            front = new
    assert yes + no == len(seen)
    print(f"d={d} canonical={yes} without_dummy={ess} rejected_in_sorted_cone={no} "
          f"largest_m_without_dummy={best[0]} attained_by={best[1]}/{best[2]} COMPLETED {time.time()-t0:.0f}s", flush=True)
