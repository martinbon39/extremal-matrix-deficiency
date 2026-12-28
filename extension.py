"""The extension lemmas, checked from the definitions on (d,n) = (10,3) and (11,2). Exact, standard library.
For every zero entry an explicit polydiagonal of the enlarged matrix is built and its sums are checked."""
from fractions import Fraction as F
from itertools import product
L = [39, 35, 29, 25, 25, 17, 12, 8, 3, 3]; q = 99
K = {'1101000000': 4, '1100100000': 10, '1100010100': 37, '0011101100': 43, '0011110010': 3,
     '0011110001': 3, '1010100011': 21, '0110011011': 29, '1001011011': 27, '0101100111': 19}
K = {tuple(map(int, s)): v for s, v in K.items()}       # polyplex times 99


def check(cond, msg):
    if not cond: raise SystemExit("FAIL: " + msg)


def sums(P, d, n):
    t = [[0]*n for _ in range(d)]
    for a, v in P.items():
        for i, j in enumerate(a): t[i][j] += v
    return t


def certify(name, d, n, cover, plex, unit, witness):
    """cover, plex are integer multiples of 1/unit; witness(b) returns (integer weights, their unit)."""
    A = {a: sum(cover[i][j] for i, j in enumerate(a)) >= unit for a in product(range(n), repeat=d)}
    W = sum(map(sum, cover))
    check(all(v >= 0 for r in cover for v in r) and W < n*unit, "cover: no polydiagonal")
    check(all(v >= 0 and A[a] for a, v in plex.items()) and all(v <= unit for r in sums(plex, d, n) for v in r), "polyplex")
    check(sum(plex.values()) == W, "optimal")
    zeros = [a for a in A if not A[a]]
    for b in zeros:
        P, u = witness(b)
        check(all(v >= 0 and (A[a] or a == b) for a, v in P.items()), "witness support")
        check(all(v == u for r in sums(P, d, n) for v in r), "witness is a polydiagonal")
    print(f"{name}: d={d}, n={n}, {len(A)} entries, {len(zeros)} zero entries all complete to a polydiagonal; "
          f"extremal, deficiency {n - F(W, unit)}")


base = [[0, l] for l in L]
flip = lambda a: tuple(1 - x for x in a)

# order 3: new index 2 has weight 1 in direction 1 and weight 0 elsewhere
def w3(b):
    b0 = (b[0],) + tuple(0 if x == 2 else x for x in b[1:])
    P = {b: 1, flip(b0): 1}
    g = (2,) + tuple(0 if x == 2 else 2 for x in b[1:])
    P[g] = P.get(g, 0) + 1
    return P, 1
certify("order +1", 10, 3, [base[i] + [q if i == 0 else 0] for i in range(10)], {**K, (2,)*10: q}, q, w3)

# dimension 11: repeated hyperplane
def w11(b):
    return {b: 1, flip(b): 1}, 1
certify("dimension +1", 11, 2, [[2*x for x in r] for r in base] + [[0, 0]],
        {a + (j,): v for a, v in K.items() for j in (0, 1)}, 2*q, w11)
print("EXTENSION OK")
