"""Exact check (standard library only) that Taranenko's Conjecture 3.7 (arXiv:1811.09981) is false.

Order-2 matrix A of dimension d: a_alpha = 1 iff the sum of L[i] over {i : alpha_i = 1} is >= q.
  1. exactly one of alpha, complement(alpha) is in supp(A), so adding any entry creates a diagonal;
  2. L/q covers supp(A) and has weight < 2, so A has no polydiagonal: A is extremal;
  3. the polyplex K/q lives in supp(A), has hyperplane sums <= 1 and the same weight as the cover,
     so that weight is optimal and deficiency = 2 - sum(L)/q.
"""
from fractions import Fraction
from itertools import product

EXAMPLES = [
    ([39, 35, 29, 25, 25, 17, 12, 8, 3, 3], 99,
     {'1101000000': 4, '1100100000': 10, '1100010100': 37, '0011101100': 43, '0011110010': 3,
      '0011110001': 3, '1010100011': 21, '0110011011': 29, '1001011011': 27, '0101100111': 19},
     Fraction(2, 99)),
    ([178, 157, 138, 134, 134, 107, 83, 66, 44, 38, 34, 16], 566,
     {'001011110100': 71, '110000111100': 173, '010111000010': 260, '101010001110': 59,
      '101001101001': 134, '011100100101': 85, '011010100101': 25, '100110010101': 52,
      '011001011101': 23, '101100010011': 70, '001110011011': 99, '100001111111': 78},
     Fraction(3, 566)),
]


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


for L, q, K, expected in EXAMPLES:
    d = len(L)
    supp = {a for a in product((0, 1), repeat=d) if sum(l for l, b in zip(L, a) if b) >= q}
    for a in product((0, 1), repeat=d):
        check((a in supp) != (tuple(1 - b for b in a) in supp), "antipodal pair")
    cover = Fraction(sum(L), q)
    check(cover < 2, "cover weight must be < 2")
    plex = {tuple(map(int, s)): Fraction(v, q) for s, v in K.items()}
    check(len(plex) == len(K) and all(v > 0 and a in supp for a, v in plex.items()), "polyplex support")
    for i in range(d):
        for j in (0, 1):
            check(sum(v for a, v in plex.items() if a[i] == j) <= 1, "hyperplane sum")
    check(sum(plex.values()) == cover, "primal weight = dual weight")
    delta = 2 - cover
    check(delta == expected and delta.numerator != 1, "deficiency")
    print(f"d={d}, n=2: A is extremal, |supp A|={len(supp)}, optimal weight {cover}, "
          f"deficiency {delta}, 1/deficiency = {1/delta} is not an integer")
print("VERIFY OK")
