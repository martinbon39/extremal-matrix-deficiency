"""Unbounded numerators: order 2, dimension 10k+1, deficiency (2/111)^k. Exact, standard library.
Gadget a, total 2h = 218, c = 2. Given a self-dual threshold game g with integer weights L, quota q,
sum(L) = 2q - p (deficiency p/q), the new game has weights (q*a, c*L) and quota q*(h+c)."""
from fractions import Fraction as F
from itertools import product
a = [50, 44, 29, 23, 23, 17, 17, 5, 5, 5]; h = 109; c = 2; S0 = '1100000111'; S1 = '0011111000'
X0 = {'1100010000': F(50, 111), '1100001000': F(16, 111), '0101011110': F(10, 111), '0100111101': F(10, 111),
      '0100111011': F(10, 111), '0111000111': F(28, 111), '0110100111': F(6, 37), '1001100111': F(14, 37),
      '1010001111': F(34, 111)}
Z = F(-31, 111)


def check(cond, msg):
    if not cond: raise SystemExit("FAIL: " + msg)


val = lambda w, s: sum(x for x, b in zip(w, s) if b == '1')
sums = {''.join(s): val(a, s) for s in product('01', repeat=10)}
check(sum(a) == 2*h and [s for s in sums if sums[s] == h] in ([S0, S1], [S1, S0]), "ties")
check(not any(h < v < h + c for v in sums.values()), "gap")
check(all(sums[s] == h + c and x > 0 for s, x in X0.items()), "tight sets")
check(all(sum(x for s, x in X0.items() if s[i] == '1') + Z*(int(S0[i]) - int(S1[i])) == 1 for i in range(10)), "identity")

L, q, K = [1], 1, {'1': F(1)}
for k in range(1, 4):
    delta = 2 - F(sum(L), q)
    y0, y1 = (2 - delta)/2 + delta*Z/2, (2 - delta)/2 - delta*Z/2
    check(y0 >= 0 and y1 >= 0, "tie weights")
    W = 2 - delta
    new = {s + '0'*len(L): x*delta/2 for s, x in X0.items()}
    for s, y in ((S0, y0), (S1, y1)):
        for r, x in K.items(): new[s + r] = y*x/W
    L, q, K = [q*x for x in a] + [c*x for x in L], q*(h + c), new
    p = 2*q - sum(L)
    bits = 1
    for x in L: bits |= bits << x                       # bit t set iff t is a subset sum
    check(p > 0 and (bits >> (q - p + 1)) & ((1 << (p - 1)) - 1) == 0, "subset sum strictly between q-p and q")
    check(all(x >= 0 and val(L, s) == q for s, x in K.items()), "polyplex support")
    check(all(sum(x for s, x in K.items() if s[i] == '1') == 1 for i in range(len(L))), "sums over alpha_i=1")
    check(sum(K.values()) == F(sum(L), q) < 2, "weight")  # sums over alpha_i=0 are weight - 1 < 1
    check(2 - sum(K.values()) == F(2, 111)**k and F(p, q).numerator == 2**k, "deficiency")
    print(f"k={k}: d={len(L)}, deficiency {F(p, q)}")
print("FAMILY OK")
