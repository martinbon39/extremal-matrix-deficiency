"""Order 2, dimension 118, deficiency 2/2341, from a weighted game printed by Freixas and Kurz
(arXiv:1103.0868v2, p. 27, example (4)) with one voter adjoined. Exact, standard library only.
Four types of voters; a profile (a,b,c,e) stands for all sets with that many voters of each type."""
from fractions import Fraction as F
from itertools import product

size = (8, 99, 10, 1)
weight = (34, 21, 9, 2239)
q = 2341
mass = {(7, 98, 5, 0): F(2339, q), (0, 1, 9, 1): F(1229, q), (3, 0, 0, 1): F(785, q), (0, 4, 2, 1): F(327, q)}


def check(cond, msg):
    if not cond: raise SystemExit("FAIL: " + msg)


score = lambda v: sum(x*w for x, w in zip(v, weight))
total = score(size)
check(sum(size) == 118 and total == 2*q - 2, "total weight")
scores = {score(v) for v in product(*(range(n + 1) for n in size))}
check(q - 1 not in scores, "no tie, so exactly one of each complementary pair is in the support")
check(all(score(v) == q and x > 0 for v, x in mass.items()), "masses sit on the support")
# mass spread uniformly over the sets of a profile: a voter of type t lies in a share v[t]/size[t] of them
for t, n in enumerate(size):
    level1 = sum(x*F(v[t], n) for v, x in mass.items())
    check(level1 == 1 and sum(mass.values()) - level1 <= 1, "hyperplane sums")
check(sum(mass.values()) == F(total, q) < 2, "polyplex weight = cover weight < 2")
delta = 2 - F(total, q)
check(delta == F(2, 2341), "deficiency")
print("FREIXAS-KURZ OK: d=118, deficiency", delta)
