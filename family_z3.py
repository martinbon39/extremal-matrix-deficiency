"""Independent check of the first family member (d = 11, deficiency 2/111): z3, definitions only."""
import sys
from itertools import product
from z3 import Q, Real, Solver, Sum, sat, unsat
if not __debug__: sys.exit('assertions are disabled; refusing to run')
w = [50, 44, 29, 23, 23, 17, 17, 5, 5, 5, 2]
cube = list(product((0, 1), repeat=11))
supp = {a for a in cube if 2*sum(x for x, b in zip(w, a) if b) > sum(w)}
assert all(tuple(1 - b for b in a) in supp for a in cube if a not in supp)
l = [[Real(f"l{i}_{j}") for j in (0, 1)] for i in range(11)]
s = Solver(); s.add([v >= 0 for r in l for v in r])
s.add([Sum([l[i][a[i]] for i in range(11)]) >= 1 for a in supp])
W = Sum([v for r in l for v in r])
s.push(); s.add(W < Q(220, 111)); r1 = s.check(); s.pop(); s.add(W == Q(220, 111)); r2 = s.check()
print("cover < 220/111:", r1, "| = 220/111:", r2)
assert r1 == unsat and r2 == sat
print("FAMILY_Z3 OK: deficiency 2/111")
