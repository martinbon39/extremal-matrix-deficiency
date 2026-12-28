"""Second check, no code shared with verify.py: definitions only, exact rational SMT solver (z3).
A is rebuilt from other integer weights; the optimal cover is found by z3 over all 20 hyperplanes."""
import itertools, sys
from fractions import Fraction
from z3 import Or, Real, Solver, Sum, sat, unsat, Q
if not __debug__: sys.exit('assertions are disabled; refusing to run')

w = [56, 50, 41, 37, 36, 26, 16, 12, 5, 4]          # total 283, majority quota 142
cube = list(itertools.product((0, 1), repeat=10))
supp = {a for a in cube if 2 * sum(x for x, b in zip(w, a) if b) > sum(w)}

# same support as the weights printed in the note
L = [39, 35, 29, 25, 25, 17, 12, 8, 3, 3]
assert supp == {a for a in cube if sum(x for x, b in zip(L, a) if b) >= 99}

# adding any missing entry creates a diagonal (two entries differing in every coordinate)
assert all(tuple(1 - b for b in a) in supp for a in cube if a not in supp)

lam = [[Real(f"l{i}_{j}") for j in (0, 1)] for i in range(10)]
s = Solver()
s.add([v >= 0 for row in lam for v in row])
s.add([Sum([lam[i][a[i]] for i in range(10)]) >= 1 for a in supp])
W = Sum([v for row in lam for v in row])
s.push(); s.add(W < Q(196, 99)); r1 = s.check(); s.pop()
s.push(); s.add(W == Q(196, 99)); r2 = s.check()
print("cover of weight < 196/99:", r1, "| = 196/99:", r2)
assert r1 == unsat and r2 == sat
m = s.model()
sol = [[Fraction(m.eval(v, model_completion=True).as_fraction()) for v in row] for row in lam]
print("optimal cover * 99:", [[str(99 * v) for v in row] for row in sol])
s.add(Or([v != Q(x.numerator, x.denominator) for row, r in zip(lam, sol) for v, x in zip(row, r)]))
r3 = s.check()
print("another optimal cover:", r3)
assert r3 == unsat
delta = 2 - Fraction(196, 99)
print("deficiency", delta)
assert delta.numerator != 1
print("VERIFY_Z3 OK")
