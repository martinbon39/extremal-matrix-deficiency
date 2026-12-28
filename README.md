# The deficiency of an extremal multidimensional matrix need not be a unit fraction

A counterexample to Conjecture 3.7 of A. A. Taranenko, *On the König–Hall–Egerváry theorem for multidimensional
matrices and multipartite hypergraphs*, Discrete Mathematics 344 (2021) 112447,
[arXiv:1811.09981v2](https://arxiv.org/abs/1811.09981v2):

> The deficiency δ of any extremal matrix is equal to 1/m for some m ∈ ℕ.

The article is [`note.pdf`](note.pdf) (source: `note.tex`).

## Statement

Let A be a d-dimensional (0,1)-matrix of order n. A *polyplex* is a nonnegative weighting of the support of A whose sum
over every hyperplane is at most 1. A *polydiagonal* is a polyplex of weight n. A is *extremal* if it has no
polydiagonal but gets one as soon as any missing entry is added to its support. Its *deficiency* δ is n minus the largest weight of a polyplex.

**Example.** Take n = 2, d = 10 and L = (39, 35, 29, 25, 25, 17, 12, 8, 3, 3). The matrix with support
{α ∈ {0,1}¹⁰ : L·α ≥ 99} is extremal, and its deficiency is **2/99**.

**Theorem.**
- (a) For all n ≥ 2 and d ≥ 10 there is an extremal matrix with deficiency 2/99.
- (b) For all k ≥ 1, n ≥ 2 and d ≥ 10k + 1 there is one with deficiency (2/111)^k. So the numerator, in lowest terms, is
  unbounded.
- (c) Every extremal matrix of order 2 and dimension at most 9 has deficiency 1/m with m an integer. This part is
  computer-assisted.

For orders n ≥ 3 and dimensions 3 to 9 the note settles nothing.

## Verification in ten lines

Plain Python 3, no package. The numbers in `K` are 99 times the weights of an optimal polyplex.

```python
from itertools import product
L = (39, 35, 29, 25, 25, 17, 12, 8, 3, 3)
K = {"1101000000": 4, "1100100000": 10, "1100010100": 37, "0011101100": 43, "0011110010": 3,
     "0011110001": 3, "1010100011": 21, "0110011011": 29, "1001011011": 27, "0101100111": 19}
score = lambda a: sum(x * int(b) for x, b in zip(L, a))
for a in product((0, 1), repeat=10):                           # one of each complementary pair is in A
    print("FAIL") if (score(a) >= 99) == (score([1 - b for b in a]) >= 99) else None
print(all(score(a) == 99 for a in K))                          # K lives on the support of A
print([sum(v for a, v in K.items() if a[i] == "1") for i in range(10)])   # ten times 99
print(sum(K.values()), sum(L))                                 # 196 196
```

It prints `True`, ten times 99, then `196 196`, and no `FAIL`. Why this is enough:

1. Exactly one of α and its complement is in the support. So adding a missing α creates the polydiagonal
   {α, complement of α}.
2. The weights L/99 give every support entry a total of at least 1. By double counting, every polyplex weighs at most
   196/99, which is less than 2. So there is no polydiagonal, and A is extremal.
3. K/99 has hyperplane sums 1 and 97/99, so it is a polyplex. Its weight is 196/99, the largest possible.
   Hence δ = 2 − 196/99 = 2/99.

## How to run the programs

Python 3 with assertions enabled (no `-O`). The first four need only the standard library. The others need
`pip install -r requirements.txt`. Run them from this folder.

| Command | What it checks | Last line |
|---|---|---|
| `python verify.py` | the d = 10 example, and a second one with d = 12 and δ = 3/566 | `VERIFY OK` |
| `python extension.py` | the two extension lemmas at (d, n) = (10, 3) and (11, 2) | `EXTENSION OK` |
| `python family.py` | the ten-variable gadget and the family for k = 1, 2, 3 | `FAMILY OK` |
| `python freixas_kurz.py` | the example with d = 118 and δ = 2/2341 | `FREIXAS-KURZ OK: …` |
| `python verify_z3.py` | the d = 10 example by another method, and uniqueness of its optimal cover | `VERIFY_Z3 OK` |
| `python family_z3.py` | the family for k = 1 by another method | `FAMILY_Z3 OK: …` |
| `python certify_small.py d 3` | part (c) in dimension `d`, with 3 processes; run it for d = 1, …, 9 | `d=… COMPLETED …` |

`certify_small.py` takes a few seconds up to d = 8 and about three minutes for d = 9 on three cores. Its results are in
[`certify_small.log`](certify_small.log). In that program floating-point linear programming only proposes candidates, and every
decision is then checked in integer arithmetic. The log holds counts, not one certificate per function.

## Lean 4 formalisation

The folder [`lean/`](lean/README.md) holds a proof checked by Lean 4 with Mathlib, without `sorry` or added axioms.

**Machine-checked:** the example of dimension 10 is extremal with deficiency 2/99, Conjecture 3.7 is false, and parts (a)
and (b) of the theorem hold, including the unbounded numerators. Google DeepMind's
[formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022) states the same conjecture in Lean without
settling it. We prove that its statement is equivalent to ours, hence false too.

**Not formalised:** part (c), the uniqueness of the optimal cover, the link with threshold functions, and the example of
dimension 118. For these, rely on the article and the programs above.

[`lean/README.md`](lean/README.md) says which file to read, how to build it, and which statement matches which theorem.

## What is new and what is not

**Taken from earlier work**
- The definitions, the conjecture, the two constructions behind the extension to larger n and d, and the link between
  order 2 and self-dual threshold functions are Taranenko's.
- Conjectures 3.4 and 3.9 of the same paper were refuted by Taranenko in 2023
  ([arXiv:2210.12405](https://arxiv.org/abs/2210.12405v3)), who left 3.7 open. We claim nothing new about them.
- Part (c) can be read off the tables of Muroga, Tsuboi and Baugh, *Enumeration of threshold functions of eight variables*,
  IEEE Trans. Comput. C-19 (1970) 818–825. The computation here is a second verification, with exact certificates.
- A weighted game printed by Freixas and Kurz ([arXiv:1103.0868v2](https://arxiv.org/abs/1103.0868v2), Math. Social Sci. 67
  (2014) 9–22) was printed before the conjecture was stated, and it already yields a counterexample, of dimension 118, after a short step: add one voter,
  choose a new threshold and prove optimality. That step is ours, the game is theirs. That paper does not discuss extremal
  matrices, and we have not found this consequence stated anywhere.

**Contributed here**
- the observation that Conjecture 3.7 fails, with a certificate in dimension 10 that can be checked by hand;
- the construction that multiplies the deficiency by 2/111, hence unbounded numerators;
- the exact certification for order 2 and d ≤ 9;
- the certificate for the example of dimension 118.

We make no claim of priority. Our literature search was limited: it did not cover MathSciNet or Google Scholar.

## Use of AI systems

The results were found and checked with AI systems (Claude Opus 5.6, GPT-6.3 Astra). The article, the programs
and the Lean files were written by AI systems too. The article has not been peer reviewed. The programs, the hand proof
above and the Lean proof are there so that nobody has to take this on trust. Lean checks the proofs, not that the
definitions say what the paper means: for that, read `lean/ExtremalDeficiency/Statement.lean`.

## Licence

The programs and the Lean files are under the MIT licence ([`LICENSE`](LICENSE)), with one exception: the definitions
copied from Google DeepMind in `lean/ExtremalDeficiency/FormalPapers.lean` are under the Apache License 2.0
([`lean/LICENSE-APACHE-2.0`](lean/LICENSE-APACHE-2.0)). The article, its figures and this page are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0)). © 2026 Martin Bonan.
