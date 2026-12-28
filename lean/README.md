# Lean 4 formalization

A machine-checked proof that Conjecture 3.7 of A. A. Taranenko, *On the König–Hall–Egerváry theorem
for multidimensional matrices and multipartite hypergraphs* (arXiv:1811.09981v2), is false:

> The deficiency δ of any extremal matrix is equal to 1/m for some m ∈ ℕ.

It formalizes parts (a) and (b) of Theorem 1 of the note. Lean 4.36.0, Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). There is no `sorry`, no added axiom and no
`native_decide`. The final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## What to read

`ExtremalDeficiency/Statement.lean` (about 120 lines) holds the core definitions, with the source
wording, and the final statements, as propositions. If you trust Lean and Mathlib, check that file, then
the types of the theorems in `Main.lean` (and of `maximumAttained` in `Basic.lean`), which say that these
propositions hold. The other definitions are auxiliary and occur only in proofs. For the comparison with
Google DeepMind's statement, check also the copied definitions and the last two theorems of
`FormalPapers.lean`.

| Statement | Proof (`Main.lean` unless noted) | In the note |
|---|---|---|
| `Counterexample`: the matrix of dimension 10 and order 2 is extremal, of deficiency 2/99 | `counterexample` | Example 2 and Proposition 3, without the uniqueness of the cover |
| `¬ Conjecture37` | `not_conjecture37` | the conjecture is false |
| `TheoremA`: deficiency 2/99 for all n ≥ 2, d ≥ 10 | `theoremA` | Theorem 1(a) |
| `TheoremB`: deficiency (2/111)^k for all k ≥ 1, n ≥ 2, d ≥ 10k+1 | `theoremB` | Theorem 1(b) |
| `NumeratorUnbounded`: unbounded numerators, already for order 2 and d ≥ 1 | `numeratorUnbounded` | Theorem 1(b), last sentence |
| `MaximumAttained`: for d ≥ 1 an optimal polyplex exists, so the `sSup` in `deficiency` is a maximum | `maximumAttained` (`Basic.lean`) | Section 2 |

| File | Content |
|---|---|
| `Basic.lean` | polyplexes, weak duality, existence of an optimal polyplex |
| `Game.lean` | order 2: the hypotheses of Theorem 7, and the example of dimension 10 |
| `Extension.lean` | Lemmas 4 and 5: larger orders and larger dimensions |
| `Family.lean` | Lemma 6 and Theorem 7: multiplying the deficiency by 2/111 |
| `FormalPapers.lean` | comparison with the statement of Google DeepMind |

## Choices in the statements

- A (0,1)-matrix is represented by its support, a `Set (Fin d → Fin n)`.
- `Conjecture37` assumes d ≥ 1 and n ≥ 1. The source does not spell out these bounds, but its arguments
  fix a direction, which supposes d ≥ 1. Compared with a statement over all natural numbers, the
  conjecture is weaker, so its negation is stronger. The bound on d matters: in dimension 0 there are no
  hyperplanes, and the statement would fail for a trivial reason. The bound on n does not: no matrix of
  order 0 is extremal. Our counterexample has d = 10 and n = 2.

## The statement in `google-deepmind/formal-papers-2022`

That repository states the same conjecture, as recalled in Taranenko's later paper
arXiv:2210.12405v3: `UnitFractionDeficiencyConjecture`, commit
`3945eb921d3385b07ded8c4eca6bd2645f624f10`, file
`arxiv/2210.12405/Papers/arxiv_2210_12405/ExtremalMatrix.lean`. It is stated there as a proposition,
neither proved nor refuted. We find it faithful. It defines a polydiagonal by "all hyperplane sums are
1" instead of "weight n". The two agree for d ≥ 1, and with its definition no matrix of dimension 0 or
order 0 is extremal, so those cases are harmless.

`FormalPapers.lean` copies the definitions it needs verbatim (Apache License 2.0, text in
[`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0), attribution in the file), then proves

- `formalPapers_conjecture_iff`: that statement is equivalent to `Conjecture37`;
- `not_unitFractionDeficiencyConjecture`: that statement is false.

The definitions are copied, not imported, to avoid depending on that repository.

## Not formalized

- Theorem 1(c), the minimality of dimension 10 for order 2 (Section 7), which is computer-assisted in the note.
- The uniqueness of the optimal cover of the example.
- The sections on threshold functions (6) and on the earlier example of Freixas and Kurz (8).

## Build

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get   # precompiled Mathlib, about 7 GB unpacked
lake build           # our files: a few seconds
./check.sh           # clean build, axioms, kernel replay with leanchecker
```

`build.log` is the output of `./check.sh`.

## Licence

MIT, as for the programs of this repository, except the definitions in
`namespace Papers.arxiv_2210_12405` of `ExtremalDeficiency/FormalPapers.lean`, which come from Google
DeepMind's `formal-papers-2022` under the Apache License 2.0 and adapt a paper of A. A. Taranenko
(CC BY 4.0).
