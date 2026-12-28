module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Definitions and statements

The core definitions and the final statements. The statements are propositions here; the theorems
that prove them are in `Main.lean`, except `maximumAttained`, which is in `Basic.lean`. The comparison
with the statement of `google-deepmind/formal-papers-2022` has its own definitions, in
`FormalPapers.lean`.

The quoted wording is that of
A. A. Taranenko, *On the König–Hall–Egerváry theorem for multidimensional matrices
and multipartite hypergraphs*, arXiv:1811.09981v2, Sections 1 and 3. Quotations are verbatim up to typography
and initial capitals; `[…]` marks an omission.
-/

@[expose] public section

open Finset

namespace ExtremalMatrix

/-- A `d`-dimensional `(0,1)`-matrix of order `n`, given by its support, the set of indices of its
unity entries. Source: "a `d`-dimensional matrix `A` of order `n` is an array `(a_α)_{α ∈ I_n^d}`,
`a_α ∈ ℝ`, with the set of indices `I_n^d = {(α₁, …, α_d) : α_i ∈ {1, …, n}}`"; "a `(0,1)`-matrix is a
multidimensional matrix whose all entries are equal to zero or one".
Levels are numbered from `0` here. -/
abbrev Matrix01 (d n : ℕ) : Type := Set (Fin d → Fin n)

/-- The sum of the entries of `K` over the hyperplane `Γ_{i,j}`. Source: "denote by `Γ_{i,j}` the
`j`-th hyperplane of direction `i` in the matrix `A` (submatrix in which the
`i`-th coordinate is assigned to be `j`)". -/
def hyperplaneSum {d n : ℕ} (K : (Fin d → Fin n) → ℝ) (i : Fin d) (j : Fin n) : ℝ :=
  ∑ α with α i = j, K α

/-- The weight of `K`: the sum of all its entries. -/
def weight {d n : ℕ} (K : (Fin d → Fin n) → ℝ) : ℝ := ∑ α, K α

/-- `K` is a polyplex in `A`. Source: "a polyplex `K` of weight `W` is a nonnegative
multidimensional matrix in which the sum of entries over each hyperplane is not greater than 1 and
the sum of all entries equals `W`"; "a multidimensional `(0,1)`-matrix `A` contains a polyplex `K` (or
that `K` is polyplex in `A`) if `A` and `K` have the same order and dimension and
`supp(K) ⊆ supp(A)`". -/
structure IsPolyplex {d n : ℕ} (A : Matrix01 d n) (K : (Fin d → Fin n) → ℝ) : Prop where
  nonneg : ∀ α, 0 ≤ K α
  support : ∀ α, α ∉ A → K α = 0
  sum_le : ∀ i j, hyperplaneSum K i j ≤ 1

/-- `K` is a polydiagonal in `A`. Source: "a polyplex of weight `n` and order `n` is said to be a
polydiagonal". -/
def IsPolydiagonal {d n : ℕ} (A : Matrix01 d n) (K : (Fin d → Fin n) → ℝ) : Prop :=
  IsPolyplex A K ∧ weight K = n

/-- Source: "a `d`-dimensional `(0,1)`-matrix `A` of order `n` is called extremal if `A` contains no
polydiagonals and after adding any entry to the support of `A` the resulting matrix contains a
polydiagonal". -/
def IsExtremal {d n : ℕ} (A : Matrix01 d n) : Prop :=
  (¬ ∃ K, IsPolydiagonal A K) ∧ ∀ α, α ∉ A → ∃ K, IsPolydiagonal (insert α A) K

/-- Source: "the deficiency `δ` of an extremal matrix `A` of order `n` is the difference between `n`
and the weight of the optimal polyplex in `A`", where "an optimal polyplex in a matrix `A` is a
polyplex of the maximum weight contained in the matrix `A`". The supremum is a maximum as soon as
`1 ≤ d`: see `MaximumAttained`. -/
noncomputable def deficiency {d n : ℕ} (A : Matrix01 d n) : ℝ :=
  n - sSup {w | ∃ K, IsPolyplex A K ∧ weight K = w}

/-- The supremum in `deficiency` is attained by some polyplex. -/
def MaximumAttained : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → ∀ A : Matrix01 d n,
    ∃ K, IsPolyplex A K ∧ weight K = n - deficiency A ∧
      ∀ K', IsPolyplex A K' → weight K' ≤ weight K

/-- **Taranenko's Conjecture 3.7** (arXiv:1811.09981v2): "The deficiency `δ` of any extremal matrix
is equal to `1/m` for some `m ∈ ℕ`." The source does not spell out bounds on `d` and `n`; it fixes a
direction and bounds each entry by a hyperplane sum, which supposes `1 ≤ d`. Compared with a statement
over all natural numbers, these hypotheses weaken the conjecture and so strengthen its negation.
`1 ≤ d` matters: in dimension `0` there are no hyperplanes and the statement would fail for a trivial
reason. `1 ≤ n` does not: no matrix of order `0` is extremal. -/
def Conjecture37 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ A : Matrix01 d n,
    IsExtremal A → ∃ m : ℕ, 1 ≤ m ∧ deficiency A = 1 / m

/-- The matrix of order `2` with support `{α : L · α ≥ q}`. -/
def thresholdMatrix {d : ℕ} (L : Fin d → ℕ) (q : ℕ) : Matrix01 d 2 :=
  {α | q ≤ ∑ i, L i * (α i : ℕ)}

/-- The weights of the example of dimension 10. -/
def L₁₀ : Fin 10 → ℕ := ![39, 35, 29, 25, 25, 17, 12, 8, 3, 3]

/-- The example of dimension 10 and order 2 is extremal, of deficiency `2/99`. -/
def Counterexample : Prop :=
  IsExtremal (thresholdMatrix L₁₀ 99) ∧ deficiency (thresholdMatrix L₁₀ 99) = 2 / 99

/-- Theorem 1(a) of the note. -/
def TheoremA : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 10 ≤ d →
    ∃ A : Matrix01 d n, IsExtremal A ∧ deficiency A = 2 / 99

/-- Theorem 1(b) of the note. -/
def TheoremB : Prop :=
  ∀ k n d : ℕ, 1 ≤ k → 2 ≤ n → 10 * k + 1 ≤ d →
    ∃ A : Matrix01 d n, IsExtremal A ∧ deficiency A = (2 / 111) ^ k

/-- Theorem 1(b), last sentence: the numerator of the deficiency, in lowest terms, is unbounded,
already for order `2` and positive dimension. -/
def NumeratorUnbounded : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, 1 ≤ d ∧ ∃ (A : Matrix01 d 2) (δ : ℚ),
    IsExtremal A ∧ deficiency A = δ ∧ (N : ℤ) < δ.num

end ExtremalMatrix
