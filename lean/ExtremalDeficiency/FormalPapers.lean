module

public import ExtremalDeficiency.Main

/-!
# The conjecture as stated in `google-deepmind/formal-papers-2022`

The definitions in `namespace Papers.arxiv_2210_12405` below are copied verbatim from
https://github.com/google-deepmind/formal-papers-2022, commit
`3945eb921d3385b07ded8c4eca6bd2645f624f10`, file
`arxiv/2210.12405/Papers/arxiv_2210_12405/ExtremalMatrix.lean`, distributed under the Apache License
2.0 (`LICENSE-APACHE-2.0`). That file is an AI-generated formalization adapted
from A. A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order 2*, arXiv:2210.12405v3, © 2022 Anna A. Taranenko,
CC BY 4.0. (The attribution header of the file names v1 of that paper; its overview and its README name
v3, which is the version we compared.)
Changes: only the definitions needed for `UnitFractionDeficiencyConjecture` are kept, and
their docstrings are shortened. No endorsement by the authors of either source is implied.
-/

@[expose] public section

namespace Papers.arxiv_2210_12405

/-- The hyperplane `Γ_{i,j}`. -/
def multiHyperplane (d n : ℕ) (i : Fin d) (j : Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun α ↦ α i = j

/-- A polyplex in `A`. -/
def IsPolyplex {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) : Prop :=
  (∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
    (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α ≤ 1)

/-- Total weight. -/
def polyplexWeight {d n : ℕ} (K : (Fin d → Fin n) → ℝ) : ℝ := ∑ α, K α

/-- A polydiagonal in `A`: here, all hyperplane sums equal `1`. -/
def IsPolydiagonal {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) : Prop :=
  (∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
    (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α = 1)

/-- Supremal polyplex weight. -/
noncomputable def maxPolyplexWeight {d n : ℕ} (A : (Fin d → Fin n) → Bool) : ℝ :=
  sSup {w : ℝ | ∃ K, IsPolyplex A K ∧ polyplexWeight K = w}

/-- The deficiency. -/
noncomputable def deficiency {d n : ℕ} (A : (Fin d → Fin n) → Bool) : ℝ :=
  (n : ℝ) - maxPolyplexWeight A

/-- Extremal matrices. -/
def IsExtremalMultiMatrix {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  (¬ ∃ K, IsPolydiagonal A K) ∧
    ∀ β, A β = false → ∃ K, IsPolydiagonal (Function.update A β true) K

/-- `deficiency A` is `1 / m` for a positive integer `m`. -/
def HasUnitFractionDeficiency {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ deficiency A = 1 / (m : ℝ)

/-- The conjecture. -/
def UnitFractionDeficiencyConjecture : Prop :=
  ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool), IsExtremalMultiMatrix A → HasUnitFractionDeficiency A

end Papers.arxiv_2210_12405

namespace ExtremalMatrix

open Papers.arxiv_2210_12405 (UnitFractionDeficiencyConjecture)

variable {d n : ℕ}

lemma formalPapers_isPolyplex_iff (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) :
    Papers.arxiv_2210_12405.IsPolyplex A K ↔ IsPolyplex {α | A α = true} K :=
  ⟨fun h => ⟨h.1, fun α hα => h.2.1 α (by simpa using hα), h.2.2⟩,
    fun h => ⟨h.nonneg, fun α hα => h.support α (by simp [hα]), h.sum_le⟩⟩

/-- In positive dimension the two definitions of a polydiagonal agree. -/
lemma formalPapers_isPolydiagonal_iff (hd : 1 ≤ d) (A : (Fin d → Fin n) → Bool)
    (K : (Fin d → Fin n) → ℝ) :
    Papers.arxiv_2210_12405.IsPolydiagonal A K ↔ IsPolydiagonal {α | A α = true} K := by
  constructor
  · intro h
    refine ⟨(formalPapers_isPolyplex_iff A K).1 ⟨h.1, h.2.1, fun i j => (h.2.2 i j).le⟩, ?_⟩
    rw [← sum_hyperplaneSum K ⟨0, hd⟩]
    exact (Finset.sum_congr rfl fun j _ => h.2.2 ⟨0, hd⟩ j).trans (by simp)
  · intro h
    have h' := (formalPapers_isPolyplex_iff A K).2 h.1
    exact ⟨h'.1, h'.2.1, h.hyperplaneSum_eq⟩

lemma formalPapers_deficiency (A : (Fin d → Fin n) → Bool) :
    Papers.arxiv_2210_12405.deficiency A = deficiency {α | A α = true} := by
  simp only [Papers.arxiv_2210_12405.deficiency, Papers.arxiv_2210_12405.maxPolyplexWeight,
    formalPapers_isPolyplex_iff]
  rfl

lemma formalPapers_isExtremal_iff (hd : 1 ≤ d) (A : (Fin d → Fin n) → Bool) :
    Papers.arxiv_2210_12405.IsExtremalMultiMatrix A ↔ IsExtremal {α | A α = true} := by
  classical
  have hu : ∀ β, {α | Function.update A β true α = true} = insert β {α | A α = true} := by
    intro β
    ext α
    by_cases h : α = β <;> simp [Function.update_apply, h]
  simp only [Papers.arxiv_2210_12405.IsExtremalMultiMatrix, IsExtremal,
    formalPapers_isPolydiagonal_iff hd, hu]
  simp

/-- In positive dimension and order, the statement of `formal-papers-2022` is equivalent to ours. -/
theorem formalPapers_conjecture_iff : UnitFractionDeficiencyConjecture ↔ Conjecture37 := by
  classical
  constructor
  · intro h d n hd _ A hA
    have e : {α | decide (α ∈ A) = true} = A := by ext; simp
    obtain ⟨m, hm, hδ⟩ := h d n (fun α => decide (α ∈ A))
      ((formalPapers_isExtremal_iff hd _).2 (by rwa [e]))
    exact ⟨m, hm, by rwa [formalPapers_deficiency, e] at hδ⟩
  · intro h d n A hA
    -- there is no extremal matrix of dimension or order `0` with their definitions
    have hd : 1 ≤ d := by
      by_contra hd
      obtain rfl : d = 0 := by omega
      exact hA.1 ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun i => i.elim0⟩
    have hn : 1 ≤ n := by
      by_contra hn
      obtain rfl : n = 0 := by omega
      exact hA.1 ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun _ j => j.elim0⟩
    obtain ⟨m, hm, hδ⟩ := h d n hd hn _ ((formalPapers_isExtremal_iff hd A).1 hA)
    exact ⟨m, hm, by rw [formalPapers_deficiency, hδ]⟩

/-- The statement of `formal-papers-2022` is false. -/
theorem not_unitFractionDeficiencyConjecture : ¬ UnitFractionDeficiencyConjecture :=
  fun h => not_conjecture37 (formalPapers_conjecture_iff.1 h)

end ExtremalMatrix
