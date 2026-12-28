module

public import ExtremalDeficiency.Family
public import ExtremalDeficiency.Extension

/-! # Proofs of the statements of `Statement.lean` -/

@[expose] public section

namespace ExtremalMatrix

lemma certified₁₀ : Certified (thresholdMatrix L₁₀ 99) (2 / 99) := by
  have := game₁₀.certified (by norm_num)
  norm_num at this
  exact this

/-- The example of dimension 10 (Proposition 3 of the note, without the uniqueness). -/
theorem counterexample : Counterexample :=
  ⟨certified₁₀.isExtremal, certified₁₀.deficiency_eq⟩

/-- Taranenko's Conjecture 3.7 is false. -/
theorem not_conjecture37 : ¬ Conjecture37 := by
  intro h
  obtain ⟨m, hm, hδ⟩ := h 10 2 (by norm_num) (by norm_num) _ counterexample.1
  rw [counterexample.2, div_eq_div_iff (by norm_num) (by positivity)] at hδ
  have : 2 * m = 1 * 99 := by exact_mod_cast hδ
  omega

/-- Theorem 1(a) of the note. -/
theorem theoremA : TheoremA := by
  intro n d hn hd
  obtain ⟨B, hB⟩ := certified₁₀.extend hn hd
  exact ⟨B, hB.isExtremal, hB.deficiency_eq⟩

/-- Theorem 1(b) of the note. -/
theorem theoremB : TheoremB := by
  intro k n d _ hn hd
  obtain ⟨m, L, rfl, hL⟩ := exists_game k
  obtain ⟨B, hB⟩ := (hL.certified (by omega)).extend hn hd
  refine ⟨B, hB.isExtremal, hB.deficiency_eq.trans ?_⟩
  push_cast
  rw [div_pow]

/-- The numerator of the deficiency is unbounded, for order `2` and positive dimension. -/
theorem numeratorUnbounded : NumeratorUnbounded := by
  intro N
  obtain ⟨A, hA, hδ⟩ := theoremB (N + 1) 2 (10 * (N + 1) + 1) (by omega) le_rfl le_rfl
  refine ⟨_, by omega, A, (2 / 111) ^ (N + 1), hA, by rw [hδ]; push_cast; rfl, ?_⟩
  have h : (2 / 111 : ℚ).num = 2 := by norm_num
  rw [Rat.num_pow, h]
  exact_mod_cast (Nat.lt_succ_self N).trans Nat.lt_two_pow_self

end ExtremalMatrix
