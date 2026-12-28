module

public import ExtremalDeficiency.Statement
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic

/-! # Polyplexes, weak duality, and existence of an optimal polyplex -/

@[expose] public section

open Finset

namespace ExtremalMatrix

variable {d n : ℕ}

lemma sum_hyperplaneSum (K : (Fin d → Fin n) → ℝ) (i : Fin d) :
    ∑ j, hyperplaneSum K i j = weight K :=
  Finset.sum_fiberwise univ (fun α : Fin d → Fin n => α i) K

/-- In positive dimension, all hyperplane sums of a polydiagonal are `1`. -/
lemma IsPolydiagonal.hyperplaneSum_eq {A : Matrix01 d n} {K : (Fin d → Fin n) → ℝ}
    (hK : IsPolydiagonal A K) (i : Fin d) (j : Fin n) : hyperplaneSum K i j = 1 := by
  have h : ∑ j, hyperplaneSum K i j = ∑ _j : Fin n, (1 : ℝ) := by
    rw [sum_hyperplaneSum, hK.2]; simp
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => hK.1.sum_le i j).1 h j (mem_univ j)

lemma IsPolyplex.le_hyperplaneSum {A : Matrix01 d n} {K : (Fin d → Fin n) → ℝ}
    (hK : IsPolyplex A K) (i : Fin d) (α : Fin d → Fin n) : K α ≤ hyperplaneSum K i (α i) :=
  Finset.single_le_sum (f := K) (fun β _ => hK.nonneg β) (by simp)

lemma IsPolyplex.le_one {A : Matrix01 d n} {K : (Fin d → Fin n) → ℝ}
    (hK : IsPolyplex A K) (hd : 1 ≤ d) (α : Fin d → Fin n) : K α ≤ 1 :=
  (hK.le_hyperplaneSum ⟨0, hd⟩ α).trans (hK.sum_le _ _)

/-- A family of point masses `x a` at `f a` adds up to a polyplex. -/
lemma exists_polyplex {ι : Type} [Fintype ι] {A : Matrix01 d n} (x : ι → ℝ)
    (f : ι → Fin d → Fin n) (hx : ∀ a, 0 ≤ x a) (hf : ∀ a, x a ≠ 0 → f a ∈ A)
    (hs : ∀ i j, ∑ a, (if f a i = j then x a else 0) ≤ 1) :
    ∃ K, IsPolyplex A K ∧ weight K = ∑ a, x a := by
  classical
  refine ⟨fun α => ∑ a with f a = α, x a, ⟨fun α => sum_nonneg fun a _ => hx a, ?_, ?_⟩, ?_⟩
  · intro α hα
    refine sum_eq_zero fun a ha => ?_
    by_contra h
    exact hα ((mem_filter.1 ha).2 ▸ hf a h)
  · intro i j
    refine le_of_eq_of_le ?_ (hs i j)
    simp only [hyperplaneSum, sum_filter]
    simp_rw [← sum_filter (p := fun α : Fin d → Fin n => α i = j)]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp [sum_ite_eq, mem_filter]
  · simp only [weight]
    exact Finset.sum_fiberwise univ f x

/-- A family of point masses whose hyperplane sums are all `1` adds up to a polydiagonal. -/
lemma exists_polydiagonal {ι : Type} [Fintype ι] {A : Matrix01 d n} (hd : 1 ≤ d) (x : ι → ℝ)
    (f : ι → Fin d → Fin n) (hx : ∀ a, 0 ≤ x a) (hf : ∀ a, x a ≠ 0 → f a ∈ A)
    (hs : ∀ i j, ∑ a, (if f a i = j then x a else 0) = 1) :
    ∃ K, IsPolydiagonal A K := by
  obtain ⟨K, hK, hw⟩ := exists_polyplex x f hx hf fun i j => (hs i j).le
  refine ⟨K, hK, hw.trans ?_⟩
  have h : ∑ j : Fin n, ∑ a, (if f a ⟨0, hd⟩ = j then x a else 0) = n := by simp [hs]
  rw [sum_comm] at h
  simpa using h

/-- Weak duality, the inequality (1) of the note. -/
lemma weight_le_cover {A : Matrix01 d n} {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K)
    (l : Fin d → Fin n → ℝ) (hl : ∀ i j, 0 ≤ l i j) (hA : ∀ α ∈ A, 1 ≤ ∑ i, l i (α i)) :
    weight K ≤ ∑ i, ∑ j, l i j := by
  calc weight K ≤ ∑ α, K α * ∑ i, l i (α i) := by
        refine sum_le_sum fun α _ => ?_
        by_cases h : α ∈ A
        · exact le_mul_of_one_le_right (hK.nonneg α) (hA α h)
        · simp [hK.support α h]
    _ = ∑ i, ∑ j, l i j * hyperplaneSum K i j := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_fiberwise univ (fun α : Fin d → Fin n => α i)]
        refine sum_congr rfl fun j _ => ?_
        rw [hyperplaneSum, mul_sum]
        refine sum_congr rfl fun α hα => ?_
        rw [(mem_filter.1 hα).2, mul_comm]
    _ ≤ ∑ i, ∑ j, l i j :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hl i j) (hK.sum_le i j)

/-- The deficiency is `n` minus the weight of any optimal polyplex. -/
lemma deficiency_eq {A : Matrix01 d n} {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K)
    (hmax : ∀ K', IsPolyplex A K' → weight K' ≤ weight K) : deficiency A = n - weight K := by
  have h : IsGreatest {w | ∃ K, IsPolyplex A K ∧ weight K = w} (weight K) :=
    ⟨⟨K, hK, rfl⟩, by rintro _ ⟨K', hK', rfl⟩; exact hmax K' hK'⟩
  rw [deficiency, h.csSup_eq]

theorem maximumAttained : MaximumAttained := by
  intro d n hd A
  have hc : IsCompact {K : (Fin d → Fin n) → ℝ | IsPolyplex A K} := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := 1)) ?_
      fun K hK => ⟨fun α => hK.nonneg α, fun α => hK.le_one hd α⟩
    have : {K : (Fin d → Fin n) → ℝ | IsPolyplex A K} =
        (⋂ α, {K | 0 ≤ K α}) ∩ (⋂ α, ⋂ (_ : α ∉ A), {K | K α = 0}) ∩
          ⋂ i, ⋂ j, {K | hyperplaneSum K i j ≤ 1} := by
      ext K
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.nonneg, h.support⟩, h.sum_le⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [this]
    refine ((isClosed_iInter fun α => ?_).inter
      (isClosed_iInter fun α => isClosed_iInter fun _ => ?_)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    · exact isClosed_le continuous_const (continuous_apply α)
    · exact isClosed_eq (continuous_apply α) continuous_const
    · exact isClosed_le (by unfold hyperplaneSum; fun_prop) continuous_const
  obtain ⟨K, hK, hm⟩ := hc.exists_isMaxOn
    ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => by simp [hyperplaneSum]⟩
    (f := weight) (by unfold weight; fun_prop)
  have hm' : ∀ K', IsPolyplex A K' → weight K' ≤ weight K := fun K' hK' => hm hK'
  exact ⟨K, hK, by rw [deficiency_eq hK hm']; ring, hm'⟩

/-- An extremal matrix together with a cover that defines it and proves its deficiency. In all
directions but `i₀`, some level has weight `0` (hypotheses of the Lemma 4 of the note). -/
structure Certified (A : Matrix01 d n) (δ : ℝ) : Prop where
  pos : 0 < δ
  fill : ∀ α, α ∉ A → ∃ K, IsPolydiagonal (insert α A) K
  opt : ∃ K, IsPolyplex A K ∧ weight K = n - δ
  cover : ∃ l : Fin d → Fin n → ℝ, (∀ i j, 0 ≤ l i j) ∧ (∀ α, α ∈ A ↔ 1 ≤ ∑ i, l i (α i)) ∧
    ∑ i, ∑ j, l i j = n - δ ∧ ∃ i₀ : Fin d, ∀ i, i ≠ i₀ → ∃ z, l i z = 0

lemma Certified.weight_le {A : Matrix01 d n} {δ : ℝ} (h : Certified A δ)
    {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K) : weight K ≤ n - δ := by
  obtain ⟨l, hl, hA, hw, -⟩ := h.cover
  exact hw ▸ weight_le_cover hK l hl fun α hα => (hA α).1 hα

lemma Certified.isExtremal {A : Matrix01 d n} {δ : ℝ} (h : Certified A δ) : IsExtremal A :=
  ⟨fun ⟨_, hK, hw⟩ => by linarith [h.weight_le hK, h.pos], h.fill⟩

lemma Certified.deficiency_eq {A : Matrix01 d n} {δ : ℝ} (h : Certified A δ) :
    deficiency A = δ := by
  obtain ⟨K, hK, hw⟩ := h.opt
  rw [ExtremalMatrix.deficiency_eq hK fun K' hK' => hw ▸ h.weight_le hK', hw]; ring

end ExtremalMatrix
