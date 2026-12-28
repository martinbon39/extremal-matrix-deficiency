module

public import ExtremalDeficiency.Basic

/-! # Order 2: weight vectors with a gap, and the example of dimension 10 -/

@[expose] public section

open Finset

namespace ExtremalMatrix

/-- The score `L · α`. -/
def score {m : ℕ} (L : Fin m → ℕ) (α : Fin m → Fin 2) : ℕ := ∑ i, L i * (α i : ℕ)

/-- The hypotheses of Theorem 7 of the note: total `2q - p`, no score strictly between `q - p`
and `q`, and point masses `x a` on sets `S a` of score `q` whose sums at level `1` are all `1`. -/
structure Game {m : ℕ} (L : Fin m → ℕ) (p q : ℕ) : Prop where
  p_pos : 0 < p
  q_pos : 0 < q
  total : ∑ i, L i + p = 2 * q
  gap : ∀ α, q ≤ score L α ∨ score L α + p ≤ q
  masses : ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ) (S : ι → Fin m → Fin 2),
    (∀ a, 0 ≤ x a) ∧ (∀ a, score L (S a) = q) ∧ ∀ i, ∑ a, (if S a i = 1 then x a else 0) = 1

/-- Double counting: the masses have total `2 - p/q`. -/
lemma sum_masses {m : ℕ} {L : Fin m → ℕ} {p q : ℕ} (hq : 0 < q) (ht : ∑ i, L i + p = 2 * q)
    {ι : Type} [Fintype ι] {x : ι → ℝ} {S : ι → Fin m → Fin 2} (hS : ∀ a, score L (S a) = q)
    (hs : ∀ i, ∑ a, (if S a i = 1 then x a else 0) = 1) : ∑ a, x a = 2 - (p : ℝ) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht' : (∑ i, (L i : ℝ)) + p = 2 * q := by exact_mod_cast ht
  have h : (∑ a, x a) * q = ∑ i, (L i : ℝ) := by
    calc (∑ a, x a) * q = ∑ a, ∑ i, (L i : ℝ) * (if S a i = 1 then x a else 0) := by
          rw [sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [← hS a, score]
          push_cast
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          generalize S a i = b
          fin_cases b <;> simp [mul_comm]
      _ = ∑ i, (L i : ℝ) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => by rw [← mul_sum, hs i, mul_one]
  field_simp
  linarith

lemma Game.certified {m : ℕ} {L : Fin m → ℕ} {p q : ℕ} (h : Game L p q) (hm : 1 ≤ m) :
    Certified (thresholdMatrix L q) ((p : ℝ) / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast h.q_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast h.p_pos
  have ht : (∑ i, (L i : ℝ)) + p = 2 * q := by exact_mod_cast h.total
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · intro α hα
    have hα' : score L α + p ≤ q := (h.gap α).resolve_left hα
    have hco : score L (fun i => 1 - α i) + score L α = ∑ i, L i := by
      simp only [score, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      generalize α i = b
      fin_cases b <;> simp
    refine exists_polydiagonal hm (fun _ : Bool => 1)
      (fun b i => if b then α i else 1 - α i) (fun _ => zero_le_one) ?_ ?_
    · rintro (_ | _) -
      · refine Or.inr ?_
        have := h.total
        change q ≤ score L _
        simp only [Bool.false_eq_true, ite_false]
        omega
      · exact Or.inl (by simp)
    · intro i j
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      generalize α i = b
      fin_cases b <;> fin_cases j <;> simp
  · obtain ⟨ι, _, x, S, hx, hS, hs⟩ := h.masses
    have hw := sum_masses h.q_pos h.total hS hs
    obtain ⟨K, hK, hKw⟩ := exists_polyplex (A := thresholdMatrix L q) x S hx
      (fun a _ => (hS a).ge) (by
        intro i j
        have h01 : ∑ a, (if S a i = 0 then x a else 0) + ∑ a, (if S a i = 1 then x a else 0)
            = ∑ a, x a := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          generalize S a i = b
          fin_cases b <;> simp
        have : 0 < (p : ℝ) / q := by positivity
        fin_cases j
        · have := hs i
          simp only [Fin.zero_eta]
          linarith
        · exact (hs i).le)
    exact ⟨K, hK, by rw [hKw, hw]; norm_num⟩
  · refine ⟨fun i j => if j = 1 then (L i : ℝ) / q else 0, ?_, ?_, ?_, ⟨0, hm⟩,
      fun i _ => ⟨0, by simp⟩⟩
    · intro i j
      dsimp only
      split_ifs <;> positivity
    · intro α
      have : ∑ i, (if α i = 1 then (L i : ℝ) / q else 0) = (score L α : ℝ) / q := by
        rw [score]
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        generalize α i = b
        fin_cases b <;> simp
      rw [this, le_div_iff₀ hq, one_mul, Nat.cast_le]
      rfl
    · simp only [Fin.sum_univ_two, ite_true, zero_ne_one, ite_false, zero_add]
      rw [← sum_div]
      field_simp
      push_cast
      linarith

/-- The strings of Table 1 of the note. -/
def S₁₀ : Fin 10 → Fin 10 → Fin 2 :=
  ![![1,1,0,1,0,0,0,0,0,0], ![1,1,0,0,1,0,0,0,0,0], ![1,1,0,0,0,1,0,1,0,0],
    ![0,0,1,1,1,0,1,1,0,0], ![0,0,1,1,1,1,0,0,1,0], ![0,0,1,1,1,1,0,0,0,1],
    ![1,0,1,0,1,0,0,0,1,1], ![0,1,1,0,0,1,1,0,1,1], ![1,0,0,1,0,1,1,0,1,1],
    ![0,1,0,1,1,0,0,1,1,1]]

/-- The numerators of Table 1 of the note, over `99`. -/
def x₁₀ : Fin 10 → ℕ := ![4, 10, 37, 43, 3, 3, 21, 29, 27, 19]

/-- The value `98` is not a sum of weights. -/
lemma score_L₁₀_ne (α : Fin 10 → Fin 2) : score L₁₀ α ≠ 98 := by
  have key : ∀ a b c d e f g : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 2 → e ≤ 1 → f ≤ 1 → g ≤ 1 →
      ∀ h ≤ 2, 39 * a + 35 * b + 29 * c + 25 * d + 17 * e + 12 * f + 8 * g + 3 * h ≠ 98 := by
    intro a b c d e f g ha hb hc hd he hf hg h hh
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega
  have h : ∀ i, (α i : ℕ) ≤ 1 := fun i => by omega
  have := key (α 0) (α 1) (α 2) (α 3 + α 4) (α 5) (α 6) (α 7) (h 0) (h 1) (h 2)
    (by have := h 3; have := h 4; omega) (h 5) (h 6) (h 7) (α 8 + α 9)
    (by have := h 8; have := h 9; omega)
  intro hs
  apply this
  rw [← hs]
  simp [score, L₁₀, Fin.sum_univ_succ]
  ring

/-- A natural-number table of masses, over a common denominator. -/
lemma table_sum {r : ℕ} (y : Fin r → ℕ) (P : Fin r → Prop) [DecidablePred P] (N s : ℕ)
    (h : ∑ a, (if P a then y a else 0) = s) :
    ∑ a, (if P a then (y a : ℝ) / N else 0) = (s : ℝ) / N := by
  rw [← h]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

lemma game₁₀ : Game L₁₀ 2 99 where
  p_pos := by norm_num
  q_pos := by norm_num
  total := by decide
  gap α := by have := score_L₁₀_ne α; omega
  masses := by
    refine ⟨Fin 10, inferInstance, fun a => (x₁₀ a : ℝ) / (99 : ℕ), S₁₀, fun a => by positivity,
      by decide, fun i => ?_⟩
    rw [table_sum x₁₀ (fun a => S₁₀ a i = 1) 99 99 (by revert i; decide)]
    norm_num

end ExtremalMatrix
