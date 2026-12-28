module

public import ExtremalDeficiency.Game

/-! # Multiplying the deficiency by `2/111` (Lemma 6 and Theorem 7 of the note) -/

@[expose] public section

open Finset

namespace ExtremalMatrix

/-- The weight vector `a` of the note. -/
def aVec : Fin 10 → ℕ := ![50, 44, 29, 23, 23, 17, 17, 5, 5, 5]

/-- The set `S₀`, of weight `109`. -/
def S₀ : Fin 10 → Fin 2 := ![1, 1, 0, 0, 0, 0, 0, 1, 1, 1]

/-- The complement `S₁` of `S₀`, also of weight `109`. -/
def S₁ : Fin 10 → Fin 2 := ![0, 0, 1, 1, 1, 1, 1, 0, 0, 0]

/-- The sets of weight `111` in the table of Lemma 6. -/
def Sₐ : Fin 9 → Fin 10 → Fin 2 :=
  ![![1,1,0,0,0,1,0,0,0,0], ![1,1,0,0,0,0,1,0,0,0], ![0,1,0,1,0,1,1,1,1,0],
    ![0,1,0,0,1,1,1,1,0,1], ![0,1,0,0,1,1,1,0,1,1], ![0,1,1,1,0,0,0,1,1,1],
    ![0,1,1,0,1,0,0,1,1,1], ![1,0,0,1,1,0,0,1,1,1], ![1,0,1,0,0,0,1,1,1,1]]

/-- The numerators of that table, over `111`. -/
def xₐ : Fin 9 → ℕ := ![50, 16, 10, 10, 10, 28, 18, 42, 34]

/-- The values `108` and `110` are not sums of entries of `a`. -/
lemma score_aVec (α : Fin 10 → Fin 2) :
    111 ≤ score aVec α ∨ score aVec α = 109 ∨ score aVec α ≤ 107 := by
  have key : ∀ a b c d e : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 2 → e ≤ 2 → ∀ f ≤ 3,
      50 * a + 44 * b + 29 * c + 23 * d + 17 * e + 5 * f ≠ 108 ∧
      50 * a + 44 * b + 29 * c + 23 * d + 17 * e + 5 * f ≠ 110 := by
    intro a b c d e ha hb hc hd he f hf
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega
  have h : ∀ i, (α i : ℕ) ≤ 1 := fun i => by omega
  have := key (α 0) (α 1) (α 2) (α 3 + α 4) (α 5 + α 6) (h 0) (h 1) (h 2)
    (by have := h 3; have := h 4; omega) (by have := h 5; have := h 6; omega)
    (α 7 + α 8 + α 9) (by have := h 7; have := h 8; have := h 9; omega)
  have hs : score aVec α = 50 * (α 0 : ℕ) + 44 * (α 1 : ℕ) + 29 * (α 2 : ℕ)
      + 23 * (α 3 + α 4 : ℕ) + 17 * (α 5 + α 6 : ℕ) + 5 * (α 7 + α 8 + α 9 : ℕ) := by
    simp [score, aVec, Fin.sum_univ_succ]
    ring
  omega

/-- The weights `(q a, 2 L)`. -/
def mulWeights {m : ℕ} (L : Fin m → ℕ) (q : ℕ) : Fin (10 + m) → ℕ :=
  Fin.append (fun i => q * aVec i) (fun i => 2 * L i)

lemma score_mulWeights {m : ℕ} (L : Fin m → ℕ) (q : ℕ) (α : Fin (10 + m) → Fin 2) :
    score (mulWeights L q) α = q * score aVec (fun i => α (Fin.castAdd m i))
      + 2 * score L (fun i => α (Fin.natAdd 10 i)) := by
  simp [score, mulWeights, Fin.sum_univ_add, mul_sum, mul_assoc]

lemma score_mulWeights_append {m : ℕ} (L : Fin m → ℕ) (q : ℕ) (S : Fin 10 → Fin 2)
    (R : Fin m → Fin 2) :
    score (mulWeights L q) (Fin.append S R) = q * score aVec S + 2 * score L R := by
  simp [score_mulWeights]

/-- Theorem 7 of the note. -/
theorem Game.mul {m : ℕ} {L : Fin m → ℕ} {p q : ℕ} (h : Game L p q) (hm : 1 ≤ m) :
    Game (mulWeights L q) (2 * p) (111 * q) where
  p_pos := by have := h.p_pos; omega
  q_pos := by have := h.q_pos; omega
  total := by
    have h1 : ∑ i, aVec i = 218 := by decide
    have h2 := h.total
    have h3 : ∑ i, mulWeights L q i = q * 218 + 2 * ∑ i, L i := by
      simp [mulWeights, Fin.sum_univ_add, ← mul_sum, h1]
    omega
  gap α := by
    rw [score_mulWeights]
    have hR := h.gap fun i => α (Fin.natAdd 10 i)
    have hle : score L (fun i => α (Fin.natAdd 10 i)) ≤ ∑ i, L i :=
      sum_le_sum fun i _ => by
        have : (α (Fin.natAdd 10 i) : ℕ) ≤ 1 := by omega
        exact (Nat.mul_le_mul_left _ this).trans_eq (mul_one _)
    have ht := h.total
    rcases score_aVec fun i => α (Fin.castAdd m i) with h1 | h1 | h1
    · have := Nat.mul_le_mul_left q h1
      omega
    · rw [h1]
      omega
    · have := Nat.mul_le_mul_left q h1
      omega
  masses := by
    obtain ⟨ι, _, x, S, hx, hS, hs⟩ := h.masses
    have hq : (0 : ℝ) < q := by exact_mod_cast h.q_pos
    have hp : (0 : ℝ) < p := by exact_mod_cast h.p_pos
    have hw := sum_masses h.q_pos h.total hS hs
    have hW1 : 1 ≤ ∑ a, x a := by
      rw [← hs ⟨0, hm⟩]
      exact sum_le_sum fun a _ => by split_ifs; exacts [le_rfl, hx a]
    set W := ∑ a, x a with hW
    set δ : ℝ := p / q with hδ
    have hδ0 : 0 < δ := by positivity
    have hδW : δ + W = 2 := by linarith
    have hW0 : W ≠ 0 := by linarith
    -- the two halves of the mass, on `S₀` and `S₁`
    set y₀ : ℝ := (W - δ * (31 / 111)) / 2 with hy₀
    set y₁ : ℝ := (W + δ * (31 / 111)) / 2 with hy₁
    have hy₀' : 0 ≤ y₀ := by linarith
    have hy₁' : 0 ≤ y₁ := by linarith
    refine ⟨Fin 9 ⊕ ι ⊕ ι, inferInstance,
      Sum.elim (fun s => δ / 2 * ((xₐ s : ℝ) / (111 : ℕ)))
        (Sum.elim (fun a => y₀ / W * x a) (fun a => y₁ / W * x a)),
      Sum.elim (fun s => Fin.append (Sₐ s) (fun _ => 0))
        (Sum.elim (fun a => Fin.append S₀ (S a)) (fun a => Fin.append S₁ (S a))), ?_, ?_, ?_⟩
    · rintro (s | a | a)
      · simp only [Sum.elim_inl]; positivity
      · exact mul_nonneg (div_nonneg hy₀' (by linarith)) (hx a)
      · exact mul_nonneg (div_nonneg hy₁' (by linarith)) (hx a)
    · have e0 : score aVec S₀ = 109 := by decide
      have e1 : score aVec S₁ = 109 := by decide
      have e2 : ∀ s, score aVec (Sₐ s) = 111 := by decide
      rintro (s | a | a)
      · simp only [Sum.elim_inl, score_mulWeights_append, e2]
        simp [score, mul_comm]
      · simp only [Sum.elim_inl, Sum.elim_inr, score_mulWeights_append, e0, hS]; ring
      · simp only [Sum.elim_inr, score_mulWeights_append, e1, hS]; ring
    · intro i
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        have t : ∑ s, (if Sₐ s i = 1 then (xₐ s : ℝ) / (111 : ℕ) else 0)
            = ((if S₀ i = 1 then 142 else 80 : ℕ) : ℝ) / (111 : ℕ) :=
          table_sum xₐ (fun s => Sₐ s i = 1) 111 _ (by revert i; decide)
        have t' : ∑ s, (if Sₐ s i = 1 then δ / 2 * ((xₐ s : ℝ) / (111 : ℕ)) else 0)
            = δ / 2 * (((if S₀ i = 1 then 142 else 80 : ℕ) : ℝ) / (111 : ℕ)) := by
          rw [← t, mul_sum]
          exact sum_congr rfl fun s _ => by split_ifs <;> simp
        have hco : S₁ i = 1 ↔ ¬ S₀ i = 1 :=
          (by decide : ∀ i, S₁ i = 1 ↔ ¬ S₀ i = 1) i
        have hsum : ∀ y : ℝ, ∑ a, y / W * x a = y := fun y => by
          rw [← mul_sum, ← hW]; field_simp
        rw [t']
        by_cases hi : S₀ i = 1
        · simp only [hco, hi, ite_true, not_true_eq_false, ite_false, sum_const_zero, hsum]
          push_cast
          linarith
        · simp only [hco, hi, ite_true, not_false_eq_true, ite_false, sum_const_zero, hsum]
          push_cast
          linarith
      · simp only [Fin.append_right]
        have hsum : ∀ y : ℝ, ∑ a, (if S a i = 1 then y / W * x a else 0) = y / W := fun y => by
          refine Eq.trans ?_ ((congrArg (y / W * ·) (hs i)).trans (mul_one _))
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [hsum, hsum]
        have : y₀ / W + y₁ / W = 1 := by field_simp; linarith
        simpa using this

/-- The starting point: one voter of weight `1`, threshold `1`. -/
lemma game_one : Game (m := 1) (fun _ => 1) 1 1 where
  p_pos := one_pos
  q_pos := one_pos
  total := by simp
  gap α := by have : score (fun _ : Fin 1 => 1) α = α 0 := by simp [score]
              omega
  masses := ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 1, fun _ => zero_le_one,
    fun _ => by simp [score], fun _ => by simp⟩

lemma exists_game (k : ℕ) :
    ∃ (m : ℕ) (L : Fin m → ℕ), m = 10 * k + 1 ∧ Game L (2 ^ k) (111 ^ k) := by
  induction k with
  | zero => exact ⟨1, _, rfl, game_one⟩
  | succ k ih =>
    obtain ⟨m, L, hm, hL⟩ := ih
    refine ⟨10 + m, mulWeights L (111 ^ k), by omega, ?_⟩
    rw [pow_succ', pow_succ']
    exact hL.mul (by omega)

end ExtremalMatrix
