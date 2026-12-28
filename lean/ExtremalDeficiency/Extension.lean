module

public import ExtremalDeficiency.Basic

/-! # Larger orders and dimensions (Lemmas 4 and 5 of the note) -/

@[expose] public section

open Finset

namespace ExtremalMatrix

variable {d n : ℕ}

/-- The sum over all indices but one. -/
lemma sum_ite_ne (K : (Fin d → Fin n) → ℝ) (β : Fin d → Fin n) :
    ∑ α, (if α = β then 0 else K α) = weight K - K β := by
  rw [eq_sub_iff_add_eq, weight, ← Finset.sum_ite_eq' univ β K |>.trans (ite_eq_left (mem_univ β)),
    ← sum_add_distrib]
  exact sum_congr rfl fun α _ => by split_ifs <;> simp

/-- Lemma 4 of the note: a new level in every direction. -/
theorem Certified.order {A : Matrix01 d n} {δ : ℝ} (h : Certified A δ) :
    ∃ B : Matrix01 d (n + 1), Certified B δ := by
  classical
  obtain ⟨l, hl, hA, hw, i₀, hz⟩ := h.cover
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact i₀.elim0)
  let l' : Fin d → Fin (n + 1) → ℝ := fun i => Fin.snoc (l i) (if i = i₀ then 1 else 0)
  have l'_last : ∀ i, l' i (Fin.last n) = if i = i₀ then 1 else 0 := fun i => by simp [l']
  have l'_cast : ∀ i j, l' i (Fin.castSucc j) = l i j := fun i j => by simp [l']
  have hl' : ∀ i j, 0 ≤ l' i j := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [l'_last]; split_ifs <;> norm_num
    · rw [l'_cast]; exact hl i j
  have one_le : ∀ β : Fin d → Fin (n + 1), β i₀ = Fin.last n → 1 ≤ ∑ i, l' i (β i) := by
    intro β hβ
    refine le_trans ?_ (single_le_sum (f := fun i => l' i (β i)) (fun i _ => hl' _ _) (mem_univ i₀))
    simp [hβ, l'_last]
  have hcast : ∀ α : Fin d → Fin n, ∑ i, l' i (Fin.castSucc (α i)) = ∑ i, l i (α i) :=
    fun α => sum_congr rfl fun i _ => l'_cast _ _
  refine ⟨{β | 1 ≤ ∑ i, l' i (β i)}, h.pos, ?_, ?_, l', hl', fun _ => Iff.rfl, ?_, i₀,
    fun i hi => ⟨Fin.last n, by simp [l'_last, hi]⟩⟩
  · intro β hβ
    have hβ₀ : β i₀ ≠ Fin.last n := fun h => hβ (one_le β h)
    have hz' : ∀ i, ∃ z : Fin n, i ≠ i₀ → l i z = 0 := by
      intro i
      by_cases hi : i = i₀
      · exact ⟨(β i₀).castPred hβ₀, fun h => absurd hi h⟩
      · obtain ⟨z, hz⟩ := hz i hi
        exact ⟨z, fun _ => hz⟩
    choose z hz using hz'
    -- `β` with the new level replaced by a level of weight `0`
    let β' : Fin d → Fin n := fun i => if h : β i = Fin.last n then z i else (β i).castPred h
    have β'_cast : ∀ i, β i ≠ Fin.last n → Fin.castSucc (β' i) = β i := by
      intro i hi; simp [β', hi]
    have β'_last : ∀ i, β i = Fin.last n → β' i = z i := by intro i hi; simp [β', hi]
    have hβ' : β' ∉ A := by
      rw [hA]
      refine fun h => hβ (h.trans_eq (sum_congr rfl fun i _ => ?_))
      by_cases hi : β i = Fin.last n
      · have hi₀ : i ≠ i₀ := by rintro rfl; exact hβ₀ hi
        rw [β'_last i hi, hz i hi₀, hi, l'_last, ite_eq_right hi₀]
      · rw [← l'_cast, β'_cast i hi]
    obtain ⟨K, hK⟩ := h.fill β' hβ'
    let γ : Fin d → Fin (n + 1) := fun i =>
      if β i = Fin.last n then Fin.castSucc (z i) else Fin.last n
    refine exists_polydiagonal hd
      (Sum.elim K (fun b : Bool => if b then K β' else 1 - K β'))
      (Sum.elim (fun α => if α = β' then β else fun i => Fin.castSucc (α i))
        (fun b : Bool => if b then γ else fun _ => Fin.last n)) ?_ ?_ ?_
    · rintro (α | _ | _)
      · exact hK.1.nonneg α
      · simpa using hK.1.le_one hd β'
      · simpa using hK.1.nonneg β'
    · rintro (α | _ | _) hx
      · by_cases hα : α = β'
        · simp [hα]
        · have : α ∈ A := by
            by_contra hA'
            exact hx (hK.1.support α (by simp [hα, hA']))
          refine Or.inr ?_
          simpa [hα, hcast] using (hA α).1 this
      · exact Or.inr (one_le _ (by simp))
      · exact Or.inr (one_le _ (by simp [γ, hβ₀]))
    · intro i j
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ite_true,
        Bool.false_eq_true, ite_false]
      have hK1 : ∀ j', ∑ α, (if α i = j' then K α else 0) = 1 := fun j' => by
        rw [← sum_filter]; exact hK.hyperplaneSum_eq i j'
      by_cases hi : β i = Fin.last n
      · -- moving the mass at `β'` changes the sums, and `γ` restores them
        have key : ∑ α, (if (if α = β' then β else fun i => Fin.castSucc (α i)) i = j
              then K α else 0) =
            ∑ α, (if Fin.castSucc (α i) = j then K α else 0)
              + ((if Fin.last n = j then K β' else 0) - if Fin.castSucc (z i) = j then K β' else 0) := by
          rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Finset.sum_eq_single β']
          · simp [hi, β'_last i hi]
          · intro α _ hα; simp [hα]
          · simp
        refine (congrArg (· + _) key).trans ?_
        simp only [γ, hi, ite_true]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [Fin.castSucc_ne_last]
        · simp [Fin.castSucc_inj, hK1, (Fin.castSucc_ne_last _).symm]
      · have key : ∀ α, (if α = β' then β else fun i => Fin.castSucc (α i)) i =
            Fin.castSucc (α i) := by
          intro α
          split_ifs with hα
          · rw [hα, β'_cast i hi]
          · rfl
        have key' : ∑ α, (if (if α = β' then β else fun i => Fin.castSucc (α i)) i = j
              then K α else 0) = ∑ α, (if Fin.castSucc (α i) = j then K α else 0) :=
          sum_congr rfl fun α _ => by rw [key]
        refine (congrArg (· + _) key').trans ?_
        simp only [γ, hi, ite_false]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [Fin.castSucc_ne_last]
        · simp [Fin.castSucc_inj, hK1, (Fin.castSucc_ne_last _).symm]
  · obtain ⟨K, hK, hKw⟩ := h.opt
    obtain ⟨K', hK', hw'⟩ := exists_polyplex (A := {β | 1 ≤ ∑ i, l' i (β i)})
      (Sum.elim K (fun _ : Unit => (1 : ℝ)))
      (Sum.elim (fun α i => Fin.castSucc (α i)) (fun _ _ => Fin.last n)) (by
        rintro (α | _)
        · exact hK.nonneg α
        · exact zero_le_one) (by
        rintro (α | _) hx
        · have : α ∈ A := by
            by_contra hA'
            exact hx (hK.support α hA')
          simpa [hcast] using (hA α).1 this
        · exact one_le _ rfl) (by
        intro i j
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [Fin.castSucc_ne_last]
        · have := hK.sum_le i j
          rw [hyperplaneSum, sum_filter] at this
          simpa [Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm] using this)
    refine ⟨K', hK', ?_⟩
    rw [hw']
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton]
    change weight K + 1 = _
    rw [hKw]; push_cast; ring
  · simp only [Fin.sum_univ_castSucc, l'_last, l'_cast, sum_add_distrib, hw]
    simp; ring

/-- Lemma 5 of the note: a new direction that does not matter. -/
theorem Certified.dim {A : Matrix01 d n} {δ : ℝ} (h : Certified A δ) (hn : 2 ≤ n) :
    ∃ B : Matrix01 (d + 1) n, Certified B δ := by
  classical
  obtain ⟨l, hl, hA, hw, i₀, hz⟩ := h.cover
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact i₀.elim0)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let l' : Fin (d + 1) → Fin n → ℝ := Fin.snoc (α := fun _ => Fin n → ℝ) l 0
  have l'_last : l' (Fin.last d) = 0 := by simp [l']
  have l'_cast : ∀ i, l' (Fin.castSucc i) = l i := fun i => by simp [l']
  have hsnoc_cast : ∀ (α : Fin d → Fin n) (a : Fin n) (i : Fin d),
      (Fin.snoc (α := fun _ => Fin n) α a : Fin (d + 1) → Fin n) (Fin.castSucc i) = α i :=
    fun α a i => by simp
  have hsnoc_last : ∀ (α : Fin d → Fin n) (a : Fin n),
      (Fin.snoc (α := fun _ => Fin n) α a : Fin (d + 1) → Fin n) (Fin.last d) = a :=
    fun α a => by simp
  refine ⟨{β | (fun i => β (Fin.castSucc i)) ∈ A}, h.pos, ?_, ?_, l', ?_, ?_, ?_,
    Fin.castSucc i₀, ?_⟩
  · intro β hβ
    obtain ⟨K, hK⟩ := h.fill _ hβ
    set α₀ : Fin d → Fin n := fun i => β (Fin.castSucc i) with hα₀
    have hk0 := hK.1.nonneg α₀
    have hk1 := hK.1.le_one hd α₀
    have hpos : 0 < n - K α₀ := by linarith
    -- the fraction of a value of `K` that goes to level `a`
    let y : Fin n → ℝ := fun a => if a = β (Fin.last d) then (1 - K α₀) / (n - K α₀)
      else 1 / (n - K α₀)
    have hy : ∑ a, y a = 1 := by
      have : ∀ a, y a = 1 / (n - K α₀) - if a = β (Fin.last d) then K α₀ / (n - K α₀) else 0 := by
        intro a; simp only [y]; split_ifs <;> ring
      simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hy0 : ∀ a, 0 ≤ y a := by
      intro a; simp only [y]; split_ifs
      · exact div_nonneg (by linarith) hpos.le
      · positivity
    refine exists_polydiagonal (by omega)
      (fun p : (Fin d → Fin n) × Fin n =>
        if p.1 = α₀ then (if p.2 = β (Fin.last d) then K α₀ else 0) else K p.1 * y p.2)
      (fun p => Fin.snoc (α := fun _ => Fin n) p.1 p.2) ?_ ?_ ?_
    · rintro ⟨α, a⟩
      dsimp only
      split_ifs
      · exact hk0
      · exact le_rfl
      · exact mul_nonneg (hK.1.nonneg α) (hy0 a)
    · rintro ⟨α, a⟩ hx
      by_cases hα : α = α₀
      · by_cases ha : a = β (Fin.last d)
        · refine Or.inl ?_
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [hsnoc_last, ha]
          · rw [hsnoc_cast, hα]
        · simp [hα, ha] at hx
      · refine Or.inr ?_
        simp only [hα, ite_false] at hx
        have : α ∈ A := by
          by_contra hA'
          exact hx (by rw [hK.1.support α (by simp [hα, hA']), zero_mul])
        simpa [hsnoc_cast] using this
    · intro i j
      rw [Fintype.sum_prod_type]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [hsnoc_last, sum_ite_eq', mem_univ, ite_true]
        have : ∀ α, (if α = α₀ then (if j = β (Fin.last d) then K α₀ else 0) else K α * y j) =
            (if α = α₀ then (if j = β (Fin.last d) then K α₀ else 0) else 0) +
              (if α = α₀ then 0 else K α) * y j := by
          intro α; split_ifs <;> simp
        simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, sum_ite_ne,
          hK.2, y]
        split_ifs <;> field_simp <;> ring
      · simp only [hsnoc_cast]
        rw [← hK.hyperplaneSum_eq i j, hyperplaneSum, sum_filter]
        refine sum_congr rfl fun α _ => ?_
        by_cases hj : α i = j
        · simp only [hj, ite_true]
          by_cases hα : α = α₀
          · simp [hα]
          · simp only [hα, ite_false]
            rw [← mul_sum, hy, mul_one]
        · simp [hj]
  · obtain ⟨K, hK, hKw⟩ := h.opt
    obtain ⟨K', hK', hw'⟩ := exists_polyplex
      (A := {β : Fin (d + 1) → Fin n | (fun i => β (Fin.castSucc i)) ∈ A})
      (fun p : (Fin d → Fin n) × Fin n => K p.1 / n)
      (fun p => Fin.snoc (α := fun _ => Fin n) p.1 p.2)
      (fun p => div_nonneg (hK.nonneg _) (by linarith)) (by
        rintro ⟨α, a⟩ hx
        have : α ∈ A := by
          by_contra hA'
          exact hx (by simp [hK.support α hA'])
        simpa [hsnoc_cast] using this) (by
        intro i j
        rw [Fintype.sum_prod_type]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [hsnoc_last, sum_ite_eq', mem_univ, ite_true]
          rw [← sum_div]
          change weight K / n ≤ 1
          rw [div_le_one (by linarith), hKw]
          linarith [h.pos]
        · simp only [hsnoc_cast]
          refine le_of_eq_of_le ?_ (hK.sum_le i j)
          rw [hyperplaneSum, sum_filter]
          refine sum_congr rfl fun α _ => ?_
          split_ifs
          · simp; field_simp
          · simp)
    refine ⟨K', hK', ?_⟩
    rw [hw', Fintype.sum_prod_type, ← hKw, weight]
    refine sum_congr rfl fun α _ => ?_
    simp; field_simp
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [l'_last]
    · rw [l'_cast]; exact hl i j
  · intro β
    change _ ∈ A ↔ _
    rw [hA, Fin.sum_univ_castSucc]
    simp [l'_last, l'_cast]
  · rw [Fin.sum_univ_castSucc]
    simp [l'_last, l'_cast, hw]
  · intro i
    refine Fin.lastCases (fun _ => ⟨⟨0, by omega⟩, by simp [l'_last]⟩) (fun i hi => ?_) i
    rw [l'_cast]
    exact hz i fun h => hi (h ▸ rfl)

/-- From order `2` and dimension `d` to all larger orders and dimensions. -/
theorem Certified.extend {A : Matrix01 d 2} {δ : ℝ} (h : Certified A δ) {n' d' : ℕ} (hn : 2 ≤ n')
    (hd : d ≤ d') : ∃ B : Matrix01 d' n', Certified B δ := by
  have h1 : ∃ B : Matrix01 d n', Certified B δ := by
    induction n', hn using Nat.le_induction with
    | base => exact ⟨A, h⟩
    | succ _ _ ih => obtain ⟨B, hB⟩ := ih; exact hB.order
  induction d', hd using Nat.le_induction with
  | base => exact h1
  | succ _ _ ih => obtain ⟨B, hB⟩ := ih; exact hB.dim hn

end ExtremalMatrix
