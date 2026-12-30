import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Clear the denominator of the split block in a block cut. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro B _ _ A p M K hp hcut T j r hj hA hr hm
  let s : ℚ := (r : ℚ) / A j
  let y (i : B) : ℚ := if i ∈ T then 1 else if i = j then s else 0
  have hAq : (0 : ℚ) < A j := by exact_mod_cast hA
  have hs : (A j : ℚ) * s = r := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hAq.ne'
  have hsBounds : s ∈ Set.Icc (0 : ℚ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hAq.le, (div_le_one hAq).mpr (by exact_mod_cast hr)⟩
  have hy (i : B) : y i ∈ Set.Icc 0 1 := by
    by_cases hi : i ∈ T
    · simp [y, hi]
    · by_cases hij : i = j
      · subst i
        simpa [y, hj] using hsBounds
      · simp [y, hi, hij]
  have hyEnd (i : B) (hi : i ≠ j) : y i = 0 ∨ y i = 1 := by
    by_cases ht : i ∈ T <;> simp [y, ht, hi]
  have hyPair (i l : B) (hil : i ≠ l) : y i = 0 ∨ y i = 1 ∨ y l = 0 ∨ y l = 1 := by
    by_cases hi : i = j
    · subst i
      exact Or.inr (Or.inr (hyEnd l hil.symm))
    · rcases hyEnd i hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have weighted (f : B → ℚ) : (∑ i, f i * y i) = (∑ i ∈ T, f i) + f j * s := by
    calc
      _ = ∑ i, ((if i ∈ T then f i else 0) + (if i = j then f j * s else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i
          simp [y, hj]
        · by_cases ht : i ∈ T <;> simp [y, hi, ht]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp
  have hyMass : (∑ i, (A i : ℚ) * y i) = M := by
    rw [weighted, hs]
    exact_mod_cast hm
  have hcost := hcut y hy hyMass hyPair
  have hscale (i : B) :
      (A j : ℚ) * (∑ l ∈ T, (p i l : ℚ)) + (A j : ℚ) * ((p i j : ℚ) * s) =
      (∑ l ∈ T, (A j : ℚ) * p i l) + (r : ℚ) * p i j := by
    rw [mul_sum]
    have heq : (A j : ℚ) * ((p i j : ℚ) * s) = r * p i j := by
      linear_combination (p i j : ℚ) * hs
    rw [heq]
  have hrow (i : B) :
      (∑ l, (p i l : ℚ) * y i * y l) =
        ((∑ l ∈ T, (p i l : ℚ)) + (p i j : ℚ) * s) * y i := by
    calc
      _ = (∑ l, (p i l : ℚ) * y l) * y i := by
        rw [sum_mul]
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by rw [weighted]
  have hsum :
      (A j : ℚ) * (∑ i, ∑ l, (p i l : ℚ) * y i * y l) =
        ∑ i ∈ T, ((∑ l ∈ T, (A j : ℚ) * p i l) + (r : ℚ) * (p i j + (p j i : ℚ))) := by
    simp_rw [hrow]
    rw [weighted, hp j, Nat.cast_zero, zero_mul, add_zero, mul_add, mul_sum]
    have hleft :
        (∑ i ∈ T, (A j : ℚ) * ((∑ l ∈ T, (p i l : ℚ)) + (p i j : ℚ) * s)) =
          ∑ i ∈ T, ((∑ l ∈ T, (A j : ℚ) * p i l) + (r : ℚ) * p i j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_add, hscale]
    rw [hleft]
    have hright : (A j : ℚ) * ((∑ l ∈ T, (p j l : ℚ)) * s) =
        ∑ i ∈ T, (r : ℚ) * (p j i : ℚ) := by
      rw [← mul_sum]
      linear_combination (∑ l ∈ T, (p j l : ℚ)) * hs
    rw [hright, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hscaled := mul_lt_mul_of_pos_left hcost hAq
  rw [mul_left_comm (A j : ℚ) 25, hsum] at hscaled
  exact_mod_cast hscaled
