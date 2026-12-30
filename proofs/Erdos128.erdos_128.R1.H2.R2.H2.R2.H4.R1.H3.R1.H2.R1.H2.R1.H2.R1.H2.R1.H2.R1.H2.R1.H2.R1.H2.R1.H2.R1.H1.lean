import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Round two fractional coordinates when the corresponding cross coefficients vanish. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro B _ a p x M hx hp hdiag hM hmass
  -- Scale the input to the target mass. Nonnegative coefficients preserve the cost bound.
  let E (z : B → ℚ) := ∑ i, ∑ j, p i j * z i * z j
  let T := ∑ i, x i
  let r := M / T
  have hr : 0 ≤ r ∧ r ≤ 1 := by
    refine ⟨div_nonneg hM (hM.trans hmass), ?_⟩
    rcases eq_or_lt_of_le (hM.trans hmass) with h | h
    · simp [r, T, ← h]
    · exact (div_le_one (show 0 < T from h)).mpr hmass
  let z₀ (i : B) := r * x i
  have hz₀ : ∀ i, 0 ≤ z₀ i ∧ z₀ i ≤ x i := fun i =>
    ⟨mul_nonneg hr.1 (hx i).1, mul_le_of_le_one_left (hx i).1 hr.2⟩
  have hsum₀ : ∑ i, z₀ i = M := by
    change (∑ i, r * x i) = M
    rw [← Finset.mul_sum]
    change M / T * T = M
    by_cases h : T = 0
    · have hm : M = 0 := le_antisymm (h ▸ hmass) hM
      simp [h, hm]
    · exact div_mul_cancel₀ M h
  have hE₀ : E z₀ ≤ E x := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hz₀ i).2 (hp i j)) (hz₀ j).2
      (hz₀ j).1 (mul_nonneg (hp i j) (hx i).1)
  -- Among the admissible vectors, choose one with the fewest fractional coordinates.
  let F (z : B → ℚ) := univ.filter fun i => 0 < z i ∧ z i < a i
  let P (z : B → ℚ) := (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧ (∑ i, z i) = M ∧ E z ≤ E x
  have hex : ∃ k : ℕ, ∃ z, P z ∧ #(F z) = k :=
    ⟨#(F z₀), z₀, ⟨fun i => ⟨(hz₀ i).1, (hz₀ i).2.trans (hx i).2⟩, hsum₀, hE₀⟩, rfl⟩
  obtain ⟨y, hy, hmin⟩ := Nat.find_spec hex
  refine ⟨y, hy.1, hy.2.1, hy.2.2, ?_⟩
  intro i j hij hpij hpji
  by_contra h
  push Not at h
  have hi : 0 < y i ∧ y i < a i :=
    ⟨lt_of_le_of_ne (hy.1 i).1 h.1.symm, lt_of_le_of_ne (hy.1 i).2 h.2.1⟩
  have hj : 0 < y j ∧ y j < a j :=
    ⟨lt_of_le_of_ne (hy.1 j).1 h.2.2.1.symm, lt_of_le_of_ne (hy.1 j).2 h.2.2.2⟩
  -- Moving mass between i and j changes the cost by an affine function.
  let d (k : B) : ℚ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  let Y (s : ℚ) (k : B) := y k + s * d k
  have hdi : d i = 1 := by simp [d, hij]
  have hdj : d j = -1 := by simp [d, Ne.symm hij]
  have hdk (k : B) (hki : k ≠ i) (hkj : k ≠ j) : d k = 0 := by simp [d, hki, hkj]
  have hdd (k l : B) : p k l * d k * d l = 0 := by
    by_cases hk : k = i ∨ k = j
    · by_cases hl : l = i ∨ l = j
      · rcases hk with hk | hk <;> rcases hl with hl | hl <;>
          simp [hk, hl, hdiag, hpij, hpji]
      · push Not at hl
        simp [hdk l hl.1 hl.2]
    · push Not at hk
      simp [hdk k hk.1 hk.2]
  let slope := ∑ k, ∑ l, (p k l * y k * d l + p k l * d k * y l)
  have hline (s : ℚ) : E (Y s) = E y + s * slope := by
    have term (k l : B) :
        p k l * Y s k * Y s l = p k l * y k * y l +
          s * (p k l * y k * d l + p k l * d k * y l) := by
      dsimp only [Y]
      linear_combination s^2 * hdd k l
    change (∑ k, ∑ l, p k l * Y s k * Y s l) = _
    simp_rw [term, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hsum (s : ℚ) : (∑ k, Y s k) = M := by
    have hd : (∑ k, d k) = 0 := by simp [d, Finset.sum_sub_distrib]
    simp only [Y, Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, add_zero, hy.2.1]
  let L := min (y i) (a j - y j)
  let U := min (a i - y i) (y j)
  have hL : 0 ≤ L := le_min (hy.1 i).1 (sub_nonneg.mpr (hy.1 j).2)
  have hU : 0 ≤ U := le_min (sub_nonneg.mpr (hy.1 i).2) (hy.1 j).1
  have hbox (s : ℚ) (hsL : -L ≤ s) (hsU : s ≤ U) :
      ∀ k, 0 ≤ Y s k ∧ Y s k ≤ a k := by
    intro k
    rcases eq_or_ne k i with hki | hki
    · subst k
      have h₁ : L ≤ y i := min_le_left _ _
      have h₂ : U ≤ a i - y i := min_le_left _ _
      simp only [Y, hdi, mul_one]
      constructor <;> linarith
    · rcases eq_or_ne k j with hkj | hkj
      · subst k
        have h₁ : L ≤ a j - y j := min_le_right _ _
        have h₂ : U ≤ y j := min_le_right _ _
        simp only [Y, hdj, mul_neg, mul_one]
        constructor <;> linarith
      · simpa [Y, hdk k hki hkj] using hy.1 k
  have hbetter (s : ℚ) (hsL : -L ≤ s) (hsU : s ≤ U) (hcost : s * slope ≤ 0)
      (hsat : Y s i = 0 ∨ Y s i = a i ∨ Y s j = 0 ∨ Y s j = a j) : False := by
    have hsub : F (Y s) ⊆ F y := by
      intro k hk
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · simpa [hki] using hi
      by_cases hkj : k = j
      · simpa [hkj] using hj
      simpa [Y, hdk k hki hkj] using hk
    have hmiss (k : B) (hk : 0 < y k ∧ y k < a k)
        (hend : Y s k = 0 ∨ Y s k = a k) : k ∈ F y ∧ k ∉ F (Y s) := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hk, ?_⟩
      rcases hend with hzero | hfull
      · simp [hzero]
      · simp [hfull]
    have hwitness : ∃ k, k ∈ F y ∧ k ∉ F (Y s) := by
      rcases hsat with hs | hs | hs | hs
      · exact ⟨i, hmiss i hi (.inl hs)⟩
      · exact ⟨i, hmiss i hi (.inr hs)⟩
      · exact ⟨j, hmiss j hj (.inl hs)⟩
      · exact ⟨j, hmiss j hj (.inr hs)⟩
    obtain ⟨k, hky, hkY⟩ := hwitness
    have hstrict : F (Y s) ⊂ F y :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hkY (he ▸ hky)⟩
    have hle : E (Y s) ≤ E x := by
      rw [hline]
      linarith [hy.2.2]
    have hlt := Finset.card_lt_card hstrict
    rw [hmin] at hlt
    exact Nat.find_min hex hlt ⟨Y s, ⟨hbox s hsL hsU, hsum s, hle⟩, rfl⟩
  -- Choose the endpoint where the affine cost does not increase.
  by_cases hs : 0 ≤ slope
  · apply hbetter (-L) le_rfl (by linarith) (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)
    rcases le_total (y i) (a j - y j) with h | h
    · exact .inl (by simp [Y, hdi, L, min_eq_left h])
    · exact .inr (.inr (.inr (by dsimp [Y]; rw [hdj, show L = a j - y j from min_eq_right h]; ring)))
  · apply hbetter U (by linarith) le_rfl (mul_nonpos_of_nonneg_of_nonpos hU (le_of_not_ge hs))
    rcases le_total (a i - y i) (y j) with h | h
    · exact .inr (.inl (by dsimp [Y]; rw [hdi, show U = a i - y i from min_eq_left h]; ring))
    · exact .inr (.inr (.inl (by simp [Y, hdj, U, min_eq_right h])))
