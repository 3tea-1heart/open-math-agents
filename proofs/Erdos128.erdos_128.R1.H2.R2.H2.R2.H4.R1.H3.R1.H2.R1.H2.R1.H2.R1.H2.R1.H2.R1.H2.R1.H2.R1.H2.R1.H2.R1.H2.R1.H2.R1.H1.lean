import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Round an exact mass cut by moving mass between fractional blocks. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro B _ a p x M hx hp hdiag hmass
  let E (z : B → ℚ) := ∑ i, ∑ j, p i j * z i * z j
  -- Among the admissible vectors, choose one with the fewest fractional coordinates.
  let F (z : B → ℚ) := univ.filter fun i => 0 < z i ∧ z i < a i
  let P (z : B → ℚ) := (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧ (∑ i, z i) = M ∧ E z ≤ E x
  have hex : ∃ k : ℕ, ∃ z, P z ∧ #(F z) = k :=
    ⟨#(F x), x, ⟨hx, hmass, le_rfl⟩, rfl⟩
  obtain ⟨y, hy, hmin⟩ := Nat.find_spec hex
  refine ⟨y, hy.1, hy.2.1, hy.2.2, ?_⟩
  intro i j hij
  by_contra h
  push Not at h
  have hi : 0 < y i ∧ y i < a i :=
    ⟨lt_of_le_of_ne (hy.1 i).1 h.1.symm, lt_of_le_of_ne (hy.1 i).2 h.2.1⟩
  have hj : 0 < y j ∧ y j < a j :=
    ⟨lt_of_le_of_ne (hy.1 j).1 h.2.2.1.symm, lt_of_le_of_ne (hy.1 j).2 h.2.2.2⟩
  -- Moving mass between i and j gives a nonpositive quadratic coefficient.
  let d (k : B) : ℚ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  let Y (s : ℚ) (k : B) := y k + s * d k
  have hdi : d i = 1 := by simp [d, hij]
  have hdj : d j = -1 := by simp [d, Ne.symm hij]
  have hdk (k : B) (hki : k ≠ i) (hkj : k ≠ j) : d k = 0 := by simp [d, hki, hkj]
  have hdd (k l : B) : p k l * d k * d l ≤ 0 := by
    by_cases hk : k = i ∨ k = j
    · by_cases hl : l = i ∨ l = j
      · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
          simp [hdi, hdj, hdiag, hp]
      · push Not at hl
        simp [hdk l hl.1 hl.2]
    · push Not at hk
      simp [hdk k hk.1 hk.2]
  let slope := ∑ k, ∑ l, (p k l * y k * d l + p k l * d k * y l)
  have hline (s : ℚ) : E (Y s) ≤ E y + s * slope := by
    calc
      _ ≤ ∑ k, ∑ l, (p k l * y k * y l +
          s * (p k l * y k * d l + p k l * d k * y l)) := by
        apply sum_le_sum
        intro k _
        apply sum_le_sum
        intro l _
        dsimp only [Y]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (hdd k l)]
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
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
      linarith only [hline s, hy.2.2, hcost]
    have hlt := Finset.card_lt_card hstrict
    rw [hmin] at hlt
    exact Nat.find_min hex hlt ⟨Y s, ⟨hbox s hsL hsU, hsum s, hle⟩, rfl⟩
  -- Choose the endpoint whose linear term is nonpositive.
  by_cases hs : 0 ≤ slope
  · apply hbetter (-L) le_rfl (by linarith) (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)
    rcases le_total (y i) (a j - y j) with h | h
    · exact .inl (by simp [Y, hdi, L, min_eq_left h])
    · exact .inr (.inr (.inr (by dsimp [Y]; rw [hdj, show L = a j - y j from min_eq_right h]; ring)))
  · apply hbetter U (by linarith) le_rfl (mul_nonpos_of_nonneg_of_nonpos hU (le_of_not_ge hs))
    rcases le_total (a i - y i) (y j) with h | h
    · exact .inr (.inl (by dsimp [Y]; rw [hdi, show U = a i - y i from min_eq_left h]; ring))
    · exact .inr (.inr (.inl (by simp [Y, hdj, U, min_eq_right h])))
