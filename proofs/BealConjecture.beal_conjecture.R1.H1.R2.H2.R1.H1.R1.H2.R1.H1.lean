import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1

namespace BealBatch7_B2

private def cbrtLoop (m lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 >= hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid * mid <= m then cbrtLoop m mid hi fuel
      else cbrtLoop m lo mid fuel

private def notCube (m : ℕ) : Bool :=
  let lo := cbrtLoop m 0 (m + 2) 64
  lo * lo * lo < m && m < (lo + 1) * (lo + 1) * (lo + 1)

private lemma pow_three_eq (x : ℕ) : x ^ 3 = x * x * x := by
  simp [Nat.pow_succ]

private lemma ne_cube_of_notCube {m t : ℕ} (h : notCube m = true) : t ^ 3 ≠ m := by
  simp only [notCube, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  set lo := cbrtLoop m 0 (m + 2) 64
  intro ht
  by_cases hle : t ≤ lo
  · have := Nat.pow_le_pow_left hle 3
    rw [pow_three_eq lo] at this
    omega
  · have := Nat.pow_le_pow_left (show lo + 1 ≤ t by omega) 3
    rw [pow_three_eq (lo + 1)] at this
    omega

private def okPair (s u : ℕ) : Bool :=
  if (s == 4 || s == 5 || s == 8) && u < s ^ 3 then
    let v := s ^ 3 - u
    if 0 < v && v < u && Nat.gcd u v == 1 then
      notCube ((u ^ 7 + v ^ 7) / (u + v))
    else true
  else true

private theorem okAll_true : ∀ (s : Fin 9) (u : Fin 301), okPair s.val u.val = true := by
  decide +kernel

end BealBatch7_B2

open BealBatch7_B2

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v s t hu hv hvu hcop hs _ _ _ _ _ _ hns3 hns7 _ _ _ _ huv _ _ heq
  have hs_lt : s < 9 := by
    by_contra hge
    have h1 : 9 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hs_cases : s = 4 ∨ s = 5 ∨ s = 8 := by
    have h6 : s ≠ 6 := fun h => hns3 (by rw [h]; decide)
    have h7 : s ≠ 7 := fun h => hns7 (by rw [h])
    omega
  have hchk := okAll_true ⟨s, hs_lt⟩ ⟨u, by omega⟩
  have hcond1 : ((s == 4 || s == 5 || s == 8) && u < s ^ 3) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨by rcases hs_cases with rfl | rfl | rfl <;> simp, by omega⟩
  have hv_eq : s ^ 3 - u = v := by omega
  have hcond2 : (0 < v && v < u && Nat.gcd u v == 1) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hv, hvu⟩, hcop⟩
  simp only [okPair, hcond1, hv_eq, hcond2, ↓reduceIte] at hchk
  exact ne_cube_of_notCube hchk heq.symm
