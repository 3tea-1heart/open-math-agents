import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1

namespace BealBatch7_B4_2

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
  if (s == 1 || s == 2) && u < 49 * s ^ 3 then
    let v := 49 * s ^ 3 - u
    if 0 < v && v < u && Nat.gcd u v == 1 then
      let q := (u ^ 7 + v ^ 7) / (u + v)
      if q % 7 == 0 then notCube (q / 7) else true
    else true
  else true

private theorem okAll_true : ∀ (s : Fin 3) (u : Fin 301), okPair s.val u.val = true := by
  decide +kernel

end BealBatch7_B4_2

open BealBatch7_B4_2

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v s t hu hv hvu hcop _ _ hs _ _ _ _ _ _ _ _ _ _ huv _ _ _ _ heq
  have hs_lt : s < 3 := by
    by_contra hge
    have h1 : 3 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hchk := okAll_true ⟨s, hs_lt⟩ ⟨u, by omega⟩
  have hcond1 : ((s == 1 || s == 2) && u < 49 * s ^ 3) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  have hv_eq : 49 * s ^ 3 - u = v := by omega
  have hcond2 : (0 < v && v < u && Nat.gcd u v == 1) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hv, hvu⟩, hcop⟩
  have hmod7 : ((u ^ 7 + v ^ 7) / (u + v)) % 7 = 0 := by omega
  have hdiv7 : ((u ^ 7 + v ^ 7) / (u + v)) / 7 = t ^ 3 := by omega
  simp only [okPair, hcond1, hv_eq, hcond2, hmod7, ↓reduceIte, beq_self_eq_true] at hchk
  exact ne_cube_of_notCube hchk hdiv7.symm
