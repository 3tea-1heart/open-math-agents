import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H3_R1

/-!
In the branch where both exponents are at least two, the two prime
powers already give n + 12 ≥ 7² · 11².
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H3_R1.H1 := by
  intro n p q a b hn _ _ _ _ _ _ _ _ _ _ _ hp hpq _ hq ha hb h
  have hq' : 11 ≤ q := by omega
  have bound : 7 ^ 2 * 11 ^ 2 ≤ n + 12 := by
    rw [h]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) ha))
      ((Nat.pow_le_pow_left hq' 2).trans (Nat.pow_le_pow_right (by omega) hb))
  omega
