import OMAReductions.R_mo_241732_R1_H1_R1


private lemma four_sq_lt_two_pow : ∀ L : ℕ, 14 ≤ L → 4 * L ^ 2 < 2 ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hm13 : m = 13
    · subst hm13
      norm_num
    · have hm14 : 14 ≤ m := by omega
      have hprev := ih hm14
      have hstep : 4 * (m + 1) ^ 2 ≤ 2 * (4 * m ^ 2) := by nlinarith
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega

theorem OMA.solution : OMA.R_mo_241732_R1_H1_R1.H1 := by
  intro B hB
  have hpow : 2 ^ 14 ≤ B ^ 14 := Nat.pow_le_pow_left hB 14
  have hL : 14 ≤ Nat.log 2 (B ^ 14) := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  set L := Nat.log 2 (B ^ 14)
  have h2L : 2 ^ L ≤ B ^ 14 := Nat.pow_log_le_self 2 (by positivity)
  have h4L : 4 * L ^ 2 < 2 ^ L := four_sq_lt_two_pow L hL
  have hpos : 0 < 4 * L ^ 2 := by positivity
  refine ⟨hL, (Nat.le_div_iff_mul_le hpos).mpr ?_⟩
  omega
