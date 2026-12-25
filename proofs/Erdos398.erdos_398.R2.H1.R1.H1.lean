import OMAReductions.R_Erdos398_erdos_398_R2_H1_R1

-- Step Erdos398.erdos_398.R2.H1.R1.H1: hypothesis H1 of reduction Erdos398.erdos_398.R2.H1.R1
-- Credit: @SultanovIlnur
-- The only Wilson prime in (8, 308] is 13 (p^2 divides (p - 1)! + 1 only for p = 5, 13, 563).
-- Other p: not prime, or p^2 does not divide (p - 1)! + 1 (kernel computation). For p = 13 the
-- quotient (12! + 1) / 169 = 2834329 lies strictly between 1683^2 and 1684^2.

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos398_erdos_398_R2_H1_R1.H1 := by
  intro p h1 h2 h3 h4 k hk
  interval_cases p
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · have hq : ((13 - 1).factorial + 1) / 13 ^ 2 = 2834329 := by norm_num [Nat.factorial]
    rw [hq] at hk
    rcases Nat.lt_or_ge k 1684 with h | h
    · have h' : k ^ 2 ≤ 1683 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [← hk] at h'
      norm_num at h'
    · have h' : 1684 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left h 2
      rw [← hk] at h'
      norm_num at h'
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · exact absurd h4 (by decide +kernel)
  · norm_num at h3
