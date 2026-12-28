import OMAReductions.R_mo_80550_R2_H2_R1_H3_R1

-- Credit: @ErwinTxp
-- Source: https://mathoverflow.net/questions/80550, prime-gap subproblem.
-- Each prime p covers [p,p+35]. Adjacent starts are at most 36 apart.

-- Every composite here has a prime divisor at most 73.
-- This compresses trial division into one gcd, as in my PR #388236.
private lemma checkPrime (p : ℕ) (hp : 73 < p) (hu : p ≤ 73^2)
    (h : Nat.gcd p (Nat.factorial 73) = 1) : p.Prime := by
  change p.Coprime (Nat.factorial 73) at h
  rw [Nat.coprime_factorial_iff (by omega : p ≠ 1)] at h
  by_contra hn
  exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hu))
    (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))

theorem OMA.solution : OMA.R_mo_80550_R2_H2_R1_H3_R1.H1 := by
  intro Y hlo hhi _
  rw [if_pos (show Y < 11000 by omega)]
  by_cases h0 : Y < 5035
  · exact ⟨4999, checkPrime 4999 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h1 : Y < 5059
  · exact ⟨5023, checkPrime 5023 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h2 : Y < 5095
  · exact ⟨5059, checkPrime 5059 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h3 : Y < 5123
  · exact ⟨5087, checkPrime 5087 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h4 : Y < 5155
  · exact ⟨5119, checkPrime 5119 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h5 : Y < 5189
  · exact ⟨5153, checkPrime 5153 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h6 : Y < 5225
  · exact ⟨5189, checkPrime 5189 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h7 : Y < 5245
  · exact ⟨5209, checkPrime 5209 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  by_cases h8 : Y < 5273
  · exact ⟨5237, checkPrime 5237 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
  exact ⟨5273, checkPrime 5273 (by decide) (by decide) (by decide +kernel), by omega, by omega⟩
