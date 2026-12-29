import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1.H1.lean
-- Source: https://en.wikipedia.org/wiki/Agoh-Giuga_conjecture
-- The same prime-factor obstruction applies for every positive n up to 600.
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n k _ hn _ _ _ _ _ _ _ _ _ _ _ ⟨p, hp, hlarge⟩ _
  have hle : p ≤ 600 := (Nat.le_of_mem_primeFactors hp).trans hn
  exact (by decide : ¬ 10 ^ 42 < (600 : ℕ)) (hlarge.trans_le hle)
