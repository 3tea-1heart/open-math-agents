import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1_H2_R1

-- Step WieferichPrime.isWieferichPrime_iff.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction WieferichPrime.isWieferichPrime_iff.R1.H2.R1.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ p e : ℕ, 300 < p → p ≤ 600 → 2 ^ 64 ≤ p → p.Prime →     orderOf (2 : ZMod p) = 2 * e → 64 ≤ e → 2 * e ∣ p - 1 →     p ^ 2 ∣ 2 ^ e + 1 → False

theorem OMA.solution : OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p e _ h2 h3
  exfalso
  have h : (600:ℕ) < 2 ^ 64 := by norm_num
  omega

