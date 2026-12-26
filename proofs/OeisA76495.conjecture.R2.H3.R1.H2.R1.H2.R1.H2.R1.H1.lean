import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window: m.primeFactors.card <= m + 1 <= 301 < 994, against the stated lower bound on m.primeFactors.card.

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m k h0
  intros
  exfalso
  have hsub : m.primeFactors ⊆ Finset.range (m + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hb : (301 : ℕ) < 994 := by norm_num
  omega
