import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H2_R1

-- Credit: @Gallium71, @prathameshnium
-- Source: https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Petersson_conjecture

-- Step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H2.R1.H1: vacuous: two numeric hypotheses bound the same variable inconsistently.

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro _ _ a _ b
  exact absurd (b.trans a) (by decide)
