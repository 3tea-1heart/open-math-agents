import OMAReductions.R_Erdos41_erdos_41_R3_H2_R1_H1_R1

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos41.erdos_41.R3.H2.R1.H1.R1.lean
-- Credit: @kumagi (H1_holds weighted addition table bound)

/-!
# Weighted Addition Table Packing Bound for Erdős Problem 41

We prove `OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1.H1`: for any finite `B_3`-set `S`
(`Erdos41.NtupleCondition (S : Set ℕ) 3`), bin width `H > 0`, and positive index pairs `P`,
the weighted triple sum `∑ u ∈ P, w u.1 * w u.2 * w (u.1 + u.2)` is at most `6 * H`,
by applying the injection proved in `OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1.H1_holds`.
-/

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1.H1_holds
