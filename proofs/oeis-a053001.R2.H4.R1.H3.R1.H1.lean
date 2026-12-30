import OMAReductions.R_oeis_a053001_R2_H4_R1_H3_R1

-- Step oeis-a053001.R2.H4.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a053001.R2.H4.R1.H3.R1
-- Credit: @yidakra
-- H1 := ∀ z : ℝ, z ≤ 0 → 687 ≤ z →     (-(1/12:ℝ) ≤ (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d)*Real.log z) ∧     (1249/1250 ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d*(Real.log z-Real.log d))

theorem OMA.solution : OMA.R_oeis_a053001_R2_H4_R1_H3_R1.H1 := by
  intro z h1 h2
  exfalso
  linarith
