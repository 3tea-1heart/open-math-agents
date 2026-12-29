import OMAReductions.R_oeis_a072868_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a072868.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a072868.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156154
open ArithmeticFunction

-- Eliminate s before computing. Only 150 odd inputs remain.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem oddCases : ∀ j : Fin 150,
    let k := 2 * j.val + 301
    sigma 1 (sigma 1 k - k) ≠ k := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k s lo hi _ odd _ hs
  rw [← hs]
  obtain ⟨t, ht⟩ := odd
  have h := oddCases ⟨t - 150, by omega⟩
  dsimp only at h
  rw [show 2 * (t - 150) + 301 = k by omega] at h
  exact h
