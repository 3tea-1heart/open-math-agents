import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib
-- Step oeis-a064807.R1.H3.R1.H2.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064807.R1.H3.R1.H2.R1.H4.R1.H2.R1
-- Credit: @yidakra
-- No n ≤ 600 has six distinct prime factors (kernel computation), so 6 ≤ n.primeFactors.card is impossible.
lemma OMA.key : ∀ n : ℕ, n < 601 → n.primeFactors.card < 6 := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n k _ h1 _ _ _ _ _ _ h2
  have h3 := OMA.key n (by omega)
  exact absurd h2 (by omega)
