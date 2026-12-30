import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1
import Mathlib
-- Step OeisA2326.conjecture2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction OeisA2326.conjecture2.R1.H2.R2.H1.R1
-- Credit: @yidakra
-- A kernel-checked computation over all p ≤ 300: p ^ 2 never divides 2 ^ (p / 2) - 1 for the primes in range.

namespace OMA.A2326a
lemma key : ∀ p : ℕ, p < 301 → p.Prime → ¬ p ^ 2 ∣ 2 ^ (p / 2) - 1 := by
  decide +kernel
end OMA.A2326a

open OMA.A2326a in
theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1.H1 := by
  intro p h1 h2 _ h3
  exact absurd h3 (key p (by omega) h2)
