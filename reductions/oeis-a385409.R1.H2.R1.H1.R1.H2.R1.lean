import OMAReductions.R_oeis_a385409_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a385409_R1_H2_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a385409

def H1 : Prop :=
  ∀ k i : ℕ, 300 < k → k ≤ 600 → 0 < k → i ∈ Icc 1 (k^2) → 102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    ∃ t ∈ Icc 1 (k^2), solCount t < solCount i ∧ solCount i ≤ solCount t + 2

def H2 : Prop :=
  ∀ k i : ℕ, 600 < k → 0 < k → i ∈ Icc 1 (k^2) → 102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    ∃ t ∈ Icc 1 (k^2), solCount t < solCount i ∧ solCount i ≤ solCount t + 2

theorem main : H1 → H2 → OMA.R_oeis_a385409_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k i hlo
  by_cases h : k ≤ 600
  · exact h1 k i hlo h
  · exact h2 k i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a385409_R1_H2_R1_H1_R1_H2_R1
