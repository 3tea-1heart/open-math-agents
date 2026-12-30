import OMAReductions.R_oeis_a385409_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a385409_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a385409

def H1 : Prop :=
  ∀ k i t : ℕ, k ≤ 300 → 0 < k → i ∈ Icc 1 (k^2) → t ∈ Icc 1 (k^2) →
    102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    solCount i = solCount t + 2 →
    ∃ u ∈ Icc 1 (k^2), solCount u + 1 = solCount i

def H2 : Prop :=
  ∀ k i t : ℕ, 300 < k → 0 < k → i ∈ Icc 1 (k^2) → t ∈ Icc 1 (k^2) →
    102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    solCount i = solCount t + 2 →
    ∃ u ∈ Icc 1 (k^2), solCount u + 1 = solCount i

theorem main : H1 → H2 → OMA.R_oeis_a385409_R1_H2_R1.H2 := by
  intro h1 h2 k i t
  by_cases h : k ≤ 300
  · exact h1 k i t h
  · exact h2 k i t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a385409_R1_H2_R1_H2_R1
