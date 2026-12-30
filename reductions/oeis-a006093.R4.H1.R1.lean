import OMAReductions.R_oeis_a006093_R4

/-!
Split H1 at d = 0.
-/

namespace OMA.R_oeis_a006093_R4_H1_R1

open OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ (d : ℤ), d ≤ 0 → ∀ (i j s t : ℕ), -1 ≤ d →
    0 < i → i ≤ j → 0 < s → s ≤ t →
    intervalSum d 1 i j = intervalSum d 1 s t →
    (i, j) = (s, t) ∨ (d = 1 ∧ ExceptionalIntervals (i, j) (s, t))

def H2 : Prop :=
  ∀ (d : ℤ), 0 < d → ∀ (i j s t : ℕ), -1 ≤ d →
    0 < i → i ≤ j → 0 < s → s ≤ t →
    intervalSum d 1 i j = intervalSum d 1 s t →
    (i, j) = (s, t) ∨ (d = 1 ∧ ExceptionalIntervals (i, j) (s, t))

theorem main : H1 → H2 → OMA.R_oeis_a006093_R4.H1 := by
  intro h1 h2 d
  rcases le_or_gt d 0 with hle | hgt
  · exact h1 d hle
  · exact h2 d hgt

end OMA.R_oeis_a006093_R4_H1_R1
