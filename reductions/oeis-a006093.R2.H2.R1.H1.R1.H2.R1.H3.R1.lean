import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1

/-!
Split H3 at d = 0.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1_H3_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ (d : ℤ), d ≤ 0 → ∀ (m i j s t : ℕ), 2 ≤ d → 3 ≤ m → 0 < i → i ≤ j → j < s → j - i < t - s →
    intervalSum (d - 1) m s t < intervalSum (d - 1) m i j →
    intervalSum d m i j ≠ intervalSum d m s t

def H2 : Prop :=
  ∀ (d : ℤ), 0 < d → ∀ (m i j s t : ℕ), 2 ≤ d → 3 ≤ m → 0 < i → i ≤ j → j < s → j - i < t - s →
    intervalSum (d - 1) m s t < intervalSum (d - 1) m i j →
    intervalSum d m i j ≠ intervalSum d m s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 d
  rcases le_or_gt d 0 with hle | hgt
  · exact h1 d hle
  · exact h2 d hgt

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1_H3_R1
