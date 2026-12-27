import OMAReductions.R_oeis_a001043_R1_H1_R1

/-!
Split H1 at q = 0.
-/

namespace OMA.R_oeis_a001043_R1_H1_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 0 < q → HasPrimeBlockExpansion 2 q

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 0 < q → HasPrimeBlockExpansion 2 q

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H1_R1.H1 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_oeis_a001043_R1_H1_R1_H1_R1
