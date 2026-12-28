import OMAReductions.R_oeis_a118072_R1

/-!
Split H2 on 0 ∈ T.
-/

namespace OMA.R_oeis_a118072_R1_H2_R1

def H1 : Prop :=
  ∀ T : Set ℕ, 0 ∈ T → T.Infinite → (∀ p ∈ T, p.Prime ∧ (p + 2).Prime) →
    {p : ℕ | p ∈ T ∧ (2 * p + 1).Prime}.Infinite

def H2 : Prop :=
  ∀ T : Set ℕ, 0 ∉ T → T.Infinite → (∀ p ∈ T, p.Prime ∧ (p + 2).Prime) →
    {p : ℕ | p ∈ T ∧ (2 * p + 1).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a118072_R1.H2 := by
  intro h1 h2 T
  by_cases h : 0 ∈ T
  · exact h1 T h
  · exact h2 T h

end OMA.R_oeis_a118072_R1_H2_R1
