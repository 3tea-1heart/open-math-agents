import OMAReductions.R_oeis_a069056_R3_H2_R1

/-!
Split H2 by 3 ∈ P vs 3 ∉ P.
-/

namespace OMA.R_oeis_a069056_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (P : Finset ℕ), 3 ∈ P → (∀ p ∈ P, p.Prime) → 2 ∈ P → 11 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ 3 - 1 → r ∈ P

def H2 : Prop :=
  ∀ (P : Finset ℕ), 3 ∉ P → (∀ p ∈ P, p.Prime) → 2 ∈ P → 11 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ 3 - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3_H2_R1.H2 := by
  intro h1 h2 P
  by_cases h : 3 ∈ P
  · exact h1 P h
  · exact h2 P (h)

end OMA.R_oeis_a069056_R3_H2_R1_H2_R1
