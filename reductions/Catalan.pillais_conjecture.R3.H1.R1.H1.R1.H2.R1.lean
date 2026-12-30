import OMAReductions.R_Catalan_pillais_conjecture_R3_H1_R1_H1_R1

/-!
Refine H2 at d = 600.
-/

namespace OMA.R_Catalan_pillais_conjecture_R3_H1_R1_H1_R1_H2_R1

open UniqueFactorizationMonoid Finset

def H1 : Prop :=
  ∀ d C : ℕ, 300 < d → d ≤ 600 → 0 < d →
    {u : ℕ | 0 < u ∧ u.Coprime d ∧
      ∃ x : ℕ, 0 < x ∧ u * (u + d) ∣ x ^ 7 ∧
        x ^ 90 ≤ C * (u + d) ^ 89}.Finite

def H2 : Prop :=
  ∀ d C : ℕ, 600 < d → 0 < d →
    {u : ℕ | 0 < u ∧ u.Coprime d ∧
      ∃ x : ℕ, 0 < x ∧ u * (u + d) ∣ x ^ 7 ∧
        x ^ 90 ≤ C * (u + d) ^ 89}.Finite

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 d C hlo
  by_cases h : d ≤ 600
  · exact h1 d C hlo h
  · exact h2 d C (Nat.lt_of_not_ge h)

end OMA.R_Catalan_pillais_conjecture_R3_H1_R1_H1_R1_H2_R1
