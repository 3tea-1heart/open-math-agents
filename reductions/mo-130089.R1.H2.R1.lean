import OMAReductions.R_mo_130089_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_mo_130089_R1_H2_R1

open OMA.S_mo_130089

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ), Module.finrank ℚ K ≤ 2 → p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
    {S : Subring (NumberField.RingOfIntegers K) | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : NumberField.RingOfIntegers K, p ^ 2 • x ∈ S) ∨
        ∃ g h : NumberField.RingOfIntegers K, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard ≤
    {S : Subring (Fin (Module.finrank ℚ K) → ℤ) | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : Fin (Module.finrank ℚ K) → ℤ, p ^ 2 • x ∈ S) ∨
        ∃ g h : Fin (Module.finrank ℚ K) → ℤ, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ), 2 < Module.finrank ℚ K → p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
    {S : Subring (NumberField.RingOfIntegers K) | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : NumberField.RingOfIntegers K, p ^ 2 • x ∈ S) ∨
        ∃ g h : NumberField.RingOfIntegers K, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard ≤
    {S : Subring (Fin (Module.finrank ℚ K) → ℤ) | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : Fin (Module.finrank ℚ K) → ℤ, p ^ 2 • x ∈ S) ∨
        ∃ g h : Fin (Module.finrank ℚ K) → ℤ, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard

theorem main : H1 → H2 → OMA.R_mo_130089_R1.H2 := by
  intro h1 h2 K _ _ p r
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K p r h
  · exact h2 K p r (Nat.lt_of_not_ge h)

end OMA.R_mo_130089_R1_H2_R1
