import OMAReductions.R_mo_130089_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_mo_130089_R2_H2_R1

open OMA.S_mo_130089

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ), Module.finrank ℚ K ≤ 2 → p.Prime → 2 ≤ r → ¬ ((p : ℤ) ∣ NumberField.discr K) →
      subringCount (NumberField.RingOfIntegers K) (p ^ r) ≤
        subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ), 2 < Module.finrank ℚ K → p.Prime → 2 ≤ r → ¬ ((p : ℤ) ∣ NumberField.discr K) →
      subringCount (NumberField.RingOfIntegers K) (p ^ r) ≤
        subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r)

theorem main : H1 → H2 → OMA.R_mo_130089_R2.H2 := by
  intro h1 h2 K _ _ p r
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K p r h
  · exact h2 K p r (Nat.lt_of_not_ge h)

end OMA.R_mo_130089_R2_H2_R1
