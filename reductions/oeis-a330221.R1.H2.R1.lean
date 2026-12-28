import OMAReductions.R_oeis_a330221_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_oeis_a330221_R1_H2_R1

open scoped Matrix NumberField nonZeroDivisors
open Module
open OMA.S_oeis_a330221

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
    (∀ p : ℕ, p.Prime → 4 * (p : ℤ) ^ 2 < -NumberField.discr K →
      ¬ Splits (NumberField.discr K) p) →
      ∀ x : ClassGroup (𝓞 K), x ^ 2 = 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K → Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
    (∀ p : ℕ, p.Prime → 4 * (p : ℤ) ^ 2 < -NumberField.discr K →
      ¬ Splits (NumberField.discr K) p) →
      ∀ x : ClassGroup (𝓞 K), x ^ 2 = 1

theorem main : H1 → H2 → OMA.R_oeis_a330221_R1.H2 := by
  intro h1 h2 K _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a330221_R1_H2_R1
