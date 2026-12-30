import FormalConjectures.Wikipedia.EllipticDivisibilitySequence

-- Reduction EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes.R2 of Prime values and primitive divisors in elliptic divisibility sequences — einsiedler everest ward finite primes
-- Credit: @adavidzh

namespace OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R2
open EllipticDivisibilitySequence

/-- First half. -/
def H1 : Prop :=
  ∀ (W : ℤ → ℤ), Function.Injective W → IsNonsingularEDS W →
      (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
      {n : ℕ | 1 ≤ n ∧ (W n).natAbs.Prime}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (W : ℤ → ℤ), ¬ Function.Injective W → IsNonsingularEDS W →
      (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
      {n : ℕ | 1 ≤ n ∧ (W n).natAbs.Prime}.Finite

theorem main : H1 → H2 →
    type_of% @EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro W
  by_cases hc : Function.Injective W
  · exact @h1 W hc
  · exact @h2 W hc

end OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R2
