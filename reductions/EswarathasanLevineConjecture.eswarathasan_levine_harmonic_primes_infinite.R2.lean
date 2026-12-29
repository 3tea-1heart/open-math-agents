import FormalConjectures.Wikipedia.EswarathasanLevineConjecture

-- Reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R2 of Eswarathasan–Levine conjectures on harmonic numerators — eswarathasan levine harmonic primes infinite
-- Credit: @adavidzh

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R2
open EswarathasanLevineConjecture

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsHarmonicPrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsHarmonicPrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R2
