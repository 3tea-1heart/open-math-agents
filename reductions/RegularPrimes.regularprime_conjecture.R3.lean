import FormalConjectures.Wikipedia.RegularPrimes

/-!
# Kummer-Criterion Reduction for Infinitely Many Regular Primes (`RegularPrimes.regularprime_conjecture.R1`)

Separates the regular-prime infinitude conjecture into:
- `H1`: sufficiency direction of Kummer's criterion (a prime `p` not dividing the numerator of any
  even Bernoulli number `B_k` for `2 ≤ k ≤ p - 3` is regular),
- `H2`: infinitude of primes satisfying the Bernoulli-numerator non-divisibility condition.
-/

open RegularPrimes

namespace OMA.R_RegularPrimes_regularprime_conjecture_R3

/-- Sufficiency direction of Kummer's criterion for regular primes. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p),
    (∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) →
    @IsRegularPrime p ⟨hp⟩

/-- Infinitude of primes not dividing the numerator of any even Bernoulli number `B_k` (`2 ≤ k ≤ p - 3`). -/
def H2 : Prop :=
  Set.Infinite { p : ℕ | p.Prime ∧
    ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num }

theorem main : H1 → H2 → type_of% @RegularPrimes.regularprime_conjecture := by
  intro h1 h2
  dsimp only [H1, H2, RegularPrimeConjecture, regularPrimes] at h1 h2 ⊢
  exact h2.mono fun p hp => ⟨hp.1, h1 p hp.1 hp.2⟩

end OMA.R_RegularPrimes_regularprime_conjecture_R3
