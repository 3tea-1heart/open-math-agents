import FormalConjectures.Wikipedia.WilsonPrime

/-!
# Wilson-Quotient Divisibility Reduction for Infinitely Many Wilson Primes (`R2`)

Reduces `WilsonPrime.infinitely_many_wilson_primes` to:
- `H1`: Wilson's theorem plus Wilson-quotient divisibility (`p ∣ ((p - 1)! + 1) / p`) implies
  `IsWilsonPrime p`,
- `H2`: unbounded existence of primes `p` dividing their Wilson quotient `((p - 1)! + 1) / p`.
-/

open WilsonPrime

namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3

/-- Wilson-quotient divisibility implies `IsWilsonPrime p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ ((p - 1).factorial + 1) / p → IsWilsonPrime p

/-- Arbitrarily large primes divide their Wilson quotient `((p - 1)! + 1) / p`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ p ∣ ((p - 1).factorial + 1) / p

theorem main : H1 → H2 → type_of% @WilsonPrime.infinitely_many_wilson_primes := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp, hdvd⟩ := h2 N
  exact ⟨p, h1 p hp hdvd, hpN⟩

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3
