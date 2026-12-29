import FormalConjectures.Wikipedia.Mersenne

-- Reduction Mersenne.infinitely_many_mersenne_primes.R2
-- Credit: @adavidzh

namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R2

open Mersenne

/-- Even-index branch. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | (mersenne p).Prime ∧ p % 2 = 0}

/-- Odd-index branch. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | (mersenne p).Prime ∧ p % 2 ≠ 0}

theorem main : H1 → H2 →
    type_of% @Mersenne.infinitely_many_mersenne_primes := by
  intro h1 h2
  exact h1.mono (by intro p hp; exact hp.1)

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R2
