import FormalConjectures.Wikipedia.PrimorialPrime

/-!
# Kummer-Subfamily Reduction for Infinitely Many Primorial Primes (`R2`)

Reduces `PrimorialPrime.infinitely_many_primorial_primes` to:
- `H1`: every Kummer primorial prime `p_n# - 1` is a primorial prime,
- `H2`: there are infinitely many Kummer primorial primes.
-/

open PrimorialPrime

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R2

/-- Every Kummer primorial prime is a primorial prime. -/
def H1 : Prop :=
  ∀ q : ℕ, IsKummerPrimorialPrime q → IsPrimorialPrime q

/-- There are infinitely many Kummer primorial primes. -/
def H2 : Prop :=
  {q : ℕ | IsKummerPrimorialPrime q}.Infinite

theorem main : H1 → H2 → type_of% @PrimorialPrime.infinitely_many_primorial_primes := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  exact h2.mono fun q hq => h1 q hq

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R2
