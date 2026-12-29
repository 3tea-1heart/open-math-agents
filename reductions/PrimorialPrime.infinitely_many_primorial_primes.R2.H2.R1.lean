import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R2

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.R2.H2.R1 of step PrimorialPrime.infinitely_many_primorial_primes.R2.H2
-- Credit: @adavidzh

open PrimorialPrime

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R2_H2_R1


/-- First half. -/
def H1 : Prop :=
  { q : ℕ | (IsKummerPrimorialPrime q) ∧ q % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { q : ℕ | (IsKummerPrimorialPrime q) ∧ q % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R2.H2 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R2_H2_R1

