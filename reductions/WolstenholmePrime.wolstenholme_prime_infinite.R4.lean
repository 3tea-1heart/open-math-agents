import FormalConjectures.Wikipedia.WolstenholmePrime

-- Reduction WolstenholmePrime.wolstenholme_prime_infinite.R4 of Wolstenholme Prime — wolstenholme prime infinite
-- Credit: @adavidzh

namespace OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R4
open WolstenholmePrime

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsWolstenholmePrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsWolstenholmePrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @WolstenholmePrime.wolstenholme_prime_infinite := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R4
