import FormalConjectures.Wikipedia.WieferichPrime

-- Reduction WieferichPrime.infinite_isWieferichPrimeBase.R3 of Wieferich primes — infinite isWieferichPrimeBase
-- Credit: @adavidzh

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3
open WieferichPrime

/-- Even residues. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

theorem main : H1 → H2 →
    type_of% @WieferichPrime.infinite_isWieferichPrimeBase := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3
