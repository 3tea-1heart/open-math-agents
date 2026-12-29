import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

-- Reduction WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R3 of Wilf's Conjecture
-- Credit: @adavidzh

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R3
open WilfNumericalSemigroupConjecture
open AddSubmonoid
open scoped Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S), Nonempty (AddSubmonoid ℕ) → conductor S ≤ embeddingDim S * sporadicCount S

/-- Second half. -/
def H2 : Prop :=
  ∀ {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S), ¬ Nonempty (AddSubmonoid ℕ) → conductor S ≤ embeddingDim S * sporadicCount S

theorem main : H1 → H2 →
    type_of% @WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S hS
  by_cases hc : Nonempty (AddSubmonoid ℕ)
  · exact @h1 S hS hc
  · exact @h2 S hS hc

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R3
