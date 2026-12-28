import FormalConjectures.ErdosProblems.«282»

-- Reduction Erdos282.erdos_282.R3 of Erdős Problem 282
-- Credit: @adavidzh

namespace OMA.R_Erdos282_erdos_282_R3
open Erdos282
open Filter Real

/-- First half. -/
def H1 : Prop :=
  ∀ {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den), Nonempty (ℚ) → greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

/-- Second half. -/
def H2 : Prop :=
  ∀ {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den), ¬ Nonempty (ℚ) → greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

theorem main : H1 → H2 →
    type_of% @Erdos282.erdos_282 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x hx hx_den
  by_cases hc : Nonempty (ℚ)
  · exact @h1 x hx hx_den hc
  · exact @h2 x hx hx_den hc

end OMA.R_Erdos282_erdos_282_R3
