import OMAStatements.S_mo_346745

-- Reduction mo-346745.R2 of Inverse Fourier transform of an $L^2$ function as limit on balls
-- Credit: @adavidzh

namespace OMA.R_mo_346745_R2

open Filter MeasureTheory
open scoped FourierTransform RealInnerProductSpace Topology
open OMA.S_mo_346745

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Space n))), n % 2 = 0 → ∀ᵐ y ∂volume, Tendsto (fun m => partialInverse f m y) atTop (𝓝 (f y))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Space n))), n % 2 ≠ 0 → ∀ᵐ y ∂volume, Tendsto (fun m => partialInverse f m y) atTop (𝓝 (f y))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_346745.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n f
  by_cases hc : n % 2 = 0
  · exact @h1 n f hc
  · exact @h2 n f hc

end OMA.R_mo_346745_R2
