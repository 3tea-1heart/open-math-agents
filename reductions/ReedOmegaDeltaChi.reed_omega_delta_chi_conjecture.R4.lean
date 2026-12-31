import FormalConjectures.Paper.ReedOmegaDeltaChi

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R4 of Reed's omega, delta, and chi conjecture — reed omega delta chi conjecture
-- Credit: @adavidzh

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R4
open ReedOmegaDeltaChi
open scoped Finset

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), Nonempty V → let χ := G.chromaticNumber
    let ω := G.ecliqueNum
    let Δ := G.emaxDegree
    2 * χ ≤ ω + Δ + 2

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), ¬ Nonempty V → let χ := G.chromaticNumber
    let ω := G.ecliqueNum
    let Δ := G.emaxDegree
    2 * χ ≤ ω + Δ + 2

theorem main : H1 → H2 →
    type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V G
  by_cases hc : Nonempty V
  · exact @h1 V G hc
  · exact @h2 V G hc

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R4
