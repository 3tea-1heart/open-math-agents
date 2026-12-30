import OMAReductions.R_wpc_generalized_ramanujan_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wpc_generalized_ramanujan_R1_H1_R1

open NumberField IsDedekindDomain MeasureTheory OMA.S_wpc_generalized_ramanujan
open scoped Topology
open NumberField IsDedekindDomain OMA.S_wpc_generalized_ramanujan
open Polynomial OMA.S_wpc_generalized_ramanujan

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Module.finrank ℚ K ≤ 2 → 2 ≤ n →
  ∀ (ω : (Adeles K)ˣ → ℂ) (v : HeightOneSpectrum (𝓞 K)),
    IsTemperedAt (n := n) (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω →
    ∀ φ : GLA K n → ℂ, IsUnitaryCuspForm φ ω →
      ∀ c : ℕ → ℂ, IsSphericalHeckeEigenformAt φ v c →
        ∀ z : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c z = 0 → ‖z‖ ≤ 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 < Module.finrank ℚ K → 2 ≤ n →
  ∀ (ω : (Adeles K)ˣ → ℂ) (v : HeightOneSpectrum (𝓞 K)),
    IsTemperedAt (n := n) (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω →
    ∀ φ : GLA K n → ℂ, IsUnitaryCuspForm φ ω →
      ∀ c : ℕ → ℂ, IsSphericalHeckeEigenformAt φ v c →
        ∀ z : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c z = 0 → ‖z‖ ≤ 1

theorem main : H1 → H2 → OMA.R_wpc_generalized_ramanujan_R1.H1 := by
  intro h1 h2 K _ _ n
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K n h
  · exact h2 K n (Nat.lt_of_not_ge h)

end OMA.R_wpc_generalized_ramanujan_R1_H1_R1
