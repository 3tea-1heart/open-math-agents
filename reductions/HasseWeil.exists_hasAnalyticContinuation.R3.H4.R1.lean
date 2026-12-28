import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R3

/-!
Split H4 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1

open scoped Topology
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open Classical in
open Classical in
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum NumberField UniformSpace

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 2 → 2 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K → 2 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3.H4 := by
  intro h1 h2 K _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1
