import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H1_R1

open scoped Classical
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open WeierstrassCurve NumberField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum in
open scoped WithZeroTopology in
open scoped WeierstrassCurve.Projective in
open Polynomial in
open scoped Topology in
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → Module.Finite ℤ E.Point

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → Module.Finite ℤ E.Point

theorem main : H1 → H2 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1.H1 := by
  intro h1 h2 K _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H1_R1
