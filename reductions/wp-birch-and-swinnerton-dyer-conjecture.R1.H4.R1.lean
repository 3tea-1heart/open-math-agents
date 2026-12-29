import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1

/-!
Split H4 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H4_R1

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
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point →
    ∀ (b : Module.Basis (Fin (Module.finrank ℤ E.Point)) ℤ
        (E.Point ⧸ Submodule.torsion ℤ E.Point))
      (P : Fin (Module.finrank ℤ E.Point) → E.Point),
      (∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) →
      meromorphicTrailingCoeffAt L 1 =
        ((OMA.S_wp_birch_and_swinnerton_dyer_conjecture.period E *
          OMA.S_wp_birch_and_swinnerton_dyer_conjecture.regulator P *
          Nat.card (OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha E) *
          OMA.S_wp_birch_and_swinnerton_dyer_conjecture.tamagawaProduct E.toProjective /
          (Real.sqrt |(NumberField.discr K : ℝ)| *
            (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), 2 < Module.finrank ℚ K → Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point →
    ∀ (b : Module.Basis (Fin (Module.finrank ℤ E.Point)) ℤ
        (E.Point ⧸ Submodule.torsion ℤ E.Point))
      (P : Fin (Module.finrank ℤ E.Point) → E.Point),
      (∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) →
      meromorphicTrailingCoeffAt L 1 =
        ((OMA.S_wp_birch_and_swinnerton_dyer_conjecture.period E *
          OMA.S_wp_birch_and_swinnerton_dyer_conjecture.regulator P *
          Nat.card (OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha E) *
          OMA.S_wp_birch_and_swinnerton_dyer_conjecture.tamagawaProduct E.toProjective /
          (Real.sqrt |(NumberField.discr K : ℝ)| *
            (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)

theorem main : H1 → H2 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1.H4 := by
  intro h1 h2 K _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H4_R1
