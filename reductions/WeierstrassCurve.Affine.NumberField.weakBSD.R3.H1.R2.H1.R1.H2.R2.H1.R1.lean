import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R2

/-!
Split H1 by 0 < A.Δ vs A.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R2_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MonoidWithZeroHom
open scoped WithZero Topology WithZeroTopology
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative Polynomial
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
open WeierstrassCurve WeierstrassCurve.VariableChange
open WeierstrassCurve Polynomial
open WeierstrassCurve IsLocalRing Polynomial
open WeierstrassCurve IsLocalRing Polynomial
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
open NumberField IsDedekindDomain.HeightOneSpectrum
open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
open scoped MatrixGroups ModularForm Topology

def H1 : Prop :=
  ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic], 0 < A.Δ → ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

def H2 : Prop :=
  ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic], A.Δ ≤ 0 → ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R2.H1 := by
  intro h1 h2 A _
  by_cases h : 0 < A.Δ
  · exact h1 A h
  · exact h2 A (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R2_H1_R1
