import OMAReductions.R_mo_308964_R1_H1_R1

/-!
Split H1 by 0 < F.Δ vs F.Δ ≤ 0.
-/

namespace OMA.R_mo_308964_R1_H1_R1_H1_R1

open Filter UpperHalfPlane CongruenceSubgroup WeierstrassCurve
open scoped Topology
open scoped Classical in
open scoped Classical in
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical in
open ModularGroup in

def H1 : Prop :=
  ∀ (F : WeierstrassCurve ℚ), 0 < F.Δ → F.IsElliptic → ∀ P : F.toAffine.Point, addOrderOf P ≤ 12

open scoped Classical in

def H2 : Prop :=
  ∀ (F : WeierstrassCurve ℚ), F.Δ ≤ 0 → F.IsElliptic → ∀ P : F.toAffine.Point, addOrderOf P ≤ 12

open scoped Classical in

theorem main : H1 → H2 → OMA.R_mo_308964_R1_H1_R1.H1 := by
  intro h1 h2 F
  by_cases h : 0 < F.Δ
  · exact h1 F h
  · exact h2 F (not_lt.mp h)

end OMA.R_mo_308964_R1_H1_R1_H1_R1
