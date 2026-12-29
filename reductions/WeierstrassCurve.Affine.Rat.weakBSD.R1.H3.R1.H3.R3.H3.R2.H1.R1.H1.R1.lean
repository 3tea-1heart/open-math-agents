import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1_H1_R1

open Filter UpperHalfPlane ModularForm
open scoped Topology
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} ∧
    ∃ b : ℕ, ∀ x : E.Point, (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} ∧
    ∃ b : ℕ, ∀ x : E.Point, (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1_H1_R1
