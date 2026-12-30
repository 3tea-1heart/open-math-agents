import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3

/-!
Split H4 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H4_R1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (q : ℕ) [Fact q.Prime], 0 < E.Δ → ∃ (i : ℤ_[q] →+ Affine.Point (E⁄ℚ_[q])) (m : ℕ), 0 < m ∧
      ∀ Q, ∃ y, i y = m • Q

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (q : ℕ) [Fact q.Prime], E.Δ ≤ 0 → ∃ (i : ℤ_[q] →+ Affine.Point (E⁄ℚ_[q])) (m : ℕ), 0 < m ∧
      ∀ Q, ∃ y, i y = m • Q

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3.H4 := by
  intro h1 h2 E _ q _
  by_cases h : 0 < E.Δ
  · exact h1 E q h
  · exact h2 E q (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H4_R1
