import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1_H2_R1

open WeierstrassCurve ContinuousCohomology

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ n : ℕ, Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ∧
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} < 2 ^ n

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ n : ℕ, Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ∧
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} < 2 ^ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1_H2_R1
