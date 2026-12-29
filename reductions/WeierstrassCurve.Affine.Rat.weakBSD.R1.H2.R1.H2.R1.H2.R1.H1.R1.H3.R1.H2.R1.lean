import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 in

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ D : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤
        D * 2 ^ ((a - Module.finrank ℤ E.Point) * n)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 in

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ D : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤
        D * 2 ^ ((a - Module.finrank ℤ E.Point) * n)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 in

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 E _ L a
  by_cases h : 0 < E.Δ
  · exact h1 E L a h
  · exact h2 E L a (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
