import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open WeierstrassCurve

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ B : ℕ, ∀ n : ℕ, Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} ≤ B

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ B : ℕ, ∀ n : ℕ, Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} ≤ B

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ L a
  by_cases h : 0 < E.Δ
  · exact h1 E L a h
  · exact h2 E L a (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
