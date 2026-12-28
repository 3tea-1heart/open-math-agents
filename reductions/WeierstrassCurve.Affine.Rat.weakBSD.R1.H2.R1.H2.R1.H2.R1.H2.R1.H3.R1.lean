import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H3 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open WeierstrassCurve

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C : ℕ, ∀ b : ℕ, ∃ n ≥ b,
      (2^n : ℕ)^a ≤ C *
        (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0})

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C : ℕ, ∀ b : ℕ, ∃ n ≥ b,
      (2^n : ℕ)^a ≤ C *
        (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 E _ L a
  by_cases h : 0 < E.Δ
  · exact h1 E L a h
  · exact h2 E L a (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
