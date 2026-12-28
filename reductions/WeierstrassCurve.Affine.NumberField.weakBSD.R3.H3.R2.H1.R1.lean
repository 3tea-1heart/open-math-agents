import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H1_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasMeromorphicContinuation E L →
    ∀ k : ℕ, (k : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      p ^ k ≤ Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) *
        Nat.card {x : E.tateShafarevich // p • x = 0}

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    ∀ k : ℕ, (k : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      p ^ k ≤ Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) *
        Nat.card {x : E.tateShafarevich // p • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2.H1 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H1_R1
