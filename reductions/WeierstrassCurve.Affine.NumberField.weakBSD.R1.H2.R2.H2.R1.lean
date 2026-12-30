import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1
