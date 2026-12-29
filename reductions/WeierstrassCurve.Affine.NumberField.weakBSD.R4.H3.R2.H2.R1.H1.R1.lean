import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1

/-!
Split H1 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1_H1_R1

open WeierstrassCurve
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ∃ (f : E.tateShafarevich →+ WeierstrassCurve.Affine.tateShafarevich (E⁄L)) (a : ℕ),
      0 < a ∧ ∀ x, f x = 0 → a • x = 0

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → ∃ (f : E.tateShafarevich →+ WeierstrassCurve.Affine.tateShafarevich (E⁄L)) (a : ℕ),
      0 < a ∧ ∀ x, f x = 0 → a • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1.H1 := by
  intro h1 h2 K L _ _ _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K L E h
  · exact h2 K L E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1_H1_R1
