import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1

/-!
Split H2 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H2_R1

open NumberField

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsGalois ℚ L], Module.finrank ℚ K ≤ 2 → ¬ Group.IsSolvable (L ≃ₐ[K] L) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsGalois ℚ L], 2 < Module.finrank ℚ K → ¬ Group.IsSolvable (L ≃ₐ[K] L) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1.H2 := by
  intro h1 h2 K L _ _ _ _ _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K L h
  · exact h2 K L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1_H2_R1
