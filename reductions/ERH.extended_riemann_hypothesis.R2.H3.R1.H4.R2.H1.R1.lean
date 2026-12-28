import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R2

/-!
Split H1 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R2_H1_R1

open Complex Filter NumberField Set
open scoped Topology

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], Module.finrank ℚ K ≤ 2 → ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * Q s

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], 2 < Module.finrank ℚ K → ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * Q s

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R2.H1 := by
  intro h1 h2 K L _ _ _ _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K L h
  · exact h2 K L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R2_H1_R1
