import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Split H1 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

open Filter Set
open scoped Topology
open IntermediateField NumberField
open IntermediateField NumberField ErhNormalDescent

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (Z : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → ERH.IsDedekindZeta K Z →
    ∃ W Q : ℂ → ℂ, ERH.IsDedekindZeta L W ∧ DifferentiableOn ℂ Q ({(1:ℂ)} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1 < s.re → W s = Z s * Q s

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (Z : ℂ → ℂ), 2 < Module.finrank ℚ K → ERH.IsDedekindZeta K Z →
    ∃ W Q : ℂ → ℂ, ERH.IsDedekindZeta L W ∧ DifferentiableOn ℂ Q ({(1:ℂ)} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1 < s.re → W s = Z s * Q s

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 K L _ _ _ _ _ _ Z
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K L Z h
  · exact h2 K L Z (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
