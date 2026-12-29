import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Split H3 at Module.finrank ℚ L = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

open Filter Set
open scoped Topology
open IntermediateField NumberField
open IntermediateField NumberField ErhNormalDescent

def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], Module.finrank ℚ L ≤ 2 → IsTotallyComplex L → (¬ IsCMField L) → (¬ IsAbelianGalois ℚ L) →
    ∀ W : ℂ → ℂ, ERH.IsDedekindZeta L W →
    ∀ s : ℂ, 1/2 < s.re → s.re ≤ 3/4 → 0 ≤ s.im → W s ≠ 0

def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ L → IsTotallyComplex L → (¬ IsCMField L) → (¬ IsAbelianGalois ℚ L) →
    ∀ W : ℂ → ℂ, ERH.IsDedekindZeta L W →
    ∀ s : ℂ, 1/2 < s.re → s.re ≤ 3/4 → 0 ≤ s.im → W s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 L _ _ _
  by_cases h : Module.finrank ℚ L ≤ 2
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
