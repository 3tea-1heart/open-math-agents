import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R2

/-!
Split H1 at Module.finrank ℚ L = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1

open NumberField

def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (Z : ℂ → ℂ), Module.finrank ℚ L ≤ 2 → ERH.IsDedekindZeta L Z →
    ∀ s : ℂ, 3 / 4 < s.re → s.re ≤ 31 / 32 → 0 ≤ s.im → Z s ≠ 0

def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (Z : ℂ → ℂ), 2 < Module.finrank ℚ L → ERH.IsDedekindZeta L Z →
    ∀ s : ℂ, 3 / 4 < s.re → s.re ≤ 31 / 32 → 0 ≤ s.im → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 L _ _ _ Z
  by_cases h : Module.finrank ℚ L ≤ 2
  · exact h1 L Z h
  · exact h2 L Z (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
