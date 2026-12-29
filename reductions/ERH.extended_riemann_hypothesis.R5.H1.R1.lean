import OMAReductions.R_ERH_extended_riemann_hypothesis_R5

/-!
Split H1 by Module.finrank ℚ K₀ ≤ 2 vs 2 < Module.finrank ℚ K₀.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R5_H1_R1

open NumberField

def H1 : Prop :=
  ∀ (K₀ L : Type) [Field K₀] [NumberField K₀] [Field L] [NumberField L] [IsGalois ℚ L], Module.finrank ℚ K₀ ≤ 2 → Nonempty (K₀ →+* L) →
    ∀ (Z_K Z_L : ℂ → ℂ), ERH.IsDedekindZeta K₀ Z_K → ERH.IsDedekindZeta L Z_L →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z_K s = 0 → Z_L s = 0

def H2 : Prop :=
  ∀ (K₀ L : Type) [Field K₀] [NumberField K₀] [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ K₀ → Nonempty (K₀ →+* L) →
    ∀ (Z_K Z_L : ℂ → ℂ), ERH.IsDedekindZeta K₀ Z_K → ERH.IsDedekindZeta L Z_L →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z_K s = 0 → Z_L s = 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R5.H1 := by
  intro h1 h2 K₀ L _ _ _ _ _
  by_cases h : Module.finrank ℚ K₀ ≤ 2
  · exact h1 K₀ L h
  · exact h2 K₀ L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R5_H1_R1
