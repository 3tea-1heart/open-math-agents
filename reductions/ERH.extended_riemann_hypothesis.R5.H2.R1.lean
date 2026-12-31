import OMAReductions.R_ERH_extended_riemann_hypothesis_R5

/-!
Split H2 at Module.finrank ℚ L = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1

open NumberField

def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], Module.finrank ℚ L ≤ 2 → (∃ Z_L : ℂ → ℂ, ERH.IsDedekindZeta L Z_L) ∧ ERH.ExtendedRiemannHypothesis L

def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ L → (∃ Z_L : ℂ → ℂ, ERH.IsDedekindZeta L Z_L) ∧ ERH.ExtendedRiemannHypothesis L

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R5.H2 := by
  intro h1 h2 L _ _ _
  by_cases h : Module.finrank ℚ L ≤ 2
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1
