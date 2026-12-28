import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1_H2_R1

open NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Module.finrank ℚ K ≤ 2 → ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 31 / 32 → 0 < s.im → Z s ≠ 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], 2 < Module.finrank ℚ K → ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 31 / 32 → 0 < s.im → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H2_R1_H2_R1
