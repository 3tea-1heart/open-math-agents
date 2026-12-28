import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R2

/-!
Split H1 at Module.finrank ℚ L = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1

open NumberField

def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], Module.finrank ℚ L ≤ 2 → 2 < Module.finrank ℚ L →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ)) →
    (¬ ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta L Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → Z s ≠ 0

def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ L → 2 < Module.finrank ℚ L →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ)) →
    (¬ ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta L Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 L _ _ _
  by_cases h : Module.finrank ℚ L ≤ 2
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1
