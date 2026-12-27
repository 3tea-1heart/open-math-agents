import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1

/-!
Split H1 at ρ.re = 0.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H1_R1

open scoped Chebyshev

def H1 : Prop :=
  ∀ ρ : ℂ, ρ.re ≤ 0 → riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
    ρ.im ≤ 3 * 10 ^ 12 → ρ.re = 1 / 2

def H2 : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
    ρ.im ≤ 3 * 10 ^ 12 → ρ.re = 1 / 2

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1.H1 := by
  intro h1 h2 ρ
  rcases le_or_gt ρ.re 0 with hle | hgt
  · exact h1 ρ hle
  · exact h2 ρ hgt

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H1_R1
