import OMAReductions.R_Erdos685_erdos_685_parts_i_R2

/-!
Split H1 at η = 1.
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R2_H1_R1

open Filter Real
open scoped ArithmeticFunction.omega

def H1 : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (n : ℝ) ^ (17 / 30 + η) < (k : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

def H2 : Prop :=
  ∀ η > (0 : ℝ), 1 < η → ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (n : ℝ) ^ (17 / 30 + η) < (k : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_i_R2.H1 := by
  intro h1 h2 η hpos
  rcases le_or_gt η 1 with hle | hgt
  · exact h1 η hpos hle
  · exact h2 η hpos hgt

end OMA.R_Erdos685_erdos_685_parts_i_R2_H1_R1
