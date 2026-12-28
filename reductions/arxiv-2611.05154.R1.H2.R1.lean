import OMAReductions.R_arxiv_2611_05154_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2611_05154_R1_H2_R1

open OMA.S_arxiv_2611_05154
open MeasureTheory
open scoped ENNReal NNReal FourierTransform

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (α p : ℝ), 2 ≤ n → 1 < p → p < 2 → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    1 - (n : ℝ) + (n : ℝ) / p < α →
      ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
        (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
            ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (α p : ℝ), 2 ≤ n → 1 < p → p < 2 → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    1 - (n : ℝ) + (n : ℝ) / p < α →
      ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
        (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
            ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

theorem main : H1 → H2 → OMA.R_arxiv_2611_05154_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2611_05154_R1_H2_R1
