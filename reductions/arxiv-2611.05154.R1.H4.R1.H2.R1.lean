import OMAReductions.R_arxiv_2611_05154_R1_H4_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2611_05154_R1_H4_R1_H2_R1

open OMA.S_arxiv_2611_05154 OMA.R_arxiv_2611_05154_R1
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal FourierTransform

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (p : ℝ), 2 ≤ n → criticalExponent n < p →
    ∃ C : ℝ≥0, ∀ (f : SchwartzMap (Space n) ℂ) (j : Space n → ℕ) (t : Space n → ℝ),
      Measurable j → (range j).Finite → Measurable t → (range t).Finite →
      (∀ x, (1/2 : ℝ) ^ (j x + 1) < t x ∧ t x ≤ (1/2 : ℝ) ^ j x) →
      (∫⁻ x, (ENNReal.ofReal ‖sphericalMean (-((n : ℝ) - 1) / p) (t x) f x -
        sphericalMean (-((n : ℝ) - 1) / p) ((1/2 : ℝ) ^ j x) f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (p : ℝ), 2 ≤ n → criticalExponent n < p →
    ∃ C : ℝ≥0, ∀ (f : SchwartzMap (Space n) ℂ) (j : Space n → ℕ) (t : Space n → ℝ),
      Measurable j → (range j).Finite → Measurable t → (range t).Finite →
      (∀ x, (1/2 : ℝ) ^ (j x + 1) < t x ∧ t x ≤ (1/2 : ℝ) ^ j x) →
      (∫⁻ x, (ENNReal.ofReal ‖sphericalMean (-((n : ℝ) - 1) / p) (t x) f x -
        sphericalMean (-((n : ℝ) - 1) / p) ((1/2 : ℝ) ^ j x) f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

theorem main : H1 → H2 → OMA.R_arxiv_2611_05154_R1_H4_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2611_05154_R1_H4_R1_H2_R1
