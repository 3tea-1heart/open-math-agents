import OMAReductions.R_arxiv_2601_10584_R1

/-!
Split H2 by ‖f 0‖ ≤ 1 vs 1 < ‖f 0‖.
-/

namespace OMA.R_arxiv_2601_10584_R1_H2_R1

open OMA.S_arxiv_2601_10584 (disk coefficient)

def H1 : Prop :=
  ∀ (f : ℂ → ℂ), ‖f 0‖ ≤ 1 → AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
    f 0 = 0 → deriv f 0 = 1 →
    ¬ ((∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) ∨
      (∀ z ∈ disk, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv f z / f z).re) ∨
      (∀ z ∈ disk, deriv f z ≠ 0 ∧ (0 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re) ∨
      (∀ z ∈ disk, (0 : ℝ) < (deriv f z).re)) →
    ∀ n : ℕ, 3 ≤ n →
      ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ < ((n : ℝ) - 1) ^ 2

def H2 : Prop :=
  ∀ (f : ℂ → ℂ), 1 < ‖f 0‖ → AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
    f 0 = 0 → deriv f 0 = 1 →
    ¬ ((∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) ∨
      (∀ z ∈ disk, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv f z / f z).re) ∨
      (∀ z ∈ disk, deriv f z ≠ 0 ∧ (0 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re) ∨
      (∀ z ∈ disk, (0 : ℝ) < (deriv f z).re)) →
    ∀ n : ℕ, 3 ≤ n →
      ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ < ((n : ℝ) - 1) ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2601_10584_R1.H2 := by
  intro h1 h2 f
  by_cases h : ‖f 0‖ ≤ 1
  · exact h1 f h
  · exact h2 f (lt_of_not_ge h)

end OMA.R_arxiv_2601_10584_R1_H2_R1
