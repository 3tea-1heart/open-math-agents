import OMAReductions.R_arxiv_2312_01319_R1

/-!
Split H2 by (0 : ℝ) ∈ A vs (0 : ℝ) ∉ A.
-/

namespace OMA.R_arxiv_2312_01319_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Set ℝ), (0 : ℝ) ∈ A → A.Infinite → Bornology.IsBounded A →
    (¬ ∃ (L : ℝ) (x : ℕ → ℝ),
      (∀ n, x n ∈ A) ∧ (∀ n, x n ≠ L) ∧
      Filter.Tendsto x Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => |x (n + 1) - x n| / |x n - L|) Filter.atTop (nhds 0)) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E

def H2 : Prop :=
  ∀ (A : Set ℝ), (0 : ℝ) ∉ A → A.Infinite → Bornology.IsBounded A →
    (¬ ∃ (L : ℝ) (x : ℕ → ℝ),
      (∀ n, x n ∈ A) ∧ (∀ n, x n ≠ L) ∧
      Filter.Tendsto x Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => |x (n + 1) - x n| / |x n - L|) Filter.atTop (nhds 0)) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E

theorem main : H1 → H2 → OMA.R_arxiv_2312_01319_R1.H2 := by
  intro h1 h2 A
  by_cases h : (0 : ℝ) ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_arxiv_2312_01319_R1_H2_R1
