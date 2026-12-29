import OMAStatements.S_arxiv_2011_13217

-- Reduction arxiv-2011.13217.R1 of Maker-Breaker Games on Random Hypergraphs
-- Credit: @adavidzh

namespace OMA.R_arxiv_2011_13217_R1
open OMA.S_arxiv_2011_13217
open Filter
open scoped Topology Classical

/-- Even residues. -/
def H1 : Prop :=
  ∀ (m b s : ℕ), m % 2 = 0 → 0 < m → m ≤ b → m + 2 ≤ s →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          ((∀ᶠ n : ℕ in atTop, p n ≤ (C - ε) / (n : ℝ) ^ (s - 1)) →
            Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 0)) ∧
          ((∀ᶠ n : ℕ in atTop, (C + ε) / (n : ℝ) ^ (s - 1) ≤ p n) →
            Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 1))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (m b s : ℕ), m % 2 ≠ 0 → 0 < m → m ≤ b → m + 2 ≤ s →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          ((∀ᶠ n : ℕ in atTop, p n ≤ (C - ε) / (n : ℝ) ^ (s - 1)) →
            Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 0)) ∧
          ((∀ᶠ n : ℕ in atTop, (C + ε) / (n : ℝ) ^ (s - 1) ≤ p n) →
            Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2011_13217.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m b s
  by_cases hc : m % 2 = 0
  · exact @h1 m b s hc
  · exact @h2 m b s hc

end OMA.R_arxiv_2011_13217_R1
