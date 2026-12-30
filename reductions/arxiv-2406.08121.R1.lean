import OMAStatements.S_arxiv_2406_08121

-- Reduction arxiv-2406.08121.R1 of arXiv:2406.08121
-- Credit: @adavidzh

open scoped BigOperators Topology
open Filter

namespace OMA.R_arxiv_2406_08121_R1

open OMA.S_arxiv_2406_08121

/-- Even-k branch. -/
def H1 : Prop :=
    ∀ Z : ℂ → ℂ, IsZeta Z → RH Z →
      ∀ (k : ℕ) (n : Fin k → ℕ), 0 < k → k % 2 = 0 → (∀ i, 0 < n i) →
        ∃ zeros : ℝ → Finset ℂ,
          (∀ T z, z ∈ zeros T ↔ Z z = 0 ∧ 0 < z.im ∧ z.im ≤ T) ∧
          Tendsto (fun T : ℝ => meanMoment Z n (zeros T) / predictedMoment n T)
            atTop (𝓝 1)

/-- Odd-k branch. -/
def H2 : Prop :=
    ∀ Z : ℂ → ℂ, IsZeta Z → RH Z →
      ∀ (k : ℕ) (n : Fin k → ℕ), 0 < k → k % 2 ≠ 0 → (∀ i, 0 < n i) →
        ∃ zeros : ℝ → Finset ℂ,
          (∀ T z, z ∈ zeros T ↔ Z z = 0 ∧ 0 < z.im ∧ z.im ≤ T) ∧
          Tendsto (fun T : ℝ => meanMoment Z n (zeros T) / predictedMoment n T)
            atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_08121.main := by
  intro h1 h2 Z hZ hRH k n hk hnpos
  by_cases hc : k % 2 = 0
  · exact h1 Z hZ hRH k n hk hc hnpos
  · exact h2 Z hZ hRH k n hk hc hnpos

end OMA.R_arxiv_2406_08121_R1
