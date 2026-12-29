import FormalConjectures.ErdosProblems.«1158»

-- Reduction Erdos1158.erdos_1158.R3 of Erdős Problem 1158
-- Credit: @adavidzh

namespace OMA.R_Erdos1158_erdos_1158_R3
open Erdos1158
open Filter Asymptotics

/-- Even residues. -/
def H1 : Prop :=
  ∀ (t r : ℕ), t % 2 = 0 → 2 ≤ t → 2 ≤ r →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
        (Hypergraph.partiteExtremalNumber n t r : ℝ)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (t r : ℕ), t % 2 ≠ 0 → 2 ≤ t → 2 ≤ r →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
        (Hypergraph.partiteExtremalNumber n t r : ℝ)

theorem main : H1 → H2 →
    type_of% @Erdos1158.erdos_1158 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t r
  by_cases hc : t % 2 = 0
  · exact @h1 t r hc
  · exact @h2 t r hc

end OMA.R_Erdos1158_erdos_1158_R3
