import FormalConjectures.ErdosProblems.«554»

-- Reduction Erdos554.erdos_554.R4 of Erdős Problem 554 — erdos 554
-- Credit: @adavidzh

namespace OMA.R_Erdos554_erdos_554_R4
open Erdos554
open Filter SimpleGraph
open scoped Topology

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), n % 2 = 0 → Tendsto (fun k : ℕ ↦ (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) /
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), n % 2 ≠ 0 → Tendsto (fun k : ℕ ↦ (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) /
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 →
    type_of% @Erdos554.erdos_554 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n hn
  by_cases hc : n % 2 = 0
  · exact @h1 n hn hc
  · exact @h2 n hn hc

end OMA.R_Erdos554_erdos_554_R4
