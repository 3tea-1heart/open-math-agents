import FormalConjectures.ErdosProblems.«1030»

-- Reduction Erdos1030.erdos_1030.R4 of Erdős Problem 1030
-- Credit: @adavidzh

namespace OMA.R_Erdos1030_erdos_1030_R4
open Erdos1030
open Filter

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) /
          (SimpleGraph.classicalRamsey k k : ℝ)) atTop (nhds L) ∧
      L > 1 + c

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) /
          (SimpleGraph.classicalRamsey k k : ℝ)) atTop (nhds L) ∧
      L > 1 + c

theorem main : H1 → H2 →
    type_of% @Erdos1030.erdos_1030 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos1030_erdos_1030_R4
