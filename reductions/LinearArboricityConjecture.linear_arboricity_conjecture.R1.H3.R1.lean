import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1
import Mathlib

-- Candidate reduction of LinearArboricityConjecture.linear_arboricity_conjecture.R1.H3
-- Written by Claude Opus 5.6, an AI model.
-- H1: maximum degree 8. Known: Enomoto and Peroche (1984).
-- H2: maximum degree at least 7, other than 8.
-- main is a case split on G.maxDegree = 8.

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H3_R1
open LinearArboricityConjecture

/-- Maximum degree 8. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 8 → linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Maximum degree at least 7 and not 8. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ G.maxDegree → G.maxDegree ≠ 8 → linearArboricity G ≤ (G.maxDegree + 2) / 2

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H3 := by
  intro eight rest V _ G _ lo
  by_cases h : G.maxDegree = 8
  · exact eight G h
  · exact rest G lo h

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H3_R1
