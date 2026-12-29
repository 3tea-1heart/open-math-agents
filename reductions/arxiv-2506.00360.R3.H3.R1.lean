import OMAReductions.R_arxiv_2506_00360_R3
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_arxiv_2506_00360_R3_H3_R1

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → ¬ OMA.S_arxiv_2506_00360.Tiles (OMA.S_arxiv_2506_00360.transpositions n)
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → ¬ OMA.S_arxiv_2506_00360.Tiles (OMA.S_arxiv_2506_00360.transpositions n)
theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R3.H3 := by
  intro hA hB n
  intro h1
  by_cases h : n = 4
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_arxiv_2506_00360_R3_H3_R1
