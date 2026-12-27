import OMAReductions.R_mo_152929_R1

/-!
Split H2 by density 1 ≤ 1 vs 1 < density 1.
-/

namespace OMA.R_mo_152929_R1_H2_R1

open OMA.S_mo_152929 Filter

def H1 : Prop :=
  ∀ (density : ℝ → ℝ), density 1 ≤ 1 → (∀ κ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (proportion κ) atTop (nhds (density κ))) →
    0 < Filter.liminf (fun κ => ENNReal.ofReal (density κ / κ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))

def H2 : Prop :=
  ∀ (density : ℝ → ℝ), 1 < density 1 → (∀ κ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (proportion κ) atTop (nhds (density κ))) →
    0 < Filter.liminf (fun κ => ENNReal.ofReal (density κ / κ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))

theorem main : H1 → H2 → OMA.R_mo_152929_R1.H2 := by
  intro h1 h2 density
  by_cases h : density 1 ≤ 1
  · exact h1 density h
  · exact h2 density (lt_of_not_ge h)

end OMA.R_mo_152929_R1_H2_R1
