import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos564.erdos_564.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @SultanovIlnur
-- The colouring f₂ x y need not be symmetric: colour (x, y) by whether x < y. Any two distinct
-- elements x < y of S give the ordered pair (x, y) of colour 1 and the pair (y, x) of colour 0,
-- so no S with at least two elements is monochromatic (c₀ = 1, K₀ = 2).

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨1, 2, le_refl 1, ?_⟩
  intro t ht
  refine ⟨fun x y => if x < y then 1 else 0, ?_⟩
  intro S hS b
  have key : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      (if u < v then (1 : Fin 2) else 0) ≠ b := by
    intro x hx y hy h
    by_cases hb : b = 1
    · refine ⟨y, hy, x, hx, ne_of_gt h, ?_⟩
      rw [if_neg (not_lt.mpr h.le), hb]
      decide
    · refine ⟨x, hx, y, hy, ne_of_lt h, ?_⟩
      rw [if_pos h]
      exact fun h1 => hb h1.symm
  have h2 : 1 < S.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x hx y hy h
  · exact key y hy x hx h
