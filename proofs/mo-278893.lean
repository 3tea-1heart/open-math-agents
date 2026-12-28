import OMAStatements.S_mo_278893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278893.main := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨⟨ε, hε, fun x y h => lt_of_le_of_lt (min_le_left _ _) h⟩,
      ⟨min ε 1, lt_min hε one_pos, fun x y h => ?_⟩⟩
    rcases le_total |x - y| 1 with hle | hle
    · rw [min_eq_left hle] at h; exact lt_of_lt_of_le h (min_le_left _ _)
    · rw [min_eq_right hle] at h; exact absurd h (not_lt.mpr (min_le_right _ _))
  · intro x y
    show |x / 2 - y / 2| = 1 / 2 * |x - y|
    rw [show x / 2 - y / 2 = (1/2) * (x - y) by ring, abs_mul]
    norm_num
  · rintro ⟨c, -, hc, h⟩
    have := h 2 0
    norm_num at this
    linarith
