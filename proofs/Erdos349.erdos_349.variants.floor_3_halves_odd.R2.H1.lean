import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R2

-- Step Erdos349.erdos_349.variants.floor_3_halves_odd.R2.H1: hypothesis H1 of reduction Erdos349.erdos_349.variants.floor_3_halves_odd.R2
-- Credit: @chenyangsu

open Finset in
theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R2.H1 := by
  intro x N
  simp only [card_filter, ← sum_add_distrib]
  beta_reduce
  obtain - | m := N
  · simp
  rw [sum_range_succ', sum_range_succ]
  refine add_le_add (le_add_right (sum_le_sum fun n _ => ?_)) (by split <;> omega)
  rw [pow_succ, ← mul_assoc]
  generalize x * (3 / 2 : ℝ) ^ n = y
  split_ifs <;> try omega
  obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp ‹_›
  have a := Int.floor_le y
  have b := Int.lt_floor_add_one y
  have c := Int.lt_floor_add_one (y * (3 / 2))
  push_cast [Int.fract, hk] at *
  have f : 3 * k - 1 < ⌊y * (3 / 2)⌋ ∧ ⌊y * (3 / 2)⌋ < 3 * k + 1 := by
    rify; constructor <;> linarith
  push_cast [show ⌊y * (3 / 2)⌋ = 3 * k by omega] at *
  refine (‹¬(_ ∧ _)› ⟨?_, ?_⟩).elim <;> linarith
