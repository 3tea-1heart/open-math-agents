import OMAReductions.R_oeis_a362373_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Each value is bounded by the sum of all indices up to and including its own. -/

open OMA.S_oeis_a362373 Finset

private theorem triangular_bound {f : ℕ → ℕ} (hf : IsA362373 f) (n : ℕ) :
    f n ≤ ∑ i ∈ range (n + 1), i := by
  induction n with
  | zero => simp [hf.1]
  | succ n ih =>
    obtain ⟨repeat_case, new_case⟩ := hf.2 (n + 1) (by omega)
    by_cases h : ∃ j, j < n + 1 ∧ f j = n + 1
    · rw [repeat_case h]
      exact sum_le_sum_of_subset
        ((filter_subset _ _).trans (range_mono (by omega)))
    · rw [new_case h, Nat.add_sub_cancel, sum_range_succ]
      split <;> omega

theorem OMA.solution : OMA.R_oeis_a362373_R1_H2_R1.H2 := by
  intro f h hf
  have hzero := triangular_bound hf 0
  simp at hzero
  omega
