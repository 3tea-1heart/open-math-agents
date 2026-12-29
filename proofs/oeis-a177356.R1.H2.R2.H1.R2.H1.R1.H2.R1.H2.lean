import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
Removing the units digit shifts every longer residue down by one
place. The units digit contributes once for each modulus in the sum.
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro b k D _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k),
      pow_succ' b (k+1), Nat.mod_mul]
    ring
