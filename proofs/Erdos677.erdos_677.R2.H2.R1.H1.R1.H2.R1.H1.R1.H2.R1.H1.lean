import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156099
-- Bracket each left side by consecutive values of the right side.
-- The slope estimates the fifth root of 2/3. Only the checked inequalities matter.

private def window (x : ℕ) : ℕ :=
  (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5)

private def cut (x : ℕ) : ℕ :=
  (x + 3) * 9221079 / 10000000 - 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bounds : ∀ i : Fin 300,
    let m := i.val + 301
    3 * window (cut m) < 2 * window m ∧ 2 * window m < 3 * window (cut m + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m n h₁ h₂ _ _
  change 2 * window m ≠ 3 * window n
  have mono : Monotone (fun k => 3 * window k) := by
    intro x y h
    dsimp only [window]
    gcongr
  have h := bounds ⟨m - 301, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 301 ≤ m)] at h
  rcases Nat.lt_or_ge (cut m) n with hn | hn
  · exact ne_of_lt (h.2.trans_le (mono (Nat.succ_le_of_lt hn)))
  · exact ne_of_gt ((mono hn).trans_lt h.1)
