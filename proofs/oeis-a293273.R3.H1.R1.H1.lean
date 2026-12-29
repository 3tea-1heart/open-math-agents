import OMAReductions.R_oeis_a293273_R3_H1_R1

-- Step oeis-a293273.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a293273.R3.H1.R1
-- Credit: @amp2600
-- H1 := ∀ f : ℕ → ℕ, f 0 = 0 →     (∀ i, f (i+1) = f i + (i+1) ∨ f (i+1) + (i+1) = f i) →     ∀ t : ℕ, f t + t*t ≤ 2*t * ((range t).filter (fun i => f i < f (i+1))).card

open Finset

-- Count rises in each prefix. Nonnegativity forces at least half the steps
-- in that prefix to be rises, which pays for the next jump in either case.
theorem OMA.solution : OMA.R_oeis_a293273_R3_H1_R1.H1 := by
  intro f hzero jump t
  induction t with
  | zero => simp [hzero]
  | succ t ih =>
    have half : t ≤ 2 * ((range t).filter (fun i => f i < f (i+1))).card := by
      by_cases ht : t = 0
      · simp [ht]
      · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ht)
        nlinarith only [ih, Nat.zero_le (f t)]
    rw [range_add_one, filter_insert]
    rcases jump t with up | down
    · have h : f t < f (t+1) := by omega
      rw [if_pos h, card_insert_of_notMem (by simp)]
      nlinarith only [ih, half, up]
    · have h : ¬ f t < f (t+1) := by omega
      rw [if_neg h]
      nlinarith only [ih, half, down]
