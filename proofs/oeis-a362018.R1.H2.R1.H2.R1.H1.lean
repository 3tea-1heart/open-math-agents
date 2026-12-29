import OMAReductions.R_oeis_a362018_R1_H2_R1_H2_R1

-- Step oeis-a362018.R1.H2.R1.H2.R1.H1
-- Credit: @koganei

/-!
For each k from 4816 to 5815 a greedy scan, least significant digit first, matches the decimal digits of k^2 inside the decimal digits of 2^k. The kernel runs the scan for all 1000 values; OMA_sq_sound turns a successful scan into List.Sublist, so no such k is a term.
-/

open OMA.S_oeis_a362018

/-- `OMA_sq f a b` greedily checks, least significant digit first, that the decimal digits of `a`
form a subsequence of the decimal digits of `b` (with `f` steps of fuel). -/
def OMA_sq : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => decide (a = 0)
  | f + 1, a, b =>
    if a = 0 then true
    else if b = 0 then false
    else if a % 10 = b % 10 then OMA_sq f (a / 10) (b / 10) else OMA_sq f a (b / 10)

theorem OMA_sq_sound : ∀ f a b : ℕ, OMA_sq f a b = true →
    (Nat.digits 10 a).Sublist (Nat.digits 10 b)
  | 0, a, b, h => by
    have ha : a = 0 := by simpa [OMA_sq] using h
    subst ha; simp
  | f + 1, a, b, h => by
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · simp [OMA_sq, ha, hb] at h
    have da := Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero ha)
    have db := Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero hb)
    by_cases hm : a % 10 = b % 10
    · have h' : OMA_sq f (a / 10) (b / 10) = true := by simpa [OMA_sq, ha, hb, hm] using h
      rw [da, db, hm]
      exact (OMA_sq_sound f _ _ h').cons₂ _
    · have h' : OMA_sq f a (b / 10) = true := by simpa [OMA_sq, ha, hb, hm] using h
      rw [db]
      exact (OMA_sq_sound f _ _ h').cons _

set_option maxRecDepth 100000 in

theorem OMA.solution : OMA.R_oeis_a362018_R1_H2_R1_H2_R1.H1 := by
  have h : ∀ i < 1000, OMA_sq 2000 ((4816 + i) ^ 2) (2 ^ (4816 + i)) = true := by
    decide +kernel
  intro k hk1 hk2 hT
  have hk := h (k - 4816) (by omega)
  rw [show 4816 + (k - 4816) = k by omega] at hk
  exact hT (OMA_sq_sound _ _ _ hk)

