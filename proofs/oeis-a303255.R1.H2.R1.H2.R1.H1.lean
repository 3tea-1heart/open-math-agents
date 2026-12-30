import OMAReductions.R_oeis_a303255_R1_H2_R1_H2_R1

-- Step oeis-a303255.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a303255.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156346
open OMA.S_oeis_a303255

private def safe (m : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 1 ∨ x = 2 ∨ x = 4)
  | t+1, x => if x = m then false else safe m t (collatz x)

private theorem sound (m : ℕ) (hm : 4 < m) (t x : ℕ) (ok : safe m t x = true)
    (j : ℕ) : collatz^[j] x ≠ m := by
  induction t generalizing x j with
  | zero =>
    rw [safe, decide_eq_true_eq] at ok
    induction j generalizing x with
    | zero => change x ≠ m; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      rcases ok with rfl | rfl | rfl <;> decide
  | succ t ih =>
    rw [safe] at ok
    split at ok
    · contradiction
    · rename_i ne
      cases j with
      | zero => exact ne
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact ih _ ok _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cases75 : ∀ i : Fin 75,
    let m := 4 * i.val + 303
    safe m 200 (collatz m) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a303255_R1_H2_R1_H2_R1.H1 := by
  intro m p lo hi residue hp
  have h := cases75 ⟨(m-303)/4, by omega⟩
  dsimp only at h
  rw [show 4 * ((m-303)/4) + 303 = m by omega] at h
  cases p with
  | zero => omega
  | succ p =>
    rw [Function.iterate_succ_apply]
    exact sound m (by omega) 200 _ h p
