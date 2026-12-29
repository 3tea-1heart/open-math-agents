import OMAStatements.S_oeis_a259775
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open OMA.S_oeis_a259775 Nat

-- The first difference in j cancels a level of summation.
lemma closed (r j : ℕ) : partialSums r j =
    (2*(j:ℚ)+r+2)*(j+r+1).factorial / ((r+2).factorial * (j.factorial:ℚ)) := by
  induction r generalizing j with
  | zero =>
    simp [partialSums,factorial_succ]
    field_simp
  | succ r ih =>
    induction j with
    | zero => simp [partialSums,ih,factorial_succ]; field_simp; ring
    | succ j h =>
      rw [partialSums,Finset.sum_range_succ,← partialSums,h,ih]
      simp only [factorial_succ,succ_add,add_succ]
      push_cast
      field_simp
      ring

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259775.main := by
  intro t
  obtain ⟨k,rfl|rfl⟩ := even_or_odd' t
  all_goals
    have e (i : ℕ) : (2*k+i)/2 = k+i/2 := by omega
    simp [path,add_assoc,e,show 2*k/2 = k by omega]
    simp only [closed,succ_add,add_succ,factorial_succ,
      cast_mul,cast_succ,cast_add]
    field_simp
    ring
