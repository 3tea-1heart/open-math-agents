import OMAStatements.S_oeis_a047098
import Mathlib

open Nat Finset

open OMA.S_oeis_a047098 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047098.main := by
  let T (N r : ℕ) : ℚ := ∑ k ∈ range (r + 1), ((N.choose k : ℕ) : ℚ)
  have Ts (N r : ℕ) : T (N + 1) r = 2 * T N r - (N.choose r : ℚ) := by
    induction r with
    | zero => simp [T]; norm_num
    | succ r ih =>
      simp only [T, sum_range_succ] at ih ⊢
      rw [choose_succ_succ']
      push_cast
      linarith
  let b (p : ℕ) : ℚ := (3*p).choose p
  -- The partial sums and the diagonal form a two-dimensional recurrence.
  have step (p : ℕ) :
      (a (p+1) : ℚ) = 8 * a p - (10 * p + 6) * b p / ((p+1)*(2*p+1)) ∧
      b (p+1) = 3*(3*p+1)*(3*p+2)*b p / (2*(p+1)*(2*p+1)) := by
    have ha (m : ℕ) : (a m : ℚ) = 2 * b m - T (3*m) m := by simp [a, b, T]
    have h1 : ((3*p+1).choose (p+1) : ℚ) = (3*p+1)*b p / (p+1) := by
      rw [eq_div_iff (by positivity)]
      dsimp [b]
      exact_mod_cast (add_one_mul_choose_eq (3*p) p).symm
    have h0 : ((3*p).choose (p+1) : ℚ) = (3*p+1).choose (p+1) - b p := by
      rw [choose_succ_succ']
      simp [b]
    have h2 : ((3*p+2).choose (p+1) : ℚ) =
        (3*p+1).choose (p+1) * (3*p+2) / (2*p+1) := by
      rw [eq_div_iff (by positivity)]
      have h := choose_mul_succ_eq (3*p+1) (p+1)
      rw [show 3*p+1+1-(p+1) = 2*p+1 by omega] at h
      exact_mod_cast h.symm
    have h3 : b (p+1) = (3*p+2).choose (p+1) * (3*p+3) / (2*p+2) := by
      rw [eq_div_iff (by positivity)]
      have h := choose_mul_succ_eq (3*p+2) (p+1)
      rw [show 3*p+2+1-(p+1) = 2*p+2 by omega] at h
      dsimp [b]
      rw [show 3*(p+1) = 3*p+3 by ring]
      exact_mod_cast h.symm
    have he : T (3*p) (p+1) = T (3*p) p + (3*p).choose (p+1) := by
      simp only [T, sum_range_succ]
    rw [ha, ha, show 3*(p+1) = 3*p+3 by ring, Ts (3*p+2), Ts (3*p+1), Ts (3*p),
      he, h3, h2, h0, h1]
    constructor <;> field_simp <;> ring
  intro n hn
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hn
  qify
  simp only [Nat.reduceSubDiff]
  rw [(step (p+2)).1, (step (p+1)).1, (step p).1, (step (p+1)).2, (step p).2]
  push_cast
  field_simp
  ring
