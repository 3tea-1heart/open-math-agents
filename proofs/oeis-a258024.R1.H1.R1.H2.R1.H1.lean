import OMAReductions.R_oeis_a258024_R1_H1_R1_H2_R1

-- Problem: oeis-a258024.R1.H1.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade, reduction in receipt 156793.
-- Uses: @ckpxgfnksd-max, signed trapping argument for n ≤ 300 in PR 375295.
-- Source: https://oeis.org/A258024
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/oeis-a258024.R1.H1.R1.H1.lean (via LTS Wiki)
-- The new trap is [-600,600]. Seven decimal places suffice to locate 355
-- relative to 113π, where the previous six-place enclosure straddles 355.

open OMA.S_oeis_a258024
open Real

private theorem pi_lower_258024 : 3.1415926 < π := by
  linarith only [pi_gt_d20]

private theorem pi_upper_258024 : π < 3.1415927 := by
  linarith only [pi_lt_d20]

-- Both period endpoints and the signed pole distance use units of 10⁻⁷.
-- On the positive side of tan we need a sharper bound to exclude fixed points.
private def periodIndex (x : ℕ) := x * 10000000 / 31415927

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem certificate :
    ∀ i : Fin 599, let x := i.val + 2
                   let k := periodIndex x
                   k * 31415927 ≤ x * 10000000 ∧ x * 10000000 < (k + 1) * 31415926 ∧
                   (20000000 * x * (x - 1) + 20000000 < (2 * k + 1) * 31415926 * (x - 1) ∨
                    (2 * k + 1) * 31415927 * 600 + 20000000 < 20000000 * x * 600) := by
  decide +kernel

-- Use tan x = 1 / tan z with z the signed distance from x to the pole
-- in its period. As in the parent reduction, |tan z| ≥ |z|.
set_option maxHeartbeats 1200000 in
private theorem tan_bounds_nat (x : ℕ) (hx : 2 ≤ x) (hb : x ≤ 600) :
    -600 < tan (x : ℝ) ∧ tan (x : ℝ) < x - 1 := by
  have hc := certificate ⟨x - 2, by omega⟩
  dsimp only at hc
  rw [Nat.sub_add_cancel hx] at hc
  let k := periodIndex x
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hl : (k : ℝ) * 31415927 ≤ x * 10000000 := by exact_mod_cast hc.1
  have hr : (x : ℝ) * 10000000 < (k + 1 : ℝ) * 31415926 := by exact_mod_cast hc.2.1
  have hkl := mul_le_mul_of_nonneg_left pi_lower_258024.le (Nat.cast_nonneg (α := ℝ) k)
  have hku := mul_le_mul_of_nonneg_left pi_upper_258024.le (Nat.cast_nonneg (α := ℝ) k)
  let z : ℝ := π / 2 - (x - k * π)
  have zl : -(π / 2) < z := by dsimp [z]; linarith only [hr, hkl, pi_lower_258024]
  have zr : z < π / 2 := by
    dsimp [z]
    by_cases hz : k = 0
    · simp [hz]; linarith
    · have h := mul_lt_mul_of_pos_left pi_upper_258024 (show (0 : ℝ) < k by positivity)
      linarith only [hl, h]
  have ht : tan (x : ℝ) = (tan z)⁻¹ := by
    have he : (x : ℝ) - (k : ℤ) * π = π / 2 - z := by dsimp [z]; push_cast; ring
    rw [← Real.tan_sub_int_mul_pi (x : ℝ) (k : ℤ), he, tan_pi_div_two_sub]
  rw [ht]
  rcases hc.2.2 with h | h
  · have h' : (20000000 : ℝ) * x * (x - 1) + 20000000 <
        (2 * k + 1 : ℝ) * 31415926 * (x - 1) := by
      have hR := Nat.cast_lt (α := ℝ) |>.mpr h
      push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at hR
      exact hR
    have hxp : 0 < (x : ℝ) - 1 := by linarith
    have hprod : 1 < z * (x - 1) := by
      dsimp [z]
      linarith only [h', mul_le_mul_of_nonneg_right hkl hxp.le,
        mul_le_mul_of_nonneg_right pi_lower_258024.le hxp.le]
    have hz : 0 < z := pos_of_mul_pos_left (by linarith : 0 < z * (x - 1)) hxp.le
    have hp := tan_pos_of_pos_of_lt_pi_div_two hz zr
    refine ⟨by linarith [inv_pos.mpr hp], ?_⟩
    rw [← one_div, div_lt_iff₀ hp, mul_comm ((x : ℝ) - 1)]
    exact hprod.trans_le (mul_le_mul_of_nonneg_right (le_tan hz.le zr) hxp.le)
  · have h' : (2 * k + 1 : ℝ) * 31415927 * 600 + 20000000 < 20000000 * (x : ℝ) * 600 := by
      exact_mod_cast h
    have hz : 1 < 600 * (-z) := by dsimp [z]; linarith only [h', hku, pi_upper_258024]
    have hp := tan_pos_of_pos_of_lt_pi_div_two (by linarith : 0 < -z) (by linarith)
    have hb' : (tan (-z))⁻¹ < 600 := by
      rw [← one_div, div_lt_iff₀ hp]
      linarith only [hz, le_tan (by linarith : 0 ≤ -z) (by linarith)]
    have hpos := inv_pos.mpr hp
    rw [tan_neg, inv_neg] at hb' hpos
    constructor <;> linarith

private theorem tan_bounds (x : ℤ) (hx : 2 ≤ x) (hb : x ≤ 600) :
    -600 < tan (x : ℝ) ∧ tan (x : ℝ) < x - 1 := by
  lift x to ℕ using (by omega)
  simpa using tan_bounds_nat x (by omega) (by omega)

-- The strict upper bound at x ≥ 2 rules out both x and -x after flooring.
private theorem step (x : ℤ) (hx : -600 ≤ x ∧ x ≤ 600) :
    (-600 ≤ g x ∧ g x ≤ 600) ∧ (g x = x → x = 0 ∨ x = 1) := by
  have h1 : 1 < tan 1 ∧ tan 1 < 2 := by
    refine ⟨lt_tan (by norm_num) (by linarith [pi_gt_three]), ?_⟩
    have hc := one_sub_sq_div_two_lt_cos (show (1 : ℝ) ≠ 0 by norm_num)
    rw [tan_eq_sin_div_cos, div_lt_iff₀ (by linarith : 0 < cos 1)]
    linarith [sin_lt (show (0 : ℝ) < 1 by norm_num)]
  have lo : (g x : ℝ) ≤ tan (x : ℝ) := Int.floor_le _
  have hi : tan (x : ℝ) < (g x : ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_or_gt 2 x with hp | hp
  · obtain ⟨a, b⟩ := tan_bounds x hp hx.2
    have hlow : (-600 : ℤ) - 1 < g x := by
      exact_mod_cast (by linarith : (-600 : ℝ) - 1 < g x)
    have hs : g x < x := by exact_mod_cast (by linarith : (g x : ℝ) < x)
    omega
  by_cases hn : x ≤ -2
  · obtain ⟨a, b⟩ := tan_bounds (-x) (by omega) (by omega)
    rw [Int.cast_neg, tan_neg] at a b
    have hhigh : g x < 600 := by exact_mod_cast (by linarith : (g x : ℝ) < 600)
    have hs : x < g x := by exact_mod_cast (by linarith : (x : ℝ) < g x)
    omega
  have h : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl | rfl
  · have h : g (-1) = -2 := by
      apply Int.floor_eq_iff.mpr
      norm_num [tan_neg]
      constructor <;> linarith
    rw [h]; omega
  · norm_num [g]
  · have h : g 1 = 1 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith
    rw [h]; omega

theorem OMA.solution : OMA.R_oeis_a258024_R1_H1_R1_H2_R1.H1 := by
  intro n i _ hn hfix
  have trap : ∀ j : ℕ, -600 ≤ g^[j] (n : ℤ) ∧ g^[j] (n : ℤ) ≤ 600 := by
    intro j
    induction j with
    | zero => simp; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).1
  exact (step _ (trap i)).2 hfix
