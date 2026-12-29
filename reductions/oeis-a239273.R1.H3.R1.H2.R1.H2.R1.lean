import OMAReductions.R_oeis_a239273_R1_H3_R1_H2_R1
import Mathlib

/-!
# A four-size product test for the strip statistic
Credit: @Zihanbubu. Source: https://oeis.org/A239273.

Compare the two products in the third log difference using only
integer inequalities. No candidate bulk or surface constant enters
the test. The quadratic loss from propagating curvature is paid
for by two of the four powers in the local estimate.
-/
namespace OMA.R_oeis_a239273_R1_H3_R1_H2_R1_H2_R1
open OMA.S_oeis_a239273

def H1 : Prop :=
  ∀ (d : ℕ → ℝ) (n : ℕ) (E : ℝ), 0 ≤ E →
    (∀ i : ℕ, n ≤ i → i < 4*n → |d (i+2)-2*d (i+1)+d i| ≤ E) →
    |d (4*n)-3*d (2*n)+2*d n| ≤ 12*(n:ℝ)^2*E

def H2 : Prop :=
  ∃ C : ℕ, ∀ i : ℕ,
    let X := tilingCount (i+3) * tilingCount (i+1)^3
    let Y := tilingCount (i+2)^3 * tilingCount i
    let q := (i+1)^4
    0 < tilingCount i ∧ q*X ≤ (q+C)*Y ∧ q*Y ≤ (q+C)*X

theorem main : H1 → H2 → OMA.R_oeis_a239273_R1_H3_R1_H2_R1.H2 := by
  intro propagate test
  obtain ⟨C,hC⟩ := test
  let t := fun i => (tilingCount i : ℝ)
  have pos (i : ℕ) : 0 < t i := by
    unfold t
    exact_mod_cast (hC i).1
  let d := fun i => Real.log (t (i+1)) - Real.log (t i)
  have slope (x y q : ℝ) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
      (h : q*x ≤ (q+C)*y) : Real.log x - Real.log y ≤ (C:ℝ)/q := by
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    field_simp
    nlinarith
  have diff (i : ℕ) : |d (i+2)-2*d (i+1)+d i| ≤ (C:ℝ)/((i:ℝ)+1)^4 := by
    let X := t (i+3)*t (i+1)^3
    let Y := t (i+2)^3*t i
    let q := ((i:ℝ)+1)^4
    have hx : 0 < X := mul_pos (pos _) (pow_pos (pos _) _)
    have hy : 0 < Y := mul_pos (pow_pos (pos _) _) (pos _)
    have hq : 0 < q := by unfold q; positivity
    have e : d (i+2)-2*d (i+1)+d i = Real.log X - Real.log Y := by
      unfold X Y d
      rw [Real.log_mul (pos _).ne' (pow_pos (pos _) _).ne',
        Real.log_mul (pow_pos (pos _) _).ne' (pos _).ne', Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [e, abs_le]
    constructor
    · apply neg_le.mp
      rw [neg_sub]
      apply slope _ _ q hy hx hq
      unfold q X Y t
      exact_mod_cast (hC i).2.2
    · apply slope _ _ q hx hy hq
      unfold q X Y t
      exact_mod_cast (hC i).2.1
  have conv : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  change Summable (fun n : ℕ => d (4*n)-3*d (2*n)+2*d n)
  apply Summable.of_norm_bounded (g := fun n : ℕ => 12*(C:ℝ)*(1/((n:ℝ)+1)^2))
    (conv.mul_left (12*(C:ℝ)))
  intro n
  rw [Real.norm_eq_abs]
  have b := propagate d n ((C:ℝ)/((n:ℝ)+1)^4) (by positivity) (by
    intro i hi _
    refine (diff i).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _)
  apply b.trans
  calc
    _ ≤ 12*((n:ℝ)+1)^2*((C:ℝ)/((n:ℝ)+1)^4) := by
      gcongr
      linarith
    _ = _ := by field_simp

end OMA.R_oeis_a239273_R1_H3_R1_H2_R1_H2_R1
