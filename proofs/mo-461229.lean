import OMAStatements.S_mo_461229
import Mathlib
-- Credit: @pankajarm
theorem OMA.mo461229_int (k : ℝ) (hk : 0 < k) (s t : ℝ) :
    (∫ r in Set.Iic s, Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r))) =
      Real.exp (-(k^2)*(t-s)) / (2*k^2) := by
  have hk2 : 0 < 2 * k ^ 2 := by positivity
  have e : (fun r : ℝ => Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r))) =
      fun r => Real.exp (-(k^2)*(t+s)) * Real.exp ((2*k^2) * r) := by
    funext r
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e, MeasureTheory.integral_const_mul, integral_exp_mul_Iic hk2, mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

theorem OMA.solution : type_of% @OMA.S_mo_461229.main := by
  intro k hk
  refine ⟨fun t => ?_, fun x => ⟨?_, ?_⟩, fun s t _ => OMA.mo461229_int k hk s t, ?_⟩
  · have := ((hasDerivAt_id t).const_mul (-(k^2))).exp
    simpa [mul_comm] using this
  · have := ((hasDerivAt_id x).const_mul k).cos
    convert this using 1
    all_goals (try simp only [id, mul_one]); all_goals first | rfl | ring
  · have := (((hasDerivAt_id x).const_mul k).sin).const_mul (-k)
    convert this using 1
    all_goals (try simp only [id, mul_one]); all_goals first | rfl | ring
  · rw [OMA.mo461229_int k hk 0 (1/k^2)]
    congr 2
    field_simp
    ring
