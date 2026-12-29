import OMAStatements.S_mo_322498
import Mathlib

-- Problem: mo-322498
-- Upstream: https://mathoverflow.net/questions/322498
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_322498 in
theorem OMA.solution : type_of% @OMA.S_mo_322498.main := by
  unfold IsVeryAmpleF2
  refine ⟨by decide, ?_, ?_⟩
  all_goals
    intro K F _ _ _
    let := @CommRing.ofMinimalAxioms K ⟨F.add⟩ ⟨F.mul⟩ ⟨F.neg⟩ ⟨F.zero⟩ ⟨F.one⟩ F.add_assoc
      F.zero_add F.add_left_neg F.mul_assoc F.mul_comm F.one_mul F.left_distrib
    have := IsField.isDomain ⟨⟨_, _, F.zero_ne_one⟩, F.mul_comm, (⟨_, F.mul_inv_cancel _ ·⟩)⟩
    simp only [IsSmoothChart, p1_U10, p1_U10_dx, p1_U10_dy, p1_U00, p1_U00_du, p1_U00_dv,
      p1_U11, p1_U11_dx, p1_U11_dw, p1_U01, p1_U01_du, p1_U01_dw,
      p2_U11, p2_U11_dx, p2_U11_dw, p2_U10, p2_U10_dx, p2_U10_dy, p2_U01, p2_U01_du, p2_U01_dw,
      p2_U00, p2_U00_du, p2_U00_dv, ofNatF, powF, show F.add = (· + ·) from rfl,
      show F.mul = (· * ·) from rfl, show F.zero = 0 from rfl, show F.one = 1 from rfl] at *
    and_intros <;> grind [mul_eq_zero]
