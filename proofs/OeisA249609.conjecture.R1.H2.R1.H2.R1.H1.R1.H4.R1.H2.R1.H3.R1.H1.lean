import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A249609
-- Credit: @PythonProgrammer77
-- Determine the exact lower endpoint before considering any binomial coefficients.
private def allowed (q : ℕ) : Prop :=
  q % 9450 ∈ ([1180,1600,2650,3074,3490,4960,4964,6854,8320,9160] : List ℕ)

private theorem firstAllowed : IsLeast {q : ℕ | allowed q} 1180 := by
  constructor
  · change allowed 1180
    unfold allowed
    decide
  intro q h
  change allowed q at h
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at h
  have ht := Nat.mod_le q 9450
  omega

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro q hq hr
  have h : 1180 ≤ q := firstAllowed.2 (show allowed q from hr)
  exact (Nat.not_le_of_gt (by decide : 300 < 1180) (h.trans hq)).elim
