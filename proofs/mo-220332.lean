import OMAStatements.S_mo_220332

open OMA.S_mo_220332

private theorem sub_add_cancel (A : FormSpace) (a b : A.Form) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_comm (A.neg b) b, A.add_neg, A.add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_220332.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A M
    exact M.diff_eq
  · intro A M
    have h := congrArg (fun z => A.add z M.omegaWP) M.diff_eq
    rw [sub_add_cancel A M.omegaWPD M.omegaWP] at h
    exact h
  · intro A M hz
    exact M.empty_divisor_zero hz
  · intro A a b
    exact sub_add_cancel A a b
