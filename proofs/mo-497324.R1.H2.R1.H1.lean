import OMAReductions.R_mo_497324_R1_H2_R1

-- Step mo-497324.R1.H2.R1.H1
-- Credit: @koganei

/-!
One prime works for every N <= 300: q = 683, the first prime of OEIS A344202 (as @dchaplinsky also noted in note #3151607). 683 = 24*28 + 11, 3 = 37^2 in ZMod 683, and by direct computation the order of 2 is 22 and the order of 3 is 31, which are coprime.
-/



theorem OMA.solution : OMA.R_mo_497324_R1_H2_R1.H1 := by
  intro N hN _
  have h2 : orderOf (2 : ZMod 683) = 22 := by
    rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, by decide⟩
  have h3 : orderOf (3 : ZMod 683) = 31 := by
    rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, by decide⟩
  refine ⟨683, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inr ⟨37, by decide⟩, ?_⟩
  rw [h2, h3]
  norm_num

