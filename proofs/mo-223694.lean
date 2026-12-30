import OMAStatements.S_mo_223694

theorem OMA.solution : type_of% @OMA.S_mo_223694.main := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ i ↦ ⟨Quot.ind (·.1.2.1 i), Quot.ind (·.1.2.2),
      continuous_quot_lift _ ((continuous_apply i).comp (by fun_prop))⟩⟩
  -- replace every point of a join by a representative
  all_goals repeat' first | refine Quot.ind fun p ↦ ?_ | intro h | constructor
  all_goals
    first
    -- identities between maps: equal weights and equal group entries
    | exact Quot.sound ⟨by simp, by simp [Fin.forall_fin_succ', mul_assoc]⟩
    -- injectivity: read the relation back
    | exact Quot.sound (And.imp (by simp [Subtype.ext_iff]) (by simp [Fin.forall_fin_succ']) (Quotient.exact h))
    -- some weight is nonzero since the weights sum to 1
    | have ⟨i, hi⟩ : ∃ i, p.1.1 i ≠ 0 := by
        by_contra! h
        simpa [h] using p.1.2.2
      have e : _ = _ * _ := (Quotient.exact h.symm).2 i hi
      first
      | simpa using e
      | exact eq_div_of_mul_eq' e.symm ▸ div_mem (Subtype.mem _) (Subtype.mem _)
