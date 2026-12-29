import OMAReductions.R_oeis_a214498_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := by
  intro n hle hpos
  interval_cases n <;> first
    | refine ⟨18, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨0, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨3, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨141, ?_, ?_⟩ <;> norm_num <;> done
    | exact ⟨54, by norm_num, by norm_num⟩
