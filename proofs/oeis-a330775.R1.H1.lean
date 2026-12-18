import OMAReductions.R_oeis_a330775_R1
-- Step oeis-a330775.R1.H1: hypothesis H1 of reduction oeis-a330775.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `p ≤ 400` has an explicit even `0 < m ≤ p` with `m * p + 1` prime;
the other values are not prime (all facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a330775_R1.H1 := by
  intro p hp hprime
  interval_cases p <;> first
    | (norm_num at hprime; done)
    | (refine ⟨2, ⟨1, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ⟨3, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ⟨2, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ⟨5, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ⟨6, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ⟨4, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ⟨7, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ⟨12, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ⟨9, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ⟨13, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num)
