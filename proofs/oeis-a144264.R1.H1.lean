import OMAReductions.R_oeis_a144264_R1

open OMA.S_oeis_a144264

theorem OMA.solution : OMA.R_oeis_a144264_R1.H1 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun hunb => ?_⟩
  · change a014085 0 ≠ a014085 1; decide
  · change a014085 1 = a014085 2; decide
  · change a014085 2 = a014085 3; decide
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨k, hgt, heq⟩ := hunb (max N 2) (le_max_right N 2)
    exact ⟨k, heq, by omega⟩
