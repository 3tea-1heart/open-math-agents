import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H1_R1.H1 := by
  intro X _ _ _ _ _ hsc hinf
  let : Infinite X := ⟨hinf⟩
  -- The second-countable topology gives a countable local basis at every point.
  exact ⟨Classical.arbitrary X, inferInstance⟩
