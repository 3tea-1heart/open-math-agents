import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H1_R1

/-!
The upper branch of the split at 300 retains the bound of eight runners.
Its index range is empty, independently of the speed hypotheses.
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H1_R1.H2 := by
  intro m hlarge _ hsmall
  exact False.elim ((Nat.not_le_of_gt hlarge) (hsmall.trans (by decide)))
