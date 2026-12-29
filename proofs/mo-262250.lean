import OMAStatements.S_mo_262250
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262250.main) := by
  intro h
  obtain ⟨m, h1, h2, -⟩ := h 1 1 (fun _ => 1) (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (fun _ => ⟨le_rfl, by norm_num⟩)
    (fun d hd _ i => by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      simpa using hd)
    Nat.prime_two (by norm_num) (by norm_num)
  norm_num at h1 h2
  have : (m : ℝ) < 1 := by linarith
  linarith
