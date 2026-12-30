import OMAStatements.S_mo_118977
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc73e42dabf8cba661cbd40a28b141e14c078953/proofs/mo-196362.lean#L606-L620 (via LTS Wiki)
open OMA.S_mo_118977 MeasureTheory Real Complex
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118977.main) := λ h => by
  let f (a : M) : ℂ := if a = 1 then 1 else 0
  have e : logFn f = λ x ↦ if x = 0 then 1 else 0 := by
    ext x
    simp only [logFn, f, Matrix.one_fin_two]
    split_ifs
    on_goal 2 => have := log_exp (x := x * I) (by simp_all) (by simp_all)
    all_goals simp_all [pi_pos, pi_pos.not_gt]
  have g : logFn 0 = 0 := by ext; simp [logFn]
  have s : tsupport (logFn f) = {0} := by simp [e, tsupport, Function.support]
  simpa [s, g] using h f 0 (by simp [ClassFn, f, mul_eq_one_comm]) (λ _ _ _ _ ↦ rfl) (by simp [s]) (by simp [g, convex_empty]) (by
    ext; exact integral_congr_ae ((volume.ae_ne 0).mono λ x hx ↦ by simp [e, g, hx]))
