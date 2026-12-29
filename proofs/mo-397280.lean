import OMAStatements.S_mo_397280

-- Problem: mo-397280
-- Upstream: formal-conjectures statements/mo-397280.lean (declaration OMA.S_mo_397280.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Induction: sin^2 lies in [0,1], so x(n+1) lies between x(n)/4 + 1/100 and x(n)/4 + 101/100.
-/

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hx n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [hx n, pow_succ]
    have h0 := sq_nonneg (Real.sin (Real.pi * (θ n + x n / 2)))
    have h1 := Real.sin_sq_le_one (Real.pi * (θ n + x n / 2))
    constructor <;> nlinarith [ih.1, ih.2]
