import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R4_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
Adapted from the ABC.abc.variants.quality.R3 proof tree in lefttosolve2/open-math-agents
(cdebf15c1181655de010ca6aef6ea326b82de276) to prove the ABC bound here.
The proof uses 12 reductions and 13 leaf proofs,
each <= 450 KB and <= 260 local definitions per reduction.
(The `diag_bound` tactic / `Bound.lean` and all `set_option`, `attribute`,
`notation`, and disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

namespace OAI.NumberTheory.ABC.Scale
open Real
variable (σ : Scale)
lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end OAI.NumberTheory.ABC.Scale
theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R4_H1_R1_H2_R1_H2_R1_H2_R1.H1 := fun σ => @OAI.NumberTheory.ABC.Scale.log_N_le σ
