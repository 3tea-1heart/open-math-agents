import OMAReductions.R_Erdos685_erdos_685_parts_i_R2_H2_R1

/-!
Proof of Erdos685.erdos_685.parts.i.R2.H2.R1.H2.
For epsilon > 1 and any n >= 2, we have n ^ (3 / 5) < n ^ epsilon, so no k satisfies
n ^ epsilon < k <= n ^ (3 / 5).
-/

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R2_H2_R1.H2 := by
  intro ε _ hε δ _
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn k hlt hle _ => ?_⟩
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hr : (n : ℝ) ^ (3 / 5 : ℝ) < (n : ℝ) ^ ε :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  linarith
