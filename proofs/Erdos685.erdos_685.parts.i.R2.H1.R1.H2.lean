import OMAReductions.R_Erdos685_erdos_685_parts_i_R2_H1_R1

/-!
Proof of Erdos685.erdos_685.parts.i.R2.H1.R1.H2.
For eta > 1, epsilon > 0, and any n >= 2, we have n ^ (1 - epsilon) < n ^ (17 / 30 + eta),
so no k satisfies n ^ (17 / 30 + eta) < k <= n ^ (1 - epsilon).
-/

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R2_H1_R1.H2 := by
  intro η _ hη ε hε δ _
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn k _ hlt hle => ?_⟩
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hr : (n : ℝ) ^ (1 - ε) < (n : ℝ) ^ (17 / 30 + η) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  linarith
