import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R2_H3_R1

open Erdos1062 Filter
open scoped Classical Topology

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R2_H3_R1.H2 := by
  intro c hc0 htend
  have h0 := htend 0
  have hle : ∀ᶠ n : ℕ in atTop,
      (Nat.findGreatest (fun k =>
        ∃ A ⊆ Set.Ioc (n / (0 + 4)) n, ForkFree A ∧ A.ncard = k) n : ℝ) / (n : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_one hnpos]
    exact_mod_cast Nat.findGreatest_le n
  have hc_le : c 0 ≤ 1 := le_of_tendsto h0 hle
  linarith
