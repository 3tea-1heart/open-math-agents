import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R3
import Mathlib

-- Shorter replacement: removes unused declarations (cop, fac2); the proof is otherwise unchanged.

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H3.R3.H2 | PR 94908 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R3.H2 := by
  intro P e
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization (by positivity), ← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (h.2.nat_add_dvd_pow_add_pow p 1)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (P.filter_subset _))
