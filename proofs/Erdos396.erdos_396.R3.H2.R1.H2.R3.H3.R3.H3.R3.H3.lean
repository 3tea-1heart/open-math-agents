import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H3 states the same proposition as OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H3,
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7cda6cfd8035245d6149bb54f9b72fc3f6f2041f/proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H3.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H3 := by
  intro k n p m hp hkn hkp hb
  by_cases hex : ∃ j ∈ Finset.range (k + 1), p ∣ n - j
  · obtain ⟨j, hj, hdj⟩ := hex
    have := Finset.mem_range.1 hj
    rw [Finset.sum_eq_single_of_mem j hj fun i hi hij =>
      padicValNat.eq_zero_of_not_dvd fun hdi => by
        have := Finset.mem_range.1 hi
        have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdi hdj) (by omega)
        have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdj hdi) (by omega)
        omega]
    exact hb j (by omega) hdj
  · exact (Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd fun h =>
      hex ⟨i, hi, h⟩).trans_le (Nat.zero_le _)
