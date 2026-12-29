import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A006370
-- Credit: @PythonProgrammer77
-- Adapted from my bounded orbit proof for A208981 in #390173.
open OMA.S_oeis_a006370

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem decreased : ∀ n ∈ List.range 301, 4 < n → collatzStep^[150] n < n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn hres _
  have hl : 4 < n := by
    rw [Nat.mod_eq_of_lt (by omega : n < 8192)] at hres
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
    omega
  exact ⟨150, decreased n (List.mem_range.mpr (by omega)) hl⟩
