import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158593
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [65775, 65787, 66023, 66031, 66047, 66279, 66287, 66299, 66527, 66543, 66559, 66791, 66799, 66815, 67039, 67047, 67303, 67327, 67579, 67583, 67823, 68063, 68071, 68079, 68095, 68347, 68351, 68591, 68607, 68847, 68859, 68863, 69103, 69119, 69359, 69375, 82159, 82415, 82431, 82687, 82911, 82943, 83175, 83183, 83199, 83423, 83431, 83439, 83455, 83687, 83711, 83963, 83967, 84199, 84207, 84219, 84223, 84447, 84463, 84479, 84711, 84719, 84731, 84975, 84991, 85231, 85247, 85487, 85503, 85759]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 131072)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
