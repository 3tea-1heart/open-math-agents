import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158294
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [74495, 74719, 74751, 74991, 75003, 75007, 75231, 75239, 75263, 75503, 75519, 75771, 75775, 76015, 76027, 76031, 76255, 76287, 76519, 76539, 76543, 76799, 77031, 77039, 77051, 77055, 77311, 77551, 77567, 90363, 90599, 90607, 90623, 90855, 90863, 90875, 90879, 91375, 91391, 91615, 91647, 92159, 92391, 92399, 92411, 92415, 92639, 92671, 92903, 92911, 92923, 92927, 93167, 93183, 93423, 93435, 93679, 93695, 93927, 93935, 93951, 106747, 106975, 106991, 107007, 107239, 107247, 107487, 107503, 107759, 107999, 108271, 108543, 108775, 108783, 108795, 108799, 109023, 109031, 109055, 109295, 109307, 109551, 109567, 109799, 109807, 109819, 110063, 110079, 110311, 110319, 110335, 123119, 123131, 123359, 123391, 123623, 123643, 123647, 123871, 123903, 124143, 124155, 124159, 124383, 124415, 124655, 124671, 124923, 124927, 125167, 125407, 125423, 125439, 125671, 125691, 125695, 125935, 125951, 126191, 126203, 126207, 126463, 126695, 126719, 139515, 139751, 139759, 139775, 140007, 140015, 140027, 140031, 140255, 140287, 140519, 140527]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
