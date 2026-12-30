import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158280
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [192415, 192671, 204967, 205215, 205247, 205503, 205759, 206239, 206271, 206491, 206495, 206751, 207007, 207055, 207295, 207311, 207519, 207527, 207551, 207567, 207783, 208031, 208063, 208079, 208319, 208543, 208799, 208807, 209055, 221351, 221407, 221599, 221631, 221851, 221887, 222143, 222367, 222655, 222927, 223391, 223399, 223439, 223679, 223695, 223903, 223935, 224191, 224415, 224423, 224671, 224923, 224975, 225183, 225215, 225439, 237735, 237983, 238015, 238271, 238495, 238527, 239007, 239039, 239263, 239311, 239527, 239775, 239783, 240063, 240283, 240287, 240295, 240319, 240335, 240551, 240799, 240807, 241087, 241103, 241311, 241359, 241575, 241599, 241823, 254119, 254911, 255391, 255423, 255439, 255647, 255695, 256159, 256207, 256415, 256447, 256463, 256679, 256719, 256935, 257183, 257191, 257487, 257695, 257703, 257727, 257951, 258207]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
