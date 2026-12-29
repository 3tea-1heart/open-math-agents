import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158298
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [65263, 65279, 65519, 65535, 77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95231, 95463, 95471, 95487, 95975, 95999, 96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831, 110843, 111079, 111087, 111343, 111359, 111583, 111615, 111847, 111855, 112095, 112383, 112639, 112879, 112891, 113119, 113135, 113151, 113383, 113391, 113403, 113659, 113663, 113903, 113919, 114159, 114175, 114431, 114687, 126975, 127215, 127227, 127455, 127463, 127471, 127487, 127719, 127727, 127743, 127967, 127999, 128231, 128239, 128511, 128743, 128767, 129023, 129263, 129275, 129279, 129503, 129519, 129535, 129767, 129791, 130031, 130047, 130287, 130299, 130303, 130527]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
