import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158293
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [8443, 8679, 8687, 8703, 8935, 8943, 8959, 9183, 9215, 9447, 9455, 9467, 9695, 9703, 9727, 9967, 9983, 10235, 10239, 10471, 10479, 10491, 10719, 10751, 10983, 10991, 11003, 11263, 11495, 11503, 11515, 11519, 11759, 11775, 12015, 12031, 24827, 25055, 25063, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26863, 26875, 26879, 27103, 27135, 27367, 27387, 27391, 27647, 27887, 27899, 28159, 28391, 28399, 28415, 41211, 41455, 41471, 41703, 41711, 41727, 41951, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247, 43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799, 57583, 57595, 57823, 57831, 57855, 58095, 58111, 58335, 58607, 58847, 58879, 59111, 59119, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60399, 60415, 60647, 60655, 60667, 60927, 61159, 61167, 61183, 73979, 74239, 74471, 74479, 74491]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
