import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-! Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 255,
skip 255,
skip 255,
skip 95,
skip 95,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 15,
skip 15,
skip 15,
skip 15,
skip 15,
skip 255,
skip 255,
skip 255,
skip 255,
skip 95,
skip 95,
skip 383,
skip 95,
skip 383,
skip 383,
skip 383,
skip 95,
skip 95,
skip 255,
skip 383,
skip 95,
skip 95,
skip 15,
skip 15,
skip 15,
skip 15,
skip 255,
skip 15,
skip 15,
skip 15,
skip 15,
skip 15,
skip 255]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 2 1 [42, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_of_tree 2 1 [42, 642] tree642 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree644 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 3,
skip 1023,
skip 1023,
skip 95,
skip 95,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 15,
skip 15,
skip 15,
skip 15,
skip 11,
skip 1023,
skip 1023,
skip 1023,
skip 95,
skip 95,
skip 383,
skip 95,
skip 383,
skip 383,
skip 383,
skip 95,
skip 95,
skip 383,
skip 383,
skip 95,
skip 95,
skip 15,
skip 15,
skip 15,
skip 15,
skip 1023,
skip 15,
skip 15,
skip 15,
skip 15,
skip 15,
skip 1023]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified644 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 2 1 [42, 644] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_of_tree 2 1 [42, 644] tree644 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro m hm
  change m ∈ ([642, 644] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified642
  · exact verified644
