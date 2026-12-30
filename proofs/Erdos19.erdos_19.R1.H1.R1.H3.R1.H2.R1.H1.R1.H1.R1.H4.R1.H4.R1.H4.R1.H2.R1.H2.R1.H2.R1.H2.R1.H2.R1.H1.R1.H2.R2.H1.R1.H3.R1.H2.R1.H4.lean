import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    color 0x9423518363a45a2893a284107485977608458476529a51692071630,
    color 0x86759a72273553916580964a65893a4068279a7281383104114a250,
    color 0x6386745476897433278059a7523aa405231643a59819812081a2470],
    branch [
    color 0x48650a2353065a738a382791637a985687408612594672141042530,
    color 0x4893638227a5365179754829a4864536798075a4916561201104320,
    color 0x8a5208627aa56373174a6926a943936785407916385572101391820],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [140, 4672]) :=
  from_hybrid_form_tree 1 4 [140, 4672] tree4672 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [140, 6208]) :=
  from_hybrid_form_tree 1 4 [140, 6208] tree6208 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 4 [140, 6656]) :=
  from_hybrid_form_tree 1 4 [140, 6656] tree6656 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [4672, 6208, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 4672])).mp certify4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 6656])).mp certify6656 ht
