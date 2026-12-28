import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-! Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [branch [finish [(4063234982280,[(8,0xa1033102a804cc40a9405b102a4116c40a9015b102a1414c40a8241b102a0192c40a)]),(5107069717129,[(5,0x28110c4069202b101a1814c40684863101a0842c406)]),(101267466161034,[(1,0x21080c40a)]),(2584799445259,[(1,0x2104cc401)]),(52940501982606,[(1,0x29002c402)])] [(0,[(30,0x305000000305000305000305000000305000305000305305305305305000000000000000305000305000305000)])],
finish [] [(8,[])],
skip 7,
skip 7],
branch [finish [(27362333394307,[(14,0xa012b102a6012c40a9404b102a4414c40a90433102a4050c40a8a013102a2098c40a88153102a1214c40a82413102a0884c40a80923102a0194c40a)]),(58351931172870,[(7,0x2840ac4089202b10222118c4088503310221090c4088412b10220a16c408)]),(29433881308295,[(3,0x2a012c40aa080b102a8112c40a)]),(53163301110152,[(4,0xa4033102a808cc40a9024b102a2204c40a)]),(1808513108617,[(2,0x86053101a0842c406)])] [(0,[(30,0x0)])],
finish [] [(8,[])],
skip 7,
skip 7],
branch [finish [] [(785,[])],
finish [] [(8,[])],
skip 7,
skip 7],
branch [skip 784,
skip 784,
finish [] []],
branch [skip 7,
finish [] [],
finish [] []],
branch [skip 7,
skip 7,
finish [] []],
branch [skip 7,
skip 7,
skip 7],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 2 [42, 52, 2184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_of_tree 2 [42, 52, 2184] tree2184 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2120 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 479,
skip 479,
skip 3,
skip 3,
skip 15,
skip 15,
skip 479,
skip 3,
skip 7,
skip 7,
skip 7,
skip 3]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2120 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 2 [42, 52, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_of_tree 2 [42, 52, 2120] tree2120 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 3,
skip 3,
branch [skip 15,
skip 15,
skip 7,
skip 7],
skip 15,
skip 15,
branch [skip 7,
skip 7,
finish [] []],
branch [skip 7,
skip 7,
skip 7],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 2 [42, 52, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_of_tree 2 [42, 52, 2208] tree2208 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 3,
skip 3,
skip 3,
skip 15,
skip 15,
skip 15,
branch [skip 7,
skip 7,
skip 7],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 2 [42, 52, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_of_tree 2 [42, 52, 2240] tree2240 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
branch []]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 2 [42, 52, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_of_tree 2 [42, 52, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro m hm
  change m ∈ ([2184, 2120, 2208, 2240, 2688] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2184
  · exact verified2120
  · exact verified2208
  · exact verified2240
  · exact verified2688
