import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    reject 1,
    branch [
    color 0x82a497834a95a31636487786905654753892639257a561201102340,
    color 0x3534784657962a68392820419579a374685a96a5873a81201104620,
    color 0xa9874258a361973971456743a086542865a9715a982951203302140,
    color 0x3a07596287564369537a648209146a2750837839415351291182760],
    branch [
    color 0x485239398a7605863a1756089657843a4971792163a461202172350,
    color 0x58a2368764a07526953a1962857a497418a59158437891032201360,
    color 0x469a832592638a3a46958347163754754086589261a481021105230],
    branch [
    color 0x358476765292041a7989a236448953743865563a478381201105720,
    color 0x62459a39a70862416834601756793a83297aa837549741204183260,
    color 0x363168a9657a915737451280aa974874a3699845623582105204610,
    branch [
    ]],
    branch [
    color 0x62a54148963780519625807636a594a8254993a751474123103a260,
    color 0x58364aa44109a97269205178358973365784872936a491202385610,
    color 0x452676523749579849214a38648a967652306913857a81081301540],
    branch [
    color 0x43460758a752166a584765903564a323947839a27848a1201139250,
    color 0x83a209956758894674726810367a3445791a7421635561302142980,
    color 0x457972825a045972a9368a5717a4366289402365914481031163270],
    branch [
    color 0x8341957a4938a6619745768035a497645289a9583148a1201605270,
    color 0x793856036758894a142569a039357484196778269316a1202142850,
    color 0x67288695a3045293aa135706874a9885a7698716924643121051230],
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
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [140, 4612]) :=
  from_hybrid_form_tree 1 4 [140, 4612] tree4612 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [4612])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 4612])).mp certify4612 ht
