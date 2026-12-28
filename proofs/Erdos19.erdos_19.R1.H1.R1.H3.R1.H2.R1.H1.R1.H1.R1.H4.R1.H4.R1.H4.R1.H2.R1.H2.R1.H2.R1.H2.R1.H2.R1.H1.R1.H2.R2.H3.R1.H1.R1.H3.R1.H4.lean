import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x3655284197678354497a17624950a986a186943a728842013032150,
    color 0x5a973124a384507667a8526598286a138025974962a873411102430,
    color 0x7039269812596a5754665873405731988a072646a898a2311103250,
    color 0x36295716875458064a783718a4939347643a9834915851022021670,
    color 0x73a1681a389407565934a56378a769136207954825a892411502430,
    color 0x8a696738127480955464a05297943182294a6576543752311103680,
    color 0x5239a81422a076a569894056787931a467a25867593674311103240,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    color 0x784296a193508686574560143762a3747a859147a89951022321860,
    color 0x5286a47853085669a344539017a12734873196479a6391022621850,
    reject 1],
    branch [
    reject 0,
    color 0x3546782157a69354469a818467a268791540a33879a820122031560,
    color 0x45803729198246836a77502469a5176937540874658863211105320,
    reject 3,
    color 0x361752066758943a42a9348a96598779481203a1783850125341260,
    color 0x18786235524a1970546064a892a69879630a5491a73a42341013720,
    color 0x63259417975034783560498726a619930765826a835582811102340,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x058467432a139a16789a5a630547762567980415879981322204130,
    color 0x630954921765a48248a6547a96281778053496537a8862311103520,
    color 0x5605234099a46743678789a06587516a728309489128712311a2350,
    color 0x26a149532a87263987a79a03855a638206579475846584911104230,
    reject 1],
    branch [
    reject 0,
    reject 0,
    color 0x906a849312458967456256705721947a308526a7589672311103840,
    reject 3,
    reject 3,
    color 0x4813372a97456982546a45676a1934923605a7975a3762011013240,
    color 0x54a31326840657685a487a69a2781376904a8554792872311102430,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x9584493712a36025a7983843a93a6187056784825975a2611104230,
    color 0x42367098a3058786493531697523149817456aa8547671022921830,
    color 0x7a4790457308565863926319625a84a632817919638891024421750,
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    color 0x53926a15380927465946a785a751944a27306884963670211143250,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x0a536154526432799a878692a0478a1640378587945872311105360,
    color 0x670a54912a66387115849a704572897804395683645891322204310,
    color 0x5a06232043756a698743a058487a616792480548596851321174230,
    color 0x580543215796a0a876a3089447a28376091485679a5891322265130,
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x3649715870237893605938466381958205679426587574211104230,
    color 0x71a8542633256a3687554839076a138956078497a26a72411014230,
    color 0x81853426273a90679a5560787a16820a97836463794a92411014320,
    color 0x4a8741875a29a269579305466971a49205678369a38563211103240,
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [52, 4162]) :=
  from_hybrid_form_tree 1 4 [52, 4162] tree4162 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x352615647194a27847326768504938a6a978544a913891201035260,
    color 0x259953128674217aa73926a84974a89678640134657610135058320,
    color 0x36954719a82128645a97243a0543756a8a147976839862106037120,
    color 0x3647562387a21694492767a38095845a9a583759a86851201013240,
    color 0x837a9417526159234a35996048681a743946a545367562101087320,
    color 0x36a85143574481765a9729603a43a6897158a227958892104023160,
    color 0xa47152439964a85a276739640591a8572586738591a863201013240,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x523584a2346630186743a9865aa6759270a91389753781242109460,
    branch [
    ],
    color 0x84621739862485479a6350a971962317736548a3498781202503410,
    reject 1],
    branch [
    reject 0,
    color 0x672987a1932a1538a5784164a7435658640739a2748430123069210,
    color 0x36451758a2428316a7978169049a47579a864326795862103035210,
    reject 3,
    color 0x7a423629308174a945a828974636455830679651a838a0121153240,
    color 0x352465787369452a8347a09451a796193a2446a1983862106107250,
    color 0x7692324a750613849a696547083564a8345747852a3580121197260,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x3487421659a903719513870568849a3a5847569a324761262204310,
    branch [
    ],
    color 0xa27463316694a84589785092474a537851969328516381203702140,
    reject 1],
    branch [
    reject 0,
    reject 0,
    color 0x582a74633519720a456196853a8791a34985219a483981062023470,
    reject 3,
    reject 3,
    color 0x7a659237418a0489456896a147312638067a6594a27891352203510,
    color 0x52a49486a17652a92852576898123a638075615a493873041013420,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x4253875124a1686983a63a59764a95756038a792638981024047210,
    color 0x0332584a2597a357a697451071945668097aa237189981623601250,
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    color 0x83a4286935167045669075a896837237198575912a4570142243160,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    color 0x3442a539451267839567a08395836a7698a4a267594681201014230,
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x214a998561325a726835607963854a6258a797a6584784301014230,
    color 0xa3738695192a70681a95607824518669843797256347a1452024310,
    color 0x42659563750168a29540763a793a487a43868324a69381021174250,
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [52, 4164]) :=
  from_hybrid_form_tree 1 4 [52, 4164] tree4164 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x3a6389150492a185a8249576a62795506874718463a961023734120,
    reject 15,
    color 0x7264939a5867a7864583025142634763589a8357419381021014720,
    reject 1],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x5143967aa65445662307983964824957830a9832574a80121213560,
    color 0x4848519207632195a5a783492637955608747a14586971032264130,
    reject 15,
    color 0x752893179a644678a9456336548196083527621a957571021308240,
    color 0x692a734543169848503672751398476958a26748159581021207430],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x659876912a843045643089a773a125a758648162795571032241630,
    reject 15,
    color 0xa9287503582645643875a03641978426379a73a91469a1021143250,
    color 0x527306786904a86379a852a275918450973654138a6061421315420],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [52, 4256]) :=
  from_hybrid_form_tree 1 4 [52, 4256] tree4256 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    color 0x8a4292961853a6597635908a5936a77685048a17624752341014230,
    reject 15,
    color 0x52699785707a6859437026293164632054985642138081481132570],
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [52, 4736]) :=
  from_hybrid_form_tree 1 4 [52, 4736] tree4736 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [52, 6208]) :=
  from_hybrid_form_tree 1 4 [52, 6208] tree6208 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52] [4162, 4164, 4256, 4736, 6208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 6208])).mp certify6208 ht
