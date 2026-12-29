import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x5491824367327a087a632a136598397475a94885a67642101051230,
    color 0x35298764176735a249328561487a94714830598439a862106051320,
    color 0x174836723507821a2979502682968586094357a4891653541104320,
    color 0x68925478a612a59682447309135984430567a8347655a0121193620,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x13461689438a2506379427a139578a9392a76457846645201051230,
    color 0x0287354670950a54983a62731a83949531687016578381242a12540,
    color 0x5234773934865a8926456492a41a899675a031a3617681202017340,
    reject 1],
    branch [
    color 0x5693738a899814264269317a4087a265657a1945736a41024017320,
    color 0x71219383a448572934268a6940787657a39889317a5645021051320,
    color 0x9486257568a37560347a94385519847a29616239417341023012650,
    color 0x71916a823a327427346a629854892a546087a571894645301051320,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x4596891a620578387a92a03612786432a9486142539a91571302570,
    color 0x924097454350626845953718a5a879672a3931a2874781801631250,
    reject 1],
    branch [
    color 0x875931478332a79454a62126758986463580796a984641201051320,
    color 0x715213784346280938a46971a52697396a788a49736645201051320,
    color 0x362a1547a95913788a583294646a7695804a4783265841203062710,
    color 0x537820a3674a7985341681927465691538a02946a35a10142256370,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x2673a8691497352885a921a974692a714038a483765645106051320,
    color 0x62a48307a3057934195956287874937846a1712643a461502912350,
    color 0xa237678964539a94a5353741895856128079864a572481204012630,
    reject 1],
    branch [
    color 0x369818a2a756240849641367a4769375324a8957498871201031260,
    color 0x9478359523a19084346617235785a64065786a148798a2101672430,
    color 0x295484268967153a367327a84674417890567a16495a93102052130,
    color 0x1738a462639275a9875281629a588405937a5841a69650341104320,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x756436773891850492a6234a584a931986373a15628582105027140,
    color 0x436576982778065149835a77a2499a14856289a3521a21203013670,
    color 0x843509036a984574821970a36a97053761989a58723a81242213540,
    reject 1],
    branch [
    color 0x603851247324057548919a4764257659876a30a9685871321601320,
    color 0x981a67224672597538a391a46537465a90272691785644301051230,
    color 0x1929318a327a398549784a752864a5674039371a486645201051320,
    color 0x1028742a963a0778298712a26598845a3960739a816563641104320,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x0a7928364a3249235988124078916a5078464781569941532601530,
    color 0x42563704382629a434a91565789496308a52316a597681081521340,
    reject 1],
    branch [
    color 0x519286367a732048832947941a5486a52859a647968640131501230,
    color 0x392516973565430841a894a87156a978042a3983a728a2101742350,
    color 0x752682947a8104a3875a9016446752098345a743978a63521109320,
    color 0x375962a4398371682151548a759842a9175430437567a0126609320,
    color 0x7a9273622573a94583a14a689936848624907594867641501051230,
    color 0x714938a856a63904693529401285a72808654764975052131271630,
    color 0x843927a754354a5916352687aa675836180974a3861481202012350,
    color 0x9435676a623845874a96193723a58945279038873a5781201021460,
    branch [
    ]],
    branch [
    reject 1,
    color 0x91a13728262634074958a7a965274a569874748a391645301051320,
    color 0xa7146253a7854a79436493805958a628137663295173810246021a0,
    color 0x27143278949653869a2680125942875198741386549640376501320,
    color 0x93879627a582437532a16a094396a72a60872718965641581051230,
    color 0x374962159a075874631213a688a9748609a7a5286396a1502842510,
    color 0x62593642937408786454318524a756752a965196327281801071940,
    color 0x5927a6915328676a4524623072498a7549813871549a81083301520],
    branch [
    reject 1,
    reject 1,
    color 0x3856197a79524801a38961a34a4974538a924265378871206026510,
    color 0x1a83295756538a682794671952a78970463a7496318560421104320,
    color 0x7218993225673a3564769428a7a4438a60958a37691641501051320,
    color 0x583940a695a521644a687a372917586870546193a75791203413620,
    color 0x67335046a790645497828695158a9435a8274281973781201123460,
    color 0x3238576464570387a656a13924787596a24851948a7481201021530,
    color 0x38954697a5710374935a256413a8428679a33681429941201026750],
    branch [
    reject 1,
    reject 1,
    reject 1,
    color 0x342916a518a3565376357845a984789421608264a79a90123702150,
    color 0xa8613915345a686575397045284972a0913889423769301267a2150,
    color 0xa43427875695210339861738a765a4896a7469a5472581202016930,
    color 0xa7573062942047498968251537899483a6574591683861201153420,
    color 0x32386714549876a4557a3198615a46579082745a826681203023410,
    branch [
    ]],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x321a87866a239536a97245856a7985349076a453981641701051320,
    color 0xa54938186993a77236a2164056957408564784a21594a1232701830,
    color 0x523a274667833984a4053972379a75890462a647951981081152630,
    color 0x472637813a9443256698127a29866547a8908764a53381053501420],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x4872936239280773a84619a452567a7346988a43957645101051320,
    color 0x6a56187a06799814549758a532944920a5637592631a71821402680,
    color 0x45873252a7907592a395418a73682608a317421786a981064614250],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [140, 4240]) :=
  from_hybrid_form_tree 1 4 [140, 4240] tree4240 (by decide +kernel)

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
    color 0x34617592a5315968aa942068387a9468704541958676a1232047130,
    color 0x5421738a9235269547869035879679230485315a274931461081260,
    color 0x7583346879789a64a3297058571494a6051859a6831a91202152670],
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
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [140, 4736]) :=
  from_hybrid_form_tree 1 4 [140, 4736] tree4736 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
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
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [140, 4864]) :=
  from_hybrid_form_tree 1 4 [140, 4864] tree4864 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 4 [140, 6148]) :=
  from_hybrid_form_tree 1 4 [140, 6148] tree6148 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [140, 6160]) :=
  from_hybrid_form_tree 1 4 [140, 6160] tree6160 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [4240, 4736, 4864, 6148, 6160])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 6160])).mp certify6160 ht
