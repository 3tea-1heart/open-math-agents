import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideGapCombined0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2308] [2576, 4176, 4288, 4368, 4640, 4864, 6272])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2308] [2624, 4162, 4240, 4360, 4610, 4616])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2308] [2688, 4164, 4226, 4354, 4416, 4672, 4736, 6160, 6656])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2308] [4114, 4116, 4132, 4144, 4168, 4256, 4384, 4612, 4624, 6208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [2308])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 2308] ([2576, 4176, 4288, 4368, 4640, 4864, 6272] ++ [2624, 4162, 4240, 4360, 4610, 4616] ++ [2688, 4164, 4226, 4354, 4416, 4672, 4736, 6160, 6656] ++ [4114, 4116, 4132, 4144, 4168, 4256, 4384, 4612, 4624, 6208])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] ([2576, 4176, 4288, 4368, 4640, 4864, 6272] ++ [2624, 4162, 4240, 4360, 4610, 4616] ++ [2688, 4164, 4226, 4354, 4416, 4672, 4736, 6160, 6656] ++ [4114, 4116, 4132, 4144, 4168, 4256, 4384, 4612, 4624, 6208]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [2576, 4176, 4288, 4368, 4640, 4864, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [2624, 4162, 4240, 4360, 4610, 4616])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [2688, 4164, 4226, 4354, 4416, 4672, 4736, 6160, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [4114, 4116, 4132, 4144, 4168, 4256, 4384, 4612, 4624, 6208])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 2308] ([2576, 4176, 4288, 4368, 4640, 4864, 6272] ++ [2624, 4162, 4240, 4360, 4610, 4616] ++ [2688, 4164, 4226, 4354, 4416, 4672, 4736, 6160, 6656] ++ [4114, 4116, 4132, 4144, 4168, 4256, 4384, 4612, 4624, 6208])
    [0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 2308])).mp certified ht

end E19OutsideGapCombined0

namespace E19OutsideGapCombined1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2576_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa9048136a983627369565704648a95047282574a2915231701360,
    color 0xa5614234a90567468a50368982a74709378492319821751302560,
    color 0x40614985a77a56846339240aa72846097915a2362652131301540,
    color 0xa584810623342997a470562a59794a05873958a46411231078320,
    color 0x473218a742760569a88a0957956740958268a9646812131053270,
    color 0x452945a5867a48741330879669a78682a71962351602131305240,
    color 0x4739586547460586a9032894694a9581781273562612132013540,
    color 0x79543185790833285a076168a940567481a76254a821321406530,
    color 0x40524a856709468357327a6197431867540926a4a613912102530,
    color 0x35a1798630657941859386732a468593042869318921721042570,
    color 0xa859a8496402524760438a34756069a8525168397811232309140,
    color 0x412589524a78a64967a843a95619576107683a293603123015240,
    color 0x46879589324577256a3486099a6380876455a297a713121041230,
    color 0x54a7234578051915a80a493263a7086452368a976a12132907810,
    color 0x524526348957083149673a79684a7385118795623701962012540,
    color 0x93476579370525a4608a4726541047a39a1836928a18128206350,
    color 0x9358978636487269247095a94270578466184a534712131053820,
    color 0x943757594a0232a9615086748579408a5392a8936a11242308170,
    color 0x7523a3a8708654a379a9167587694698062581349611252042370,
    color 0x3205457434798a3879962a04935879a13182a6377a61562012850,
    color 0x8425769285034645a0619371698089a743958a179417213302560,
    color 0x6145898430557a9632a0987893a0678458951a47a923121071430,
    color 0x4a279593504847535087a1951a61648a962a48737601232312450,
    color 0x42a35645790649581869479784a895610a5127837601232312540,
    color 0x3a5682549903a7a693082754892746038594a8764612141501320,
    color 0x4219a95746743845723a68097865a9867a1826955602131301240,
    color 0x420a9956486505834a726849a79a5816069582a33613123012540,
    color 0x9731454634890852670953a867207564814952766723121081430,
    color 0x623658a5407419a797865258629798640a3172844812313093150,
    color 0x4519a59206795348860a52a78593864a961482a37603121231450,
    color 0x12785a630a796a23059281a758660857a78314965642431104320,
    color 0x0427668705361a87a514893859659714082145939514232302760]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3136 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 3136] treecertify2576_3136 (by decide +kernel)

private def treecertify2576_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x903284a946751883672567045289a7602589a5636514231109340,
    color 0xa510632439278087a49a97657182485a394678516443216051320,
    color 0xa9836427478a13a378038954752a9450757194626411626052130,
    color 0x730298a3958a16a7597650851a750946862578344911232602310,
    color 0xa2936701543877a49659240385a4648695a75a866413812052130,
    color 0x4796453451687298a58a7026a53298719162984356021360134a0,
    color 0x638027437849097a467189a5456a915802a958345a15232012370,
    color 0x971a294228a093456817a22a84705347889731646453616051320,
    color 0x92069373784158752440a6937564a56901748725a413282106830,
    color 0x78a921329384a3a5684759492a715704857984616401636051320,
    color 0x397078a5a391856421a04342197643078a8257698916525032610,
    color 0x4625a365749785648409a3a28461598a691a78323603127012540,
    color 0x85248044a139679658960a73329a56870457a582a513121072430,
    color 0x564580314a576937687809344a8a12056876a5923622137012540,
    color 0x7329a48894327a276382049a67505468757189a66416531051320,
    color 0xa73a4528469503560298142816a95837a69a83754911724072310,
    color 0x412786754a98a524395026a639898461775963185602135013420,
    color 0x327560895340a4758381a97669742a63820837655614215021340,
    color 0x213a77486092598342496a375789a64a8a2619756403151501230,
    color 0xa39246758190a79a634a7065654056719275a9318514232012340,
    color 0x365787a2519062a89a40378362a480736a9461850614215534120,
    color 0x42a5496542818a623071957639a89764a67534185603215103420,
    color 0x7906a367280539474839a6a437525748081624976412516051230,
    color 0x39a785872342436a8193074368a057684a8472966416521051230,
    color 0x392a35805827664a938657927946aa763507894a4612141501320,
    color 0x7318a248397259487a576803a3946642961239a44806151501270,
    color 0x537949a8415a0a89350a823676965871917258644623124012530,
    color 0x5a38702294867769a4480297125495a878a491356413616051320,
    color 0x432978a957041456a064837813a0a867562987315813212602940,
    color 0x4516897594a8a43228a675a765374386061a78233603121201450,
    color 0x4259a3576908947564832aa6928580a67158a6497602131341520,
    color 0x765239468a0351780847394a5878479a121a9645a713262012630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3200 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 3200] treecertify2576_3200 (by decide +kernel)

private def treecertify2576_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3987a182a340923468a5790675445a286407387935a571251601320, (packedPaletteRows 6 0x26a0134089a023c820a140d024)) [(0x809a2194583963752326a7576045786a760498a5498671231401320, (packedPaletteRows 5 0x9880a94054810a2113048)), (0x83a024597836597a4578315760446981704368269a8a61212102350, (packedPaletteRows 4 0x3e004e201a280b0a0))] [exclude, color 0x3587a1397484659a879620567469a823458a64584502121201370, exclude, exclude, color 0x47365836a25497918646058312596854179974833702123012460, exclude, color 0x50844024676a38197a5a7059895a7756048296a49631321182430, exclude, exclude, exclude, color 0xa5809687a17240363a9240953197a608547652484921312751630, exclude, exclude, color 0x59a186347825393826a04765a78946570484982a4701321651230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4114 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4114] treecertify2576_4114 (by decide +kernel)

private def treecertify2576_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a4253486931567a0479855748692a641893786923a670127012340, (packedPaletteRows 9 0x15c008c4055202a840b30058842c40860903042)) [(0x37585842635a41630143799678a6a2976a98927a854470124012530, (packedPaletteRows 5 0x1584089044c809624150c0)), (0x57423584629831a701964339a67a8369a748965a824670125015230, (packedPaletteRows 6 0x23080f4807a043d00925005220))] [exclude, exclude, color 0x57493566351384a041a9724863a9287a7966875a6720124012530, color 0x5648459634132a70176738497a389968a982a7653720125015240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4116 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4116] treecertify2576_4116 (by decide +kernel)

private def treecertify2576_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x32489a7a6590512477a585680347356a9687684329a471124016250, (packedPaletteRows 5 0x788089040450262213108)) [(0x3547a3906a2251847768598046a8957a640742a6893671123013250, (packedPaletteRows 4 0x5a802d041e4053090)), (0x564a793062943a865754a23580915687149a982a416378123012450, (packedPaletteRows 4 0x798054821e220f102))] [color 0x49356408a74756298a96307284769841706a83590612153213540, color 0x45320847528643599764a670857a9a5098163a726713126012340, color 0x68394a7246854267269a539871a59758a39485175701123013260, color 0x5738453645341960629792a8746a4828756967a3a721123018540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x574618659305a2694883076a2a4988a741935a424703121231560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4132 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4132] treecertify2576_4132 (by decide +kernel)

private def treecertify2576_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x641329873a1a9701864350765589460364788276934941252502310, (packedPaletteRows 8 0x7c405610129015240a8a054122a0895042)) [(0x83a028aa548912643697256704975860574857316a4761231105320, (packedPaletteRows 7 0x4e1012411314028844c30260893042)), (0x42a031a8135674189739457607946a9063a8a692754561252802310, (packedPaletteRows 4 0x8c403c820e2051082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4144 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4144] treecertify2576_4144 (by decide +kernel)

private def treecertify2576_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa298732471356409341689a80355894705789475962641612052130, (packedPaletteRows 4 0x2e0056201e240f110)) [(0x528874906133a509a713839a475936844578906a278641212052130, (packedPaletteRows 3 0x24811e21150a0)), (0x92540378613a85493419757a036a9687769084a8249641212052130, (packedPaletteRows 3 0x4620124111090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4162 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4162] treecertify2576_4162 (by decide +kernel)

private def treecertify2576_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4132693756a6a789926a8587034a78544579859421a370123015260, (packedPaletteRows 6 0x1310034201a0434441a210f082)) [(0x413537665a864a8786952750924a27499418982a413270123013650, (packedPaletteRows 5 0x340839802c8226204d082)), (0x4a393847526675945927884602a257a118651635987670123013940, (packedPaletteRows 4 0xae0055202a8047110))] [exclude, color 0x58326546734690814a35a9569258a1698a9872144703124012350, color 0x4936a73647512485898a506776a8985a912965735720123013240, exclude, exclude, exclude, color 0x62759a89635123787a7085649367aa839a5962833810121409270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4164 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4164] treecertify2576_4164 (by decide +kernel)

private def treecertify2576_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x374a03585696948715764627038a694180952834a19975123012460, (packedPaletteRows 8 0x8c403d011e8055300a91054810a4045082)) [(0x3846038a5726294095a6876a954a5959381021453a8471124013260, (packedPaletteRows 4 0x8e0056201a500f110)), (0x3247a79056a658026925883674a8644a59109138475571123013260, (packedPaletteRows 5 0x5402791024812a2053082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4168 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4168] treecertify2576_4168 (by decide +kernel)

private def treecertify2576_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a4578626375634815a947a93692374189769245a18870125012430, (packedPaletteRows 5 0x15c00aa04550126404f102)) [(0x324549a65716a3798673a5681a8651938257714835a170214024360, (packedPaletteRows 4 0x2a1015020a8053204)), (0x364473926585a283185a776a3a13568971655264978970124014230, (packedPaletteRows 3 0x54821e21050a0))] [color 0x423a784658561375196345986a79887392696a239710214024150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a998036754193a578412643268608547724a9655110321642930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4176 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4176] treecertify2576_4176 (by decide +kernel)

private def treecertify2576_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x24aa362574691873931a60249587859a85704696547571312082130, (packedPaletteRows 7 0x27001b080940899105481022207108)) [(0x415384a638a32460692570695747a539579138867539721240182a0, (packedPaletteRows 6 0x2b08034201a043c82022211108)), (0x458a7963600a3429273853408198a93760854725a86971212146530, (packedPaletteRows 5 0xbc005a803cc02a4415204))] [exclude, exclude, color 0x513a5464534978068367085a8296a083619a63144772127012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4226 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4226] treecertify2576_4226 (by decide +kernel)

private def treecertify2576_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4a52378627136495785a435865196784601769348a2970123012450, (packedPaletteRows 5 0x15c00aa0455010a4107120)) [(0x413256862795a473683a45389376918490177954862a70125012430, (packedPaletteRows 4 0x9c200d008a410b120)), (0x345a8396142487057a658946317569628a97961a735570213021840, (packedPaletteRows 5 0x94204a0454821e2411102))] [exclude, color 0x528347a39495287968a2926775a7140588a694356410136051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4240 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4240] treecertify2576_4240 (by decide +kernel)

private def treecertify2576_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x758302736a96143836487a4054a187645a792986751a41212052630, (packedPaletteRows 6 0x1780138405a044c900e4113140)) [(0x2675a846378a19309a20298643467595846a7a16425491312057130, (packedPaletteRows 3 0x4610022215108)), (0x315693a684042567a958975a676849a478105728a14472123013260, (packedPaletteRows 3 0xd02022813102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4256 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4256] treecertify2576_4256 (by decide +kernel)

private def treecertify2576_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x364a534625583915769270a48896717186399a28376470124012350, (packedPaletteRows 7 0x54c02a4415208a9024c8096220b108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4288 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4288] treecertify2576_4288 (by decide +kernel)

private def treecertify2576_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa6924807234615383a659730a9858972857046745a2951121067430, (packedPaletteRows 3 0x26101a8105220)) [(0x5347988625237650912a30839a7a63711a98655a796674124014230, (packedPaletteRows 2 0x23100f204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4354 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4354] treecertify2576_4354 (by decide +kernel)

private def treecertify2576_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x41368906288593747a5492563087a6964a17a425719573125012430, (packedPaletteRows 3 0x46101a440d202)) [(0x314274065865a30276589483792968a397108279316975124014a50, (packedPaletteRows 1 0x15204)), (0x3247940658957362685a946870316a13987a8a27319a75124014250, (packedPaletteRows 2 0x270805420))] [exclude, exclude, exclude, color 0x51395348964872564a4035277358a4936a6812399706121201850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4360 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4360] treecertify2576_4360 (by decide +kernel)

private def treecertify2576_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x51746a86279236402439a59a8a92877895643a51486640131051320, (packedPaletteRows 4 0x8c404e10225009208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4368 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4368] treecertify2576_4368 (by decide +kernel)

private def treecertify2576_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x32579696126483704a50348a75a981a78965864a752471124032610, (packedPaletteRows 3 0x4e200a810b208)) [(0x574493261583506aa89907326689a106a938a365874371124204510, (packedPaletteRows 4 0x8c203d201e810f404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4384 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4384] treecertify2576_4384 (by decide +kernel)

private def treecertify2576_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3547a49628592a81a95638074a736116987a2863749470124016250, (packedPaletteRows 3 0x1e2016820b408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4416 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4416]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4416] treecertify2576_4416 (by decide +kernel)

private def treecertify2576_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x325864761954389aa765304a86969a379a502787523471214021560 (packedPaletteRows 1 0x5408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4610 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4610] treecertify2576_4610 (by decide +kernel)

private def treecertify2576_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x41358376a8350642897a52569a4a4597793896a1387670121201350 (packedPaletteRows 1 0x9880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4612 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4612] treecertify2576_4612 (by decide +kernel)

private def treecertify2576_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6384290a57859a037a369947861654a781402168475541232012390 (packedPaletteRows 2 0x1b1007402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4616 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4616] treecertify2576_4616 (by decide +kernel)

private def treecertify2576_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x364079465a8514a086773496aa26592987509a73125571213023160 (packedPaletteRows 1 0x11840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4640 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4640] treecertify2576_4640 (by decide +kernel)

private def treecertify2576_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x387163a53695486a7527490382948a508746415a962940121271530 (packedPaletteRows 3 0x47002b1011402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4672 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4672]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4672] treecertify2576_4672 (by decide +kernel)

private def treecertify2576_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4936296415670a87431a08345753495863972a57981370212152640 (packedPaletteRows 2 0x278013410)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4736 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4736] treecertify2576_4736 (by decide +kernel)

private def treecertify2576_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x413a2683650a978763a7650499547239784aa451932570121241360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4864 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 4864]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 4864] treecertify2576_4864 (by decide +kernel)

private def treecertify2576_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa72409326869a0855362979a0288246198a41575436081137517320 (packedPaletteRows 2 0x2b100d840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5122 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5122] treecertify2576_5122 (by decide +kernel)

private def treecertify2576_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x458619963423605738a727430a9a95487948176a542570121281630 (packedPaletteRows 1 0x13880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5124 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5124] treecertify2576_5124 (by decide +kernel)

private def treecertify2576_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3567680624249705935a8573a82a53489a608a21369a71127091650 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5128 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5128] treecertify2576_5128 (by decide +kernel)

private def treecertify2576_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35514a768024690363472348a8a795976a854186a72a70121251630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5136 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5136] treecertify2576_5136 (by decide +kernel)

private def treecertify2576_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5a824776319780655344059163598a09a478624983aa81212602750 (packedPaletteRows 1 0x13840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5152 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5152] treecertify2576_5152 (by decide +kernel)

private def treecertify2576_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x354138867349727864a2a5469947a559a830a156937670121201340 (packedPaletteRows 1 0x11880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5184 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5184] treecertify2576_5184 (by decide +kernel)

private def treecertify2576_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x456198652360a7789523709469a7685349a8a137852870121231560 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5248 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5248] treecertify2576_5248 (by decide +kernel)

private def treecertify2576_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4553768923a6509648387a542a48976379a019a6283370121241650 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5376 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 5376] treecertify2576_5376 (by decide +kernel)

private def treecertify2576_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x84a297053463493195747a8069a8656518a972586a1561232012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6208 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 6208] treecertify2576_6208 (by decide +kernel)

private def treecertify2576_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4530a79614285067248768a9583a27a8461091564a3562135013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6272 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 6272] treecertify2576_6272 (by decide +kernel)

private def treecertify2576_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4276354a04a9188975175a963681979685a0a254738561232302410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_7168 : Classical.choose (branch_form_goal 1 3 [140, 2308, 2576, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 2308, 2576, 7168] treecertify2576_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 1 4 [140, 2308, 2576]) := by
  apply from_cover_form_goal 1 3 [140, 2308, 2576] [3136, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6208, 6272, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 2308, 2576] [3136, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6208, 6272, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 3136])).mp certify2576_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 3200])).mp certify2576_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4114])).mp certify2576_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4116])).mp certify2576_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4132])).mp certify2576_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4144])).mp certify2576_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4162])).mp certify2576_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4164])).mp certify2576_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4168])).mp certify2576_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4176])).mp certify2576_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4226])).mp certify2576_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4240])).mp certify2576_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4256])).mp certify2576_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4288])).mp certify2576_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4354])).mp certify2576_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4360])).mp certify2576_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4368])).mp certify2576_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4384])).mp certify2576_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4416])).mp certify2576_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4610])).mp certify2576_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4612])).mp certify2576_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4616])).mp certify2576_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4640])).mp certify2576_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4672])).mp certify2576_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4736])).mp certify2576_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 4864])).mp certify2576_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5122])).mp certify2576_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5124])).mp certify2576_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5128])).mp certify2576_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5136])).mp certify2576_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5152])).mp certify2576_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5184])).mp certify2576_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5248])).mp certify2576_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 5376])).mp certify2576_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 6208])).mp certify2576_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 6272])).mp certify2576_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2308, 2576, 7168])).mp certify2576_7168 ht

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x93684a058a929635582977412367138a6507482a7892a1012761530, (packedPaletteRows 5 0x7c004d001d082a2409108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327568039a4a3795897542a366985175064896a2781a81012162730, (packedPaletteRows 4 0x2e002c80922109102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x94a82977306463a537a688243151398765084785a19a72012142630 (packedPaletteRows 3 0x4e2012810b404),
    branch [
    color 0x35874a691462538462932a967578a70648395a788a12015301420,
    color 0x8735a792149263856a83758902417904a18947566432416051320,
    color 0xa943a56782168343655279a479a51697825a89713914023012640,
    color 0x4a3a706896327928a58924a316480754625964816213012491730,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x538aa37669084712589057a629506174838762146814223403150,
    color 0x841429787935a9278383265a6a47068545a974214a13021501730,
    reject 1],
    share 0x425913aa36067354a759187233864970584659287a4671021492530 (packedPaletteRows 3 0x46200a8113204),
    share 0x354698a6592829417152a2637892a465408765357648a1013703120 (packedPaletteRows 1 0x15408),
    share 0x43236a585766498356a917024939173a57467912a58a90112802530 (packedPaletteRows 2 0xb8009880),
    share 0xa2976724650341599163883497aa4680574676981a25430128a2130 (packedPaletteRows 2 0xb8003420),
    share 0xa9342a989718463518662a4354576a6057485627a19753012802130 (packedPaletteRows 2 0x268113404),
    share 0xa84929083713499a635362a483587a6058477248a69451012762130 (packedPaletteRows 1 0xb408),
    share 0x37a42a5309524786359816342195836078452417869429012861730 (packedPaletteRows 3 0x3f0017100f420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x239857543614a84a639459627a984737a9515627a38671026012340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4176]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4176] tree4176 (by decide +kernel)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6a13a47872358092683258139a77395686574094a26571421061430, (packedPaletteRows 3 0x55082a8115404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4688a97674205a71349a73068925640497a59a15234592113208160, (packedPaletteRows 5 0xd4203a081c88224091202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x21564839718a06a9826349a2773a94805746467a891970312241830 (packedPaletteRows 5 0xbc006d000d021a410b204),
    shareMany (0x395147572663284736218095a4836976a4838a93174582015041720, (packedPaletteRows 5 0x13c009a025500864115204)) [(0x3a41567792623476a5234a18975a89689a509183657482014051620, (packedPaletteRows 5 0x15c008a025500864111202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4a9892736525382763857840291732a181975a45763351064014620 (packedPaletteRows 2 0x2b8015420),
    share 0x389752863a801a713682a740935a453657466a94158940412672130 (packedPaletteRows 3 0x1604068411408),
    share 0x274a6326979258963584518923a8a68567403a97146531013041720 (packedPaletteRows 3 0x3f001e8415402),
    share 0x4823a758a95348367959436017964a50864765a2498962112102530 (packedPaletteRows 3 0x4508228101404),
    share 0x485a7948459a633576703a214269845107683286a59931023712540 (packedPaletteRows 1 0xd810),
    share 0x816349787a5093a7542893a16a96546578407218465542312062730 (packedPaletteRows 2 0x68403408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3423065657524aa7842897a055a69171a6944913876671923013250 (packedPaletteRows 0 0x0),
    share 0x93a4368a524687294341705864567976915a6a58279571023013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4288]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4288] tree4288 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x352a989607218054432685732918a926715a9847536a91043617420 (packedPaletteRows 3 0x362016840b408),
    share 0xa86849921439256045a735318a6573a4a7891962784642016051230 (packedPaletteRows 3 0x56200f080f408),
    share 0x531796a623826a709a84787195258478496a149a836642031051320 (packedPaletteRows 3 0x56200e8409402),
    share 0x2a8994946347086a3756127546478957016872658398a1032512340 (packedPaletteRows 3 0x55022a8095402),
    share 0x9352898a648a61193a747a396a47536087455267941470212102830 (packedPaletteRows 1 0x7c00),
    share 0x5468a927a3824025638731a6991a858279a51956478643016051230 (packedPaletteRows 4 0xac202508128109404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x679aa835920597a3176813a64257344208977861432831561402950 (packedPaletteRows 0 0x0),
    share 0x0265796886a14339714480a7694a65754089a128793471232302160 (packedPaletteRows 0 0x0),
    share 0xa47645938329577349265a8419874a3150892683a17571026016240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4368]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4368] tree4368 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa692303814539aa6943928765645a8856740527461a940112852130 (packedPaletteRows 0 0x0),
    share 0x6759374a3a91285830283674a8a645768045524a679481212056130 (packedPaletteRows 1 0x7840),
    share 0x5a946283a376914658762a04379a582380754178a59340114572160 (packedPaletteRows 2 0x1b1011810),
    share 0x585713672404689aa5330a859496878093763416927931221701250 (packedPaletteRows 0 0x0),
    share 0x0868944379106545857382649365a99a3760657318aa52112203140 (packedPaletteRows 0 0x0),
    share 0x06878a4354192635a632497084a23887036a39641a59a2115507120 (packedPaletteRows 0 0x0),
    share 0x763979460a2381645520a7341481a98706a93942a58941252507610 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4640]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4640] tree4640 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9461258483657aa5786035792539a23780947a16948471021231650 (packedPaletteRows 0 0x0),
    share 0x7366958307368a4976452a081a9584349a574281a59571021142360 (packedPaletteRows 0 0x0),
    share 0x89a13228a540a29670547a863974834517895687491641326051230 (packedPaletteRows 0 0x0),
    share 0x5876a3a45698834652301597a54a326980744691238371021241650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4864]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4864] tree4864 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 4 [140, 2308, 6272]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 6272] tree6272 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [2576, 4176, 4288, 4368, 4640, 4864, 6272])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4176])).mp certify4176 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 6272])).mp certify6272 ht

end E19OutsideGapCombined1

namespace E19OutsideGapCombined2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    branch [
    color 0x83706a41259097643695387a5197aa82450a42766412316051230,
    color 0x9841953a056861789308457a57234a094a4926317422171302650,
    color 0x537459a686079865041a79526758aa298984a3262612134014350,
    color 0x532816940678534a649a057859aa984724a723986412136052310,
    color 0x825a439665769a2446879a0137864054873a97827413212103560,
    color 0x4a965458873835261546092779a85679a31297682602134014350,
    color 0x608a26396584751a283197069a45a0784953864a7a11232403510,
    color 0x45612478085975635a0798a475909a714869a4122631232304150,
    color 0x47956360547215843980a5278a7166048a1982a6a813172203450,
    color 0x41638a82a967625959743aa53689750818247a565603124014230,
    color 0x8506a3620579723978456aa8493419a5076514929613172204130,
    color 0x457386a478a496251849a7679a1a9362092157361603215025340,
    color 0xa433a27089a675838629543179245568740a48679415121062a30,
    color 0x645860393a43782929a108756457590a6a2796848a11232056310,
    color 0x49257733a9051628548629875a66895711346987a602134014320,
    color 0x3549807a7484569712046378963236078863259a6912151032540,
    color 0x321974839519639743208aa84367a648585241a66406512052130,
    color 0x409473575695948a6a132407829342308696a238a917251801570,
    color 0x4957865786a1579335a9470286a291286a4219382602134304150,
    color 0x32059a786a3435799518307aa6967408278a41565614215021430,
    color 0x4819a653a542597356497aa48695260819712a637601237301240,
    color 0xa58956a06472a4347625197a369917580249738a4718232013860,
    color 0x5a39807697431a4a29735668a54134890957a1388726127042160,
    color 0x87943a38232a6851a93704984a60587962167a986416521051230,
    color 0x36980475678a72162549a0388342979a036359a70612145534120,
    color 0x28982450768567a17a403958396744936a5916326413152a02170,
    color 0x56752978490239a504a13856587a9468747861293612313041250,
    color 0x620653658709438aa42836819341a7950428a761a875142012530,
    color 0x804833a70a445669421783a28935a6970239785a9315121702540,
    color 0x14a8986679273a356014a8793582a896764a72195603241104230,
    color 0x52607375aa6374762409818a93661508a15826434a93142012590,
    color 0x940a536816056a7873254973849a8951062197a82514232013640],
    shareMany (0x354a2869823037a6981776035848a79470462975a49461251105230, (packedPaletteRows 6 0x27100b408994054882a408d0a0)) [(0x2a45926873a07866821980935473684a79024a54a29461351105230, (packedPaletteRows 6 0x2b801542059043c8126210d024)), (0x30472a45823631787a9675869a396584a8902496748461251105230, (packedPaletteRows 4 0x79043c8126090d044))] [exclude, exclude, exclude, exclude, color 0x7814a415a036352974790356593746057482759a0a21821681230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3842463762957a0137855947386a1653586a6a59821970124014230, (packedPaletteRows 6 0x2380114082910548212204f082)) [(0x473359a258692308526961974a36458764511a84765a70123014290, (packedPaletteRows 4 0x7a101c808a1053048)), (0x91843958a32058676a146034579529a4a893a462931642171702850, (packedPaletteRows 4 0x38843c28221055042))] [exclude, exclude, exclude, exclude, color 0x543795867a06365a9413759889437a68768914521720121204630, exclude, exclude, color 0x543659046779432a86a502811827a1804a7389242739125015360, color 0x7a44169a7238593a696540a868924589432794511802131052360, exclude, exclude, exclude, exclude, color 0x49273754508671a6968941731a7344698a6598326920152302510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435a045268962a496875314708a9683773097a29356871125013240, (packedPaletteRows 5 0x15280a9043c809a2813048)) [(0x425598aa6987a40426303165497634786738879326a371125015240, (packedPaletteRows 6 0x2b10054405901044426210f0c0)), (0x5a42359768a8260978503157946678a964a8936427a471123013250, (packedPaletteRows 4 0xae001cc0022211042))] [exclude, exclude, color 0x473268a352445aa739615978a93485873569782a8701126016240, color 0x5833a59647420812831465703a9a6479a68786a96727125015230, color 0x4539a45698729a82355146376a785760826a74893701123016250, exclude, color 0x6a4289752397303a5903147658897a665895682a5741124014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x526708983129764467a75340a39a15a340594a53726641126053210, (packedPaletteRows 7 0x462022500f20879024430221053042)) [(0x23648969a170713a84682a745541a8a854907532869641932052310, (packedPaletteRows 4 0x49010450021815044)), (0x582206737149420758265349a73918a987404a69857641136053210, (packedPaletteRows 4 0x8e0014810a4047082))] [exclude, exclude, color 0x4315847956056776989a452089a7081366913a870621324214350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37552839a41076617480738625a826544a08596a974a81213903120, (packedPaletteRows 7 0x4e201e810f404594024810a24130a0)) [(0x83657239a180676819549a0825729a540798a657a63a71213403120, (packedPaletteRows 7 0x1f0013020d220590224441e2109090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3954548a67323928765146570a97a6983a18819a263670124014250, (packedPaletteRows 7 0x4f002b100522049012c422a1411082)) [(0x5a474562638739329858314705a6839a6a79195a726970124014280, (packedPaletteRows 6 0x2b8011810aa4014a01e4109102)), (0x54398762657259798a3a48530611639a1a676a24839370124014250, (packedPaletteRows 4 0xac0844420a1415090))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x613964452359a7a854a68029845a79857a8259312730126016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a0a51694a067896714819235a8497658409238547241232703610, (packedPaletteRows 6 0x1b101122048885440a2140d082)) [(0x5246053163a1978a1797385a046946a7802996784a2473215025130, (packedPaletteRows 4 0x69024c80a21403082)), (0x42315a8761949086a74057438a9964a837269576312673215025140, (packedPaletteRows 3 0x2cc0064401110))] [exclude, color 0x4231546693a988153a587a69697a5806297a81546703214024130, exclude, exclude, exclude, color 0x30599456a38676a4841032a7385a46035675a8394712129205610, exclude, exclude, exclude, exclude, color 0x5433646897585a949408a1627982a5067a2659836701213123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x594273a3780045a68596290438a79605684767412a84a1321162530, (packedPaletteRows 7 0x4f0026809340229043c482221150a0)) [(0x4237675854998a3a492653478a183798a351162a359570126016240, (packedPaletteRows 6 0x23100d30079103c811e4051082)), (0x427386068399757165a584a299a834507846a429761190121542730, (packedPaletteRows 6 0x1b100540839105480a22411102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa97782664506a95a23824315a8931a9565874089427451312071630, (packedPaletteRows 7 0x4f000b021340479103c82022811108)) [(0x513a7596436708968453427609a4a28308543194358872127012560, (packedPaletteRows 5 0x34201a0454c02a408f120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31467a963425384925a58a473a738496708182567a9570125016240, (packedPaletteRows 6 0x684034081a01348222404f120)) [(0x384969a62525085124357439a7a853136a98a638941470124016250, (packedPaletteRows 4 0x8e0045081e410d108)), (0x46325436757209856725189639a4851978a4a896437370123014250, (packedPaletteRows 4 0x6a0435010a4055102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x513478664502985a43479a058a6857897a619a23746672123013250, (packedPaletteRows 6 0x6810340239082482124081140)) [(0x7a220845369128593469750a83456757806386194526813120741a0, (packedPaletteRows 4 0xae0026042aa015408)), (0x4739063658584746515a28069a2579694017817942337212301a450, (packedPaletteRows 2 0x2a4115108))] [exclude, exclude, color 0x5a3379604724817649836514689680a9796237518702125513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49565876791aa3561832405797a83526387a14a9836370214024150, (packedPaletteRows 6 0x2780118109a044d011a4103202)) [(0x523367a697849623814580367a498371694a8a45279470125015230, (packedPaletteRows 3 0x4c481a210d102)), (0x5a3935a64729683728415036a7946316849727648a9470125015230, (packedPaletteRows 6 0x2b8011810aa0455010a4051110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a55678a96638791345237a5406129a408497148259793123012860, (packedPaletteRows 7 0x46202a8815420aa02148416410b204)) [(0x3258a706949603a7562641a875973698149a8082a73574125014260, (packedPaletteRows 2 0xa8811280)), (0x4952a96a45038716358a384026782a6557894117945783123012960, (packedPaletteRows 4 0x9e00362026840d280))] [exclude, exclude, exclude, color 0x5935a074571967896a237804a87642698a5a61598913213023170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x315568964782902347a048a527196aa793867a23869674125015340, (packedPaletteRows 4 0x3c400d0106804b202)) [(0x6184467295570a853743962a041a96037968a281637972151032540, (packedPaletteRows 2 0xf0215202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a78644a270386713a964907529a7518594a6529841933123012870, (packedPaletteRows 5 0x9880aa205500a2440d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a4673261703956984590a38798a528057a675489a2571124204130, (packedPaletteRows 5 0x15c00aa40348222408d202)) [(0x38407626159357a98456a9302793a6607a58a584927571124204130, (packedPaletteRows 4 0x8e004510228109210)), (0x30449a26176358739a56973287853a8a69509586a74571124204130, (packedPaletteRows 2 0x2b0201440))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4260a965834a136573a148209a98455078468721495987121502730, (packedPaletteRows 3 0x1e040a8115208)) [(0x32441957386aa76397890a231983546078451a28694890121542630, (packedPaletteRows 3 0x2e200a8115220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3249544697837aa7865056a8193619357a50428a347571218021460 (packedPaletteRows 2 0xa8405408),
    share 0x534a89169745729641523084a678a56978a571358a9670123203140 (packedPaletteRows 1 0x7500),
    share 0x3246a3569785907654a0534817985aa79682916784a471214021650 (packedPaletteRows 3 0x1e200a8405402),
    share 0x324765958710a48734a6a9281a982543a7956548197570216106420 (packedPaletteRows 2 0xf1005420),
    share 0x358a946719065478a2a36781984a694a57209273584791213023560 (packedPaletteRows 2 0x17800d880),
    share 0x56415861309887a49239704a6a89767a3418934a275470125235160 (packedPaletteRows 1 0xd500),
    share 0x7214063486a93a267537a9804a98739874564568271641521051230 (packedPaletteRows 1 0x5440),
    share 0xa905237638978a26a19678492054a26380963a67453381145504120 (packedPaletteRows 0 0x0),
    share 0x3520769735a498493868214503758937851a1a72469796142012630 (packedPaletteRows 1 0x11810),
    share 0x36705a95844360a9637147982a58755a38108129376672126012340 (packedPaletteRows 1 0x13880),
    share 0x3464138594786a965a76972542a85917048aa578123570123203160 (packedPaletteRows 1 0x11880),
    share 0xa3075339a45687645269a18039826360897482596a7481121702530 (packedPaletteRows 0 0x0),
    share 0x3547a59670628361a246a087569843183a79a479153570125239160 (packedPaletteRows 1 0x13880),
    share 0x453a90652857976815367420a83a697196381a47839670124234150 (packedPaletteRows 0 0x0),
    share 0x467315402a49639a753947a82a568791568087a9236370123265140 (packedPaletteRows 0 0x0),
    share 0x543a89053471694972626480a6a174875a1996a5783261232013540 (packedPaletteRows 0 0x0),
    share 0xa4376298680a1379545198026925a70569a7874563a562134014320 (packedPaletteRows 0 0x0),
    share 0x404a75a8a693693542459107898764875026321895a561231021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624 : Classical.choose (branch_form_goal 1 4 [140, 2308, 2624]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 2624] tree2624 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x372a9237614586035a1487938468456745897a62a75640112052130, (packedPaletteRows 4 0x9d005482262413108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46519a4768a8a35978697103462735948067459487a5a3212201830, (packedPaletteRows 5 0xd4080a020484064115108)) [(0x932a87926195640a5165a8637244a78964587073a89842113053120, (packedPaletteRows 3 0x1f002a4089108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72aa842068156783413699236074574985907a95748643112052130, (packedPaletteRows 4 0x9c082d012a5015220)) [(0xa75978203166480743169592374a8a598645709a486643112052130, (packedPaletteRows 3 0x56200a8213204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x87952a7461336809351685340a794a350867a929876642112052130 (packedPaletteRows 5 0xfc00ac403d022a410b204),
    shareMany (0x34985740819a2607516563792847a26468a5706384a9421130a3120, (packedPaletteRows 4 0xaa042501224115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x23a8947831a576044913707892635753a86a842489a645112052130 (packedPaletteRows 1 0x15c00),
    share 0x82690879318a7590531a665923a47a467568404a678a73112052130 (packedPaletteRows 3 0x1700131005500),
    share 0x432625468199738a86137a9634594a75507648a5942750112802130 (packedPaletteRows 2 0xf8007408),
    share 0x6414397587258a142568a0361949a847a6907536a97791223503210 (packedPaletteRows 2 0x28209404),
    share 0xa9720258693a40618392387945a8a476756840498565631120a2130 (packedPaletteRows 2 0x268113404),
    share 0x52729891735a8043176064823797a46996548a89a45643112052130 (packedPaletteRows 2 0x231015408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x570a6427586864a33957a3751084a8358097642384a942112102650 (packedPaletteRows 0 0x0),
    share 0x066373941895a03145754820a3945a26820467a84369a2119782150 (packedPaletteRows 0 0x0),
    share 0x096237615a3984361a8578a43024a695850649785a6952112407130 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4162]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4162] tree4162 (by decide +kernel)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x64a7164735580a393897631694aa935785064778a25941221201830 (packedPaletteRows 4 0x5c200510128101204),
    shareMany (0x2a637461299578a48329a85126784271504959a7834641036051320, (packedPaletteRows 3 0x5700270815404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x375518a7a884039697363952a9243a610784a426918281025645130, (packedPaletteRows 5 0x98407a04250092410b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x61593a4738480a29756a6102384a69705648a762159083512291730 (packedPaletteRows 3 0x4e80068113204),
    share 0x572903438aa64125365974987326a3878570461549a472112068530 (packedPaletteRows 1 0x15840),
    share 0x5297342639a8045717a652860136a8935647865719a7404121a2530 (packedPaletteRows 3 0x4f002b0805402),
    share 0x927a5494851364096387a65237198a7065484a72189853012162430 (packedPaletteRows 2 0xb8015402),
    share 0x617450936a2a813496123549a4a6878570469482567a83012275130 (packedPaletteRows 2 0x1f8003402),
    share 0x258a9489a65937139786240154736a805647762a189a70312152830 (packedPaletteRows 2 0x16810b402),
    share 0x29a9653113724a7182964589358496856047627548a483012075130 (packedPaletteRows 3 0x5700268093402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x542378a697253a9a652514683a6897631089879436a371024014250 (packedPaletteRows 0 0x0),
    share 0xa356769a645938943855724162859a316078824a379471024012350 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4240]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4240] tree4240 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x35846776a3621048439810945a27696380a923754a89a1215205160 (packedPaletteRows 3 0x2f001f1015480),
    share 0x52766979144352808a573013748969a78a95948126a641326051230 (packedPaletteRows 2 0x2b1005420),
    shareMany (0x3567464213052498982a78970a6a8787a3457358964641216051320, (packedPaletteRows 2 0x2b100b420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x738378062aa4973846529650413a9581607a952a7685a1423012740 (packedPaletteRows 3 0x36201a8207402),
    share 0x87276446894971351979a0632584565a2867618a534a50213302190 (packedPaletteRows 2 0x270203402),
    share 0x43a974767612895476a659a3408564085a92923a857a81213053140 (packedPaletteRows 2 0xf8011404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x962a1579530749626348a704835a7550687982174a6a51321801230 (packedPaletteRows 0 0x0),
    share 0x470a61a257064961583782356a9a975948a08327451351231802460 (packedPaletteRows 0 0x0),
    share 0x275a43140632898a67278690a4398598174545768a1643126051230 (packedPaletteRows 0 0x0),
    share 0x0a5476453518625967864201973674a89045472839a97123130a860 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4360]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4360] tree4360 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5462389a24726593389a6a81245078935aa85956743430171701620 (packedPaletteRows 1 0x13880),
    share 0x439795657207a834387215210639a34180a2475a864962119405830 (packedPaletteRows 1 0x15880),
    share 0x4368a03569975821a1538847a3279364687045457a65a0112246130 (packedPaletteRows 1 0x13840),
    share 0x4259a73798683451985094326a776a3987604556a78561212042130 (packedPaletteRows 1 0x7880),
    share 0x54782043696348a369192a537183847a67854056a74790212152630 (packedPaletteRows 0 0x0),
    share 0x537724489a72862936a6210a9588469338a07465743460115531720 (packedPaletteRows 1 0x13840),
    share 0x297a68425478903248783192a6598362736a9067534460151531720 (packedPaletteRows 0 0x0),
    share 0x03771369545a7842365878a6309496a38406a7a2894942151201530 (packedPaletteRows 0 0x0),
    share 0x567621784304753168902953687479568a03543419a931292802170 (packedPaletteRows 0 0x0),
    share 0x09a714795147833685a65a29807436a9820a1482463982165502170 (packedPaletteRows 0 0x0),
    share 0x57236a875960a437852045183764a69380924a34589981261401270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4610]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4610] tree4610 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    share 0x48667053497a3421298a7723a516988570461254698920312186430 (packedPaletteRows 2 0x171015840),
    share 0x398761678451478a6590623a198a4683907447a9235941225502710 (packedPaletteRows 2 0xf100b840),
    share 0x3857394710a4282576382a346596a3578640a468971640112251730 (packedPaletteRows 0 0x0),
    share 0x496658312a193417598724a09838458670459a42576580312276130 (packedPaletteRows 2 0x2b080f810),
    share 0xa45a6379586390936782914857a564398a404873126760112241350 (packedPaletteRows 3 0x5620230805810),
    share 0x7838395a264907a836514a0476846509437595a7312651221102380 (packedPaletteRows 0 0x0),
    share 0x079783631850974a61554216a3835a8976303654289961224402710 (packedPaletteRows 0 0x0),
    share 0x9565831438a045a62977409a62327904a6584356871632113701520 (packedPaletteRows 0 0x0),
    share 0xa6317498086952324765973a148a41847390486937293122550a610 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4616]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4616] tree4616 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [2624, 4162, 4240, 4360, 4610, 4616])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 2624])).mp certify2624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4616])).mp certify4616 ht

end E19OutsideGapCombined2

namespace E19OutsideGapCombined3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    shareMany (0x32a509371876420976a3637489548173a485205984a641216051230, (packedPaletteRows 5 0x1184059045481261413024)) [(0x8293064417358a0976237a5386453174a872504a879641216051230, (packedPaletteRows 4 0x99104c48261413024)), (0x879303a412367809562364598a758179a29580a8674641216051230, (packedPaletteRows 5 0xfc007a021c82121415024))] [exclude, color 0x346502981973609a473a573486731459a5086a746421216051230, color 0x8317961096830765843572864946542a570a57895721431021360, exclude, color 0x3a982631a4794297387504369318578425956a786401216051230, color 0x6399a4488a031657863867905a5640257944a859a521231172360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3164273985798a072683831946aa5743a5498496a27640216051230, (packedPaletteRows 8 0x5c200d20068103402491054821e140b042)) [(0x3487926135a980486347671893aa14375a292a97864640216051230, (packedPaletteRows 6 0x17080b24098840c2096090b042)), (0x3199267834623a05468785a9473a8139745a7a54186640216051230, (packedPaletteRows 5 0x13220990114480a2049048))] [exclude, exclude, exclude, exclude, color 0x5093a1746a0472486768359117295897593a57828424123503a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a723106209514885699346807a4695a076559871327514233a2140, (packedPaletteRows 5 0x15c00aa01148226220b082)) [(0x70a3859984610a776426948352a5947867502351a97a81123203140, (packedPaletteRows 5 0x98406888444092180d090)), (0x6a337689448109684520a754829859a7075629617a3571123203140, (packedPaletteRows 4 0x4c2055200e6009048))] [color 0x754a836402987a87456170924a314a66103a52680612357213540, exclude, color 0x6348513495a09779a59847a6a5648076576582139821123203140, exclude, exclude, exclude, exclude, color 0x3955a3240914877698843069a12a507657694a32a614123802710, exclude, color 0x70a89434810965a849836a575798457609361572a521132203140, color 0x45907483964a8086377a286135312a76750a5624a712514021930, exclude, exclude, color 0x976015245370a3973426a89559a4857606823517a341123062140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x526379141013867a549786a09a598494a58287423a5641236052310, (packedPaletteRows 6 0xa810f30008a03c42221041044)) [(0x853274aa90a1863a49756980742715375984986324a641126052310, (packedPaletteRows 5 0xb402390204501e2041044)), (0x572391749a63987a648758620245a108257486a2349641136052310, (packedPaletteRows 6 0x2b080f4087a014c422a1815044))] [color 0x53a4049827158472698937a675619987a54683756421123053210, exclude, color 0x761939085945a6864a5a38207a5408176a3167890621423213450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78340473187934591682a6890539538aa25047a6274641216052130, (packedPaletteRows 3 0x4501124115204)) [(0x826307a4179468541937a39405895783a85072a8276641216052130, (packedPaletteRows 2 0xa8107300)), (0x8233078417946856193794a30589a723a8507259476641216052130, (packedPaletteRows 1 0x90a0))] [color 0x5433294186973781a49768539a534827054586726401216052130, exclude, color 0x7934a7319750456198852340674a8058a498967a6421216052130, color 0x75a4820153674a916884960597a488659472897a6431312052130, color 0x374039a0a94071566923a5849a7524586708a6975721213643120, exclude, exclude, exclude, color 0x39786952a5049156a90837244862704587637a857521413a03120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8965a4968753471865170298a324a1957463298764460123302510, (packedPaletteRows 5 0x1140869043c481620530a0)) [] [color 0x735a2766305a7583949640351a624599872a94688414213102750, color 0x4580a9643187527a869253049a742045736157488516213309620, exclude, exclude, color 0x876938a2792a45a6983a1705844a5547628347694910123063210, color 0x9762848a74a62a1836a09532695715746426a9575810123309410, exclude, color 0x523467a5a769161328368504277a453985a487598710216034120, exclude, exclude, color 0x658936393274868427450a1371429a87947351a8a410215075620, color 0x5173486519774a86a2694083398a4a59782461a56420312052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7806372956785149328471a069a448537993284a5641126052310, (packedPaletteRows 7 0x57002aa015420aa02448826404f082)) [(0x6297862085389791a7552a106484654590673754a69a71432012380, (packedPaletteRows 4 0x2a011c80a61407082)), (0x537a26782653a97189a0289167445849605a9a24385641137052310, (packedPaletteRows 4 0x3a102481022201090))] [exclude, exclude, exclude, color 0x60a56a844709aa178947391285864758640945269531123203a10, exclude, color 0x8970483a4059219749531876846627840532796a7521135603210, exclude, exclude, exclude, exclude, color 0x5271439a680758a90692784164998a365849627a6431127052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63a497a84860595268740531a1872a058746a936518752213103920, (packedPaletteRows 6 0xf800930049042480a62415082)) [(0x31962647a5708492735401598489a205864754a76938aa213301620, (packedPaletteRows 6 0x690034081a013488164053120)), (0x3a82947624938a71569a5417317a56508746839a452470123602810, (packedPaletteRows 5 0x15420aa02148226210d082))] [exclude, color 0x6a98739584157654a8326942a699046755168437351021370a120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43705935850476a6924932a4718647a2286a70a5896761213103540, (packedPaletteRows 5 0x118409c08449016240d108)) [(0xa5743a637629489627a039814a518a9381504747856642126051230, (packedPaletteRows 6 0x17800b408398024820e2401110)), (0x5283937907a6247594889146a5347183a4582068a97641216051230, (packedPaletteRows 3 0x5481022813108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42707a446a37858935630692aa81295690473186745981213501420, (packedPaletteRows 6 0x1b0805420a9043c481e2107102)) [(0x84712531a98567927a8a349266a9845680473967a15750213043120, (packedPaletteRows 5 0x9c004a015490064405108)), (0x56808a55293674723963072a8a91484790563186754971213401520, (packedPaletteRows 4 0x6e0035022a4107102))] [exclude, exclude, exclude, color 0x83715a99804967814a5612729455086474163a79a520213473820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79402a36810a975673a79456858714a285906358421491263103270, (packedPaletteRows 5 0x118403c084d0226804b108)) [(0x5297952a376409356a27180546897104687941837a68a1312042350, (packedPaletteRows 4 0x2a0154842a2213102)), (0x34a2978958130a35607213564a591786497a687a249791623042810, (packedPaletteRows 5 0x9c005c2025020a410b140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a78038560952679a94520812946a0587466795a43961213143720, (packedPaletteRows 6 0xf801521088905444222111102)) [(0x5697a735420921587073924a684a569068453a14658461213803120, (packedPaletteRows 5 0xd50079043c811e4055120)), (0x84a128a951693756a76240839a5972608745967354a570213348120, (packedPaletteRows 5 0x9c004a040c88064045120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9378a4059791265a436928429a8658740a1435678501213643120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63400a524162972763a7a9580319a468857046896a4a91321145230, (packedPaletteRows 3 0x3e040e8111204)) [(0x6580a69741329a29a7539074681a45377680452485a851321106230, (packedPaletteRows 1 0x9840))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7592a402463789a89366a739804465865a713186a25981123071240, (packedPaletteRows 5 0xbc004c202d20168405220)) [(0xa78254024637985a9868763a904465695a719183a25391123071240, (packedPaletteRows 3 0x26101e8045220)), (0x49a785a2683205268378613907456407495a34978a5571123041260, (packedPaletteRows 3 0x4f00269013420))] [color 0x73a6894562437493a2095673a87a881705484a916421126051230, color 0x728679a0956a8832474695013a7144758519842764a3316051230, exclude, exclude, color 0x4693a82a15757286a3847091a7470864534695822801123543610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68a392a7493786159a38245167156a568047246785a950132042310, (packedPaletteRows 4 0x4c204508228107202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32546974841370963a63802579873a0a59845724869671126052130, (packedPaletteRows 5 0x11840ac0815022a4209208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62a9753486095168a8502971318765058746794253aa94132302410, (packedPaletteRows 4 0x2e004c88264113204)) [(0x5a7235894836916a5182794a376a196587403498256460123072510, (packedPaletteRows 5 0x15c00aa4055012a8045208)), (0x728a7459450a815371902843a4a651068745347a286966123302710, (packedPaletteRows 2 0xa8115204))] [color 0x86478483169793a137a52604a2467037428547292515215038160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3650857926a34054a2694186a5783679a2973079583471214031260 (packedPaletteRows 1 0x13810),
    share 0x319928a408a673283a94a61379583a4572407596148645216051230 (packedPaletteRows 1 0x3408),
    share 0x9647894507243139728250846a1a5957084981a6753a81213306720 (packedPaletteRows 2 0x1b800d404),
    share 0x28502aa9396487739626a10249724541705814893a7645136051320 (packedPaletteRows 4 0x8e004520228411408),
    share 0x567936823654a0456a41709832a87908517649a85727a1324012530 (packedPaletteRows 2 0x1a810d402),
    share 0x4698a45850349752137209a18a365905874614a69857a2312106430 (packedPaletteRows 2 0x1b800d480),
    share 0x593801a675247a6988a610394158734290572476a85643216051230 (packedPaletteRows 5 0x13c008c084d20268113402),
    share 0x628783a558460223a9637a920189674a07194656734431453017520 (packedPaletteRows 0 0x0),
    share 0x3710377448a560569238694a137a5397a9409164825642216051230 (packedPaletteRows 0 0x0),
    share 0x8453749a270a15428970a9764836546809157698231a91123306240 (packedPaletteRows 0 0x0),
    branch [
    color 0x98782a140533614836a97523a184239785a937629a10465702410],
    share 0x780357546a948154629086753a619782907a4762831961213302450 (packedPaletteRows 0 0x0),
    share 0x34065742a945a75989782a631894165687402a63784781123302510 (packedPaletteRows 1 0x13810),
    share 0xa664539821a4217897490253a8a5975780461396a58350213476120 (packedPaletteRows 2 0x27080f810),
    share 0x1774a65a92089256709a8147348a738594a62418965643321051230 (packedPaletteRows 1 0xb840),
    share 0x24408a798537966514a7532093a861a1948696254a8561325012430 (packedPaletteRows 0 0x0),
    share 0x8430287a6795296584519a0279516a6750a8a347986561234014320 (packedPaletteRows 0 0x0),
    share 0x46a982a54607295843487501a96a480319767583629561325013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_form_goal 1 4 [140, 2308, 2688]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 2688] tree2688 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3425886a653412372a198a7892063634797645975a4791012045130, (packedPaletteRows 6 0x17401581099082c82262411108)) [(0x5238967a853214377a1264a829063a4589674596587971012045130, (packedPaletteRows 4 0x3e00260422440d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52a928039763914a63871480965457a8654771a6452a63012452130, (packedPaletteRows 6 0xaa00340299104c82264051102)) [(0x467a52899188a1341376a642059593465647924a6788a3012072130, (packedPaletteRows 4 0x7e003c882a410b108)), (0x4927668a819a31741539a942058a743665475a82796873012052130, (packedPaletteRows 5 0x5c009a043c881a2405102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x761a3579827498a645629810a533a41736744528937851025032610, (packedPaletteRows 7 0x37002b40138106a014cc02a4049102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x3564457a1812a86476a568370492964891aa39758921073023140,
    color 0x4673a73829a38469846a90871385a394675954767621021102430,
    color 0x57a8849312625985676197a043a69133a8243675321207405a810,
    color 0x57624393358a781974382a90454a78985a694a176412012052130,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9839156a414b8628247b074359b3a815268ab896ab12039603210 (packedPaletteRows 0 0x0),
    color 0x53a28964516798951349280a3797348a745418a66412062052130,
    color 0x461459787956268271840a56137a98326a7573899512034304210,
    reject 1],
    shareMany (0x541233a789192863864723685907a79457949a68451641026051230, (packedPaletteRows 3 0x3e202a8045202)) [(0x841573a2971a928375346a3697048a8686959246851641024051230, (packedPaletteRows 3 0x2e800f0207220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3854aa6567149238a18738430a56379565471295a76922012046130 (packedPaletteRows 5 0xf4808a044500924109202),
    branch [
    color 0xa3861a94729584343641a78025524679576678a97212031051340,
    color 0x361947725372a3934a5a7680498a595134a256818512064016270,
    color 0x3464a35728876433561094577598a97a868a59138521021102640,
    color 0x52837963a4768a47426a8035856499567712a4596413012052130,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3b48465479a2376578a08296762a895a468a93178512031104320 (packedPaletteRows 0 0x0),
    share 0x57952794438a7b2661a0832938a564675a6395177621031105420 (packedPaletteRows 0 0x0),
    color 0x3767564821643a394509a186785199a476548a728412032205310,
    reject 1],
    share 0x83a22749687526937638a415a02896195a951646573a91034014720 (packedPaletteRows 3 0x2604168207408),
    share 0x29a57835316671a91692889420a3735857466289745a84012045130 (packedPaletteRows 1 0x7880),
    share 0xa469986531a27138123a65309473945a57467a52498642012075130 (packedPaletteRows 1 0x9500),
    share 0x36854795a32413a9456962a80732a8365671a976854791024012530 (packedPaletteRows 1 0x11c00),
    share 0x534aa798571263628374396208a9a58467452845697861012045130 (packedPaletteRows 2 0x1ea007408),
    share 0x876549234326a835a671a83709451934a8254978156642016051230 (packedPaletteRows 4 0x7e004e202b020f408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x742395686255983a53179a40378a178689a636a4729671024014250 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x7439a9624512482865743a56079568795918a378561671023013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4164]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4164] tree4164 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x96886455720413893a1744739a056546527a989a372732113062140, (packedPaletteRows 3 0x55081a8091220)) [(0x958359a1767329408426346310a5768a017658a4789641224051230, (packedPaletteRows 1 0xf840)), (0x7513967a94452a83982370835a164789841057a6479641226051230, (packedPaletteRows 2 0xf4015240))] [color 0x54a817683073249729848975016356a68549465a6413227051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x825a698a733941a6517387329569a4787650488927a640112052130 (packedPaletteRows 6 0xb80078404a205488124115204),
    shareMany (0x352646794878320a8570a138694491a687a495a9452952112031760, (packedPaletteRows 5 0xda007c205604168115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x945570639a8395783a6a61437023a174860745785a90a2112241830, (packedPaletteRows 5 0x9c006c08350116440b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa815038873492a703a2465347a16975693685094158641224051230 (packedPaletteRows 3 0x4e10228411408),
    share 0x629578986a4a30675763903a8249154180754642a85943112102730 (packedPaletteRows 3 0x17002b0815410),
    share 0x892356a67064378a3a57994380145691708546842950a2112142730 (packedPaletteRows 2 0x2a8413404),
    share 0xa73869a95446230aa3692154387389578675404629a542112071630 (packedPaletteRows 1 0xfc00),
    share 0x32a5a936344175581699842073a85946607845782a6490112682130 (packedPaletteRows 1 0x5c00),
    share 0x7428669365a1343169503845a975398785704675482942112072130 (packedPaletteRows 2 0x2a8809408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x57647186a909824732a644398654653a83759091a37931221051260 (packedPaletteRows 0 0x0),
    share 0x6a0971457305343568a542a986749258837a1041673961226802150 (packedPaletteRows 0 0x0),
    share 0x6971aa5753496838456072583a14a29783607478319981221042650 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4226]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4226] tree4226 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x31974992384623707546a056a3198876a5a827817a4645214051230, (packedPaletteRows 1 0x3408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x51278a9832036974a546746713059a4874528a961a8643216051230 (packedPaletteRows 1 0x11880),
    share 0x56839797a8a1396435a8694530142537806547742867a2121102830 (packedPaletteRows 4 0x6e002e201a8101404),
    share 0x3627957913068a745a85a0286374a93587093438519981212402160 (packedPaletteRows 2 0x17020d408),
    share 0x6474a31a05537478a69a31896253694a85764096784590212281730 (packedPaletteRows 0 0x0),
    share 0x356135a86894727a385471a930227963807546487a5950121241830 (packedPaletteRows 3 0x26042a840b408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x06959a54183250174a18946739263748784a507364aa91232206510 (packedPaletteRows 0 0x0),
    share 0x45a28654180573734190921a76867398960a54a7693381232902510 (packedPaletteRows 0 0x0),
    share 0x4701876469284a592a83a1925067a5938065475a978952131301420 (packedPaletteRows 0 0x0),
    share 0x074a5483321067a6419765891a24a67989547037684681232205310 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4354]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4354] tree4354 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa6955a327472392486a76a280195192898741537564841036015320 (packedPaletteRows 1 0x9420),
    share 0x1379147a923586823a448a163959873a476026a9847645021051230 (packedPaletteRows 2 0x2b1015410),
    share 0x238925a7644a69417838652407946557816a6937581751032012340 (packedPaletteRows 2 0x2b1013402),
    share 0x9357236a4838a1576894690537a954805647a946571462012172830 (packedPaletteRows 2 0xe9007408),
    share 0x327a956983537a4654208a7138a439510876a528469981042612530 (packedPaletteRows 2 0x1f800d880),
    share 0x2939a46476191856a4572813951834657840826975a783012052630 (packedPaletteRows 3 0x2604268113404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa44389956761236253a76a8597986a53178085a4293371024014260 (packedPaletteRows 0 0x0),
    share 0x3425148769126a8797a63945197a6885674052936484710230a3210 (packedPaletteRows 0 0x0),
    share 0xa397254a684746259345680179784a61598a823a659571023013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4416]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4416] tree4416 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x26940774843597386532a6891685a17586408965174a43012192730 (packedPaletteRows 1 0xb810),
    share 0x164a85079453a537673284a19492865768402891476673021192530 (packedPaletteRows 1 0x11880),
    share 0x73561a9647463a453720485293a9485869a72915873a71021201640 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x6943253148a736789730956245786389561a6547a98471024205130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4672]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4672] tree4672 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x7594a40391a88a69554328167a6537687540918574a482312062930 (packedPaletteRows 0 0x0),
    share 0x6355716a945802a836906a47234986894a5321a4538471021231560 (packedPaletteRows 0 0x0),
    share 0x9354a165085474a89648972352769aa67910513672a871028236140 (packedPaletteRows 0 0x0),
    share 0x560968a3685249a355431a708254898734699a61372371021241650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4736]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4736] tree4736 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [140, 2308, 6160]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 6160] tree6160 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 4 [140, 2308, 6656]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 6656] tree6656 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [2688, 4164, 4226, 4354, 4416, 4672, 4736, 6160, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 2688])).mp certify2688 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4672])).mp certify4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 6656])).mp certify6656 ht

end E19OutsideGapCombined3

namespace E19OutsideGapCombined4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x60584a935287382a613549740539697685690aa27644a2114107230, (packedPaletteRows 5 0x78407a043ca02a2107048)) [(0x305a94a352189420673579a6783546815396a072968862114401230, (packedPaletteRows 4 0xa94054821e1813048)), (0x8960965732714302a8358948a356751397a65028469752114401230, (packedPaletteRows 3 0x56202a280d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32758097924193620852635a438797134a8a7069875644116051230, (packedPaletteRows 4 0xac402c822a24150a0)) [(0x8566431747a83218624a93a305948a836705677245a719121905230, (packedPaletteRows 4 0x5e002d022a21050a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49687704638a13094a2315279a0544560a279656398592151126340, (packedPaletteRows 6 0x23400788089801c8822408f120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80a6942363732415952757064a3594877650481a958941212806130, (packedPaletteRows 4 0xae001e101a4115108)) [(0x93a62429783037a84975405361a854a676054848759a81212102730, (packedPaletteRows 3 0x36800e810d300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x486a73568142a3723986a70239569145705846489765901122a1830, (packedPaletteRows 5 0x13408991054822a4087108)) [(0x392644626a3987a13879850913a74a3580564779541a50212182630, (packedPaletteRows 4 0x9a044d011a440b204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4963974a2586130a48a513502867446502786a8a679582131102340, (packedPaletteRows 5 0x158809a404d0826808f204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3675689795a0524a1984a0748354a3598306a942368922112107650, (packedPaletteRows 3 0x1e202a8115280)) [(0x30a5786796a652341495872530a458a78309749478a922112108650, (packedPaletteRows 3 0x57001b0815280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a13981862434252983aa70539673a986057485769a950121671230, (packedPaletteRows 3 0x46202a808b204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2376a48731905a4289673a85390644917389272a647645116051230 (packedPaletteRows 1 0x5880),
    share 0x95633896a744107a37a618820796546509584a38429842121102370 (packedPaletteRows 5 0xbc00ac402d40169015420),
    share 0x30677a96538924a31827910548359487856047754a6a41212205630 (packedPaletteRows 1 0x9440),
    share 0x36a2a25874a45639783553401961934850674889761460212192730 (packedPaletteRows 3 0x3e201e840d408),
    share 0x5239874a10657247a29674a093548139965a4896a28643117051230 (packedPaletteRows 3 0x17002a8405404),
    share 0x5398a8219974380a764338a04654517a02458965972642116051230 (packedPaletteRows 3 0x3e101e8407408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5a04678732a6349389a583796044923780657a4518a971221102530 (packedPaletteRows 0 0x0),
    share 0x5901713a6674a28374954096358468a983702a854739a2151201760 (packedPaletteRows 0 0x0),
    share 0x0a71663785780323295a697254846589853a703a946982141401320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4114]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4114] tree4114 (by decide +kernel)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa278204796139563436198395807a5396a8a05a4276641412052130, (packedPaletteRows 5 0xfc008d0056201e6011208)) [(0x752280a94613547393716836570a493a48960584279641812052130, (packedPaletteRows 5 0x15880aa802d022a41150a0)), (0xa28820a6963137a9431478753208959736695a4587a641412052130, (packedPaletteRows 3 0x4e201e410f120))] [exclude, color 0x2a9974283715368051864a8306795a46597247956431412052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39827a791a6543109613586a42387483567442a8765755012042130, (packedPaletteRows 8 0x8e00168026841340268904440a21403082)) [(0x43928027758475396a76492a180454566a8181953a75a1932012340, (packedPaletteRows 5 0x742069101480aa24150a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7524923536868420aa9385a81943731a477654a7692841012071630, (packedPaletteRows 6 0x178013a006c204d08168105120)) [(0x642897a3867a3925023a65715238458197546776849951012041630, (packedPaletteRows 6 0x1380078403a1025020e6011220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42386714a8798710543559283a665a93a967a653247571024062180, (packedPaletteRows 6 0xf80138402a0444821e2107102)) [(0x25649821832a19705436378964598a36a6377154a82641054072190, (packedPaletteRows 4 0xac202d022a2807108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9362782987a4a3071563391465868439567454879624a1012052730, (packedPaletteRows 4 0x2d0054482a2115102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54718a9831739264076a3265384a993578927884a57642016051230, (packedPaletteRows 4 0x4a1025022a4403208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x318563492417a286085a73792a846a7979344638751642016051320, (packedPaletteRows 4 0x5d004e202b0815220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237482a845151a760436a824935795846987a165397961032072140, (packedPaletteRows 3 0x2e100e810d202)) [(0x39a7289845161754043682439a543a6968375162387a61052072140, (packedPaletteRows 4 0x9e00168026804f208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5782a3791286943a63947a64085819a545784518729640126051230 (packedPaletteRows 4 0x9c403d081e8105220),
    share 0x478334287592167a06a892a248391915639a8737645a91054015720 (packedPaletteRows 2 0xb080b480),
    share 0x476252868a5853a09a9347a16942556484712497318971032016350 (packedPaletteRows 1 0x7440),
    share 0x6417863289a538607354a72934635479a91772845a1a41026012830 (packedPaletteRows 2 0x170813480),
    share 0x82a4563961853043759a29a8371a864957647492586691012072530 (packedPaletteRows 1 0x9402),
    share 0x5237743284679a03a824864935795a839285815672a641016051230 (packedPaletteRows 1 0x15420),
    share 0x3175492344a689082367951a834a8935a72959a8176642016051230 (packedPaletteRows 2 0x1f8003408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5a7943624987580314568429367681a46a9882375a1971027012540 (packedPaletteRows 0 0x0),
    share 0x362971843852630a94677a54893581a77a4845792a1641026051230 (packedPaletteRows 0 0x0),
    share 0x53846769564130a47a98568327128975a495a275489371023012460 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4116]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4116] tree4116 (by decide +kernel)

private def tree4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x45a32930679a8694587548904712aa4867750626a83061213123540, (packedPaletteRows 5 0xbc003d003e201e2213108)) [(0x49a63830578a5426967943904718a7284a750659a62061213123540, (packedPaletteRows 4 0xae004d022a500d208)), (0x35847840629a46578a6959103a427a1869710839276061253213540, (packedPaletteRows 3 0x3e80270209208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x586a93726251a2490965797380a51456a7844138976781213043250, (packedPaletteRows 4 0x8a4054c02a4041110)) [(0x794360a2420aa846979865837410a6595076a283759891213153240, (packedPaletteRows 2 0xf400b810)), (0x976583270a417a2861a4985390746546960a4839251a41213053270, (packedPaletteRows 2 0x1b8011090))] [color 0x65a7839624a53209734697142865817657029a838914213051a40, exclude, color 0x792044885a18196476594a52730867305768a6396925312302140, exclude, exclude, color 0x31a9a247281762904659458a37957075667a35899504213361240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x815740a349613905a769874980a58a640576a3825619a2312271340, (packedPaletteRows 5 0xd4801a043c821e404d108)) [(0xa46876720284950a6a6474190a819a8405769213587783213391240, (packedPaletteRows 3 0x2c421a204b082)), (0x9230a69885434a95086a12740a5a674805767523968561312172340, (packedPaletteRows 4 0x8c401540129009108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37489a56264471a0981755a304729695280756a3968961213283140, (packedPaletteRows 6 0x23400b8107a040484022815108)) [(0xa387205a67484139541389528406a4a9826507967a3591213027140, (packedPaletteRows 4 0x3e003e801e410d108)), (0xa78820346459513a75178492a60836a984670596527371213026140, (packedPaletteRows 4 0x5c2026041e8113140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7360a8925a9a9784257a8384609946750567623571a581213103240, (packedPaletteRows 5 0x75004a042450222111102)) [(0x476196a2518874032975a3549a8a8649056732a8951980213371240, (packedPaletteRows 4 0x7a043d0086410d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85914463216649a7a9535807a246a7580576a382719970213283140, (packedPaletteRows 5 0x78105a013c821e2209108)) [(0x34974873a518195a896653248a792a646570186a729560213023140, (packedPaletteRows 4 0x7d003c82222115102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68a5192490a0546a26473941807353794850762759aa81231361240, (packedPaletteRows 3 0x45201e810b208)) [(0x4a1687097522549a09a460a81543756498057627a69791321381240, (packedPaletteRows 3 0x3680228215408)), (0x5a4615447622389752a890a1398479376a750698a65761321031240, (packedPaletteRows 1 0x11440))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7120387a8364962a775495409613a9855a086a12587863214401230, (packedPaletteRows 4 0xac404e10170213210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13978545642920a68798a4839158a6946057625137aa50231173240, (packedPaletteRows 4 0x7d0025200e810f208)) [(0x6410a797452392846a753584a09a9567065756129a3971231301240, (packedPaletteRows 3 0x4620128111240)), (0x4138579629a0952a7a3657601489875306897214865563214401230, (packedPaletteRows 3 0x4680068115280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354a87379145368a785829146a36295465701826a959a0213021740, (packedPaletteRows 4 0x4e003e20125015208)) [(0x59729284381a146465784a07539a5748057616a39527603123a2140, (packedPaletteRows 4 0x2d00460426810d402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x63490a39386472a5098478275913a51289576067584751214021630 (packedPaletteRows 4 0xac4046042aa007408),
    share 0x308a749497297245695a88416350768aa089657213a561213301240 (packedPaletteRows 0 0x0),
    share 0x7a3937214288264074695a549184958a07566835a97980213163240 (packedPaletteRows 1 0x15500),
    share 0x51688a669043498795a4a2135787954a576038a7159a70213321640 (packedPaletteRows 3 0x4e20130203408),
    share 0x6183a34244971265a9834a985079685a075679561828a0213273140 (packedPaletteRows 0 0x0),
    share 0x47a94a6589714a096538125643763a786750381976a582132012940 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x48890125294a62790764a05a34965a7860577a15836971231361240 (packedPaletteRows 0 0x0),
    share 0x098242736a47a6946579430158a759848506563a827651231103240 (packedPaletteRows 0 0x0),
    share 0x2a78039854591a364178612407a65a787605a438269591324062310 (packedPaletteRows 0 0x0),
    share 0xa694565245a9278891a0813a9474768357062386715891321036240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4132 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4132]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4132] tree4132 (by decide +kernel)

private def tree4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5a30776934519742a1837643a80496536058478a4959a1212205130, (packedPaletteRows 3 0x55022a808f108)) [(0x53a48819062115704627a79348a786a99758404a375642123053210, (packedPaletteRows 3 0x1f00124115108)), (0x5463907881a28156027a479a3647814a95478036975642123053210, (packedPaletteRows 2 0xf4015480))] [exclude, color 0x54160818927795417296354a06739686057a87396432124053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5482139a7a199671856436750249287a349a8a36459640126052310, (packedPaletteRows 7 0x3e20128115402a9801480a2204f082)) [(0x5297a314874118269a986853904465a77846936725a640123053210, (packedPaletteRows 3 0x56802a2111082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8379158aa906a54686574597320a897401866134798062123213450, (packedPaletteRows 5 0x7c004a024c81122055082)) [(0x9478a60354695974a5698835720a15780146314a769062123213450, (packedPaletteRows 4 0xad0044c0224055102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2988953a3560a134771286057a264789760548a4689a71312206130, (packedPaletteRows 5 0x135004a044d0112280b108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74295203398437572656a184281a49650847584a169a80312671530, (packedPaletteRows 5 0x13a001a044cc0264085102)) [(0x5268a371192714656989a3478749a54859a09378a25640123053210, (packedPaletteRows 3 0x4680224115108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x309523676546589416a59427a804739a8a074348a39972112102560, (packedPaletteRows 3 0x1e202a808b204)) [(0x368579474a60a32657a53520a844583980976343917922112108650, (packedPaletteRows 3 0x37002b0815480))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x642a5768763913085975480249a5460897a53a81247542131102360, (packedPaletteRows 5 0x15a007c404e10128095280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x793561829711248a9468639074576a84a675382745a640123053210 (packedPaletteRows 6 0x1740158809a044d01268055204),
    share 0x309a6a57586574312793a8179304687983065a589a6911221208570 (packedPaletteRows 1 0x15500),
    share 0x53169618a2909734158a42847064a7854a95795238a642136052310 (packedPaletteRows 2 0x231015408),
    share 0x90a5743873a5876196985687520564390a74428963a642121102350 (packedPaletteRows 1 0x15c00),
    share 0x4829372153684a7a759614903a93657086459618a276a0212541830 (packedPaletteRows 2 0x171011480),
    share 0x5389941a1816a3076a86270454a589094758a586749642126052310 (packedPaletteRows 3 0x1f000e8087402),
    share 0x532748179091364a47668590745a18968a547968352642132052310 (packedPaletteRows 1 0x11880),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x099a416542162785789678530783298a0514635a749a51236403120 (packedPaletteRows 0 0x0),
    share 0x6954753870a29834a69302a47438218a06393769a45982115105620 (packedPaletteRows 0 0x0),
    share 0x5361474230a915879857063a246a238a07343457968962191804520 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4144 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4144]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4144] tree4144 (by decide +kernel)

private def tree4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x52a438928409750665a390431a728197706845674a9921312851630, (packedPaletteRows 5 0x15c002a1054881a2415110)) [(0x72809493438a065967a255312a748517865740a7629921312401630, (packedPaletteRows 3 0x2e042a4415110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78943270a56541a9139686a832567960584791a8764580312247130, (packedPaletteRows 4 0x4d0054808a2405102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a502524a91409363694713a52848776584038a6479932113705620, (packedPaletteRows 3 0x550122804b102)) [(0x974532a6834601896750a2935489a4850746a129657451312802130, (packedPaletteRows 3 0x3f001ea00d300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90263847840a98035376134527a697a5865740a9541a52112192830, (packedPaletteRows 5 0xda007c40260412900d280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x729a1526874537809a345219a6845646891738679a4840132012350, (packedPaletteRows 4 0xad0036200a8055204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35104a67895563813a26a71940848380745348953a2961226207510, (packedPaletteRows 2 0x1f1015810)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4097728683a570a43a652528931641348649704673a9a1215501720 (packedPaletteRows 2 0x1b1015420),
    share 0x75a9297937143680814a6a56208974568a544283a71683112042390 (packedPaletteRows 3 0x2d4016900b402),
    share 0x2a9746365186540958a9383a4277987058469465a71840312271530 (packedPaletteRows 3 0x5700069015404),
    share 0x78a903794528159a2a765732049465a64058398417a461213083120 (packedPaletteRows 2 0x17020b480),
    share 0x52393427620479978614a93826585a7568406a79451a60113153720 (packedPaletteRows 2 0x130205420),
    share 0x2856131a480395a9748647a502145676845953926784a0132276310 (packedPaletteRows 2 0x271013420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x348379625646a20962a8779308451a087195915487a571423013260 (packedPaletteRows 0 0x0),
    share 0x3847a16655017465897049a32814988709a69a35867791223203510 (packedPaletteRows 0 0x0),
    share 0x53647741aa9386368190975a2148438064734a95378981225205610 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4168 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4168]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4168] tree4168 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x35862a573404136a6797a28469549a788795a041973952112082160, (packedPaletteRows 4 0x6d00560416810d208)) [(0x76348496010a87355a714930a269a65487064515498592312281730, (packedPaletteRows 2 0x2b0815408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8205638526408974783719562a91a9745605367418762113a03420, (packedPaletteRows 4 0x4c201e04228089204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6582aa359734197a386724365976587650488412659a90112082130 (packedPaletteRows 3 0x16800f0809402),
    shareMany (0xa8624a9897371556395208a473457640a8967182693690112342150, (packedPaletteRows 4 0x2d002e0422810b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x9327584645037a98a636a902318859a470864567a54a52112102730 (packedPaletteRows 1 0x7408),
    share 0x5423754a6736a10935609862574679a5987aa189243972114032160 (packedPaletteRows 2 0x138011410),
    share 0xa3490272a58791a07656583492a18476854045a3761582113063720 (packedPaletteRows 3 0x1f001b0213440),
    share 0x79245836a00841937565304a8857a66085474192576a92112672130 (packedPaletteRows 2 0x268113404),
    share 0x79a5523871486917926490a38834756087454528617a90312642130 (packedPaletteRows 4 0x2c084d02268093402),
    share 0x43864379951a3868a7a235049a94868570466a17428592112067130 (packedPaletteRows 2 0x1f0207408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6a5975381404719697a4083a54381280a3673864952931225208610 (packedPaletteRows 0 0x0),
    share 0x79340a665749806548a32796168a524185709213475a71223013460 (packedPaletteRows 0 0x0),
    share 0x24a7563a75a90263883549017918360978a6482673a671524014250 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4256]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4256] tree4256 (by decide +kernel)

private def tree4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3058867a45621a439415469780a4a7958709633a672971212208150 (packedPaletteRows 3 0x56201b0815408),
    share 0x78937a2547a45960356980251345a648617a42839763a0123182750 (packedPaletteRows 0 0x0),
    share 0x3524957912650748a8406498a237a3830a574836591971216601520 (packedPaletteRows 1 0x7880),
    share 0x371743456124098aa53657912698a393654aa849273580127206410 (packedPaletteRows 1 0x11402),
    share 0x7365434a9235788679824a0136a85480764527a8596a40121162730 (packedPaletteRows 3 0x4e040e9007408),
    share 0x3246877375036a6595179a2489a2588941304583196680126142370 (packedPaletteRows 2 0x2a8105402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x35a24906256417a9a48730485491825680199867352871237013640 (packedPaletteRows 0 0x0),
    share 0x52944576326a087653581904a893650a89174178926671234013250 (packedPaletteRows 0 0x0),
    share 0x06a517834250679458731549a37981948a607a649825a1232203610 (packedPaletteRows 0 0x0),
    share 0x59847a360573684856210a49746a52807a953a51248981231201360 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4384 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4384]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4384] tree4384 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    share 0x6a328a3794a856709483679610a2556473a45374198841012251360 (packedPaletteRows 0 0x0),
    share 0x86704392345a782032a6735a864a817394804a68197641216051230 (packedPaletteRows 2 0x27100b840),
    share 0x92728a487171649354686a91503a9865587434679a26a1032302710 (packedPaletteRows 1 0x9880),
    share 0x24a6a79301652a7839517943802a79846745418579a893012241630 (packedPaletteRows 0 0x0),
    share 0x3827066a943781a65392594a3016489a754642957688a5012142730 (packedPaletteRows 1 0x13840),
    share 0xa8538247376a9057863093671547a14892a8152894a642416051230 (packedPaletteRows 3 0x56200f0813810),
    share 0x93565926a774068334a15283459572498a67463791a871021102650 (packedPaletteRows 0 0x0),
    share 0x46923195830876815673420a159a769459366924a37531782a02810 (packedPaletteRows 0 0x0),
    share 0x15396734498a203a6870a713865798432794842a159642516051230 (packedPaletteRows 0 0x0),
    share 0x65a9358a839564a637994713208637824a56258167a471021201530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4612]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4612] tree4612 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x437a94590a9856313286483253687468504727154a9851012267130 (packedPaletteRows 0 0x0),
    share 0x23890aa59765311a3564763823698a7860456147829894012247130 (packedPaletteRows 1 0xb880),
    share 0x79a40559a26381271383527496a897587046816749a983012265130 (packedPaletteRows 0 0x0),
    share 0x6784a50741295819263948635783a685604726574a1543021197230 (packedPaletteRows 1 0x15880),
    share 0x435756a48304325a9876941722781991a538361a985871026206340 (packedPaletteRows 0 0x0),
    share 0x5390187678629aa432852490789a744a5398387a456642161051320 (packedPaletteRows 0 0x0),
    share 0x6a8964a393046559a425618278753a45873a2475983371021201460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [140, 2308, 4624]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 4624] tree4624 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [140, 2308, 6208]) :=
  from_hybrid_multiple_tree 1 4 [140, 2308, 6208] tree6208 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2308] [4114, 4116, 4132, 4144, 4168, 4256, 4384, 4612, 4624, 6208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4132])).mp certify4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4144])).mp certify4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4168])).mp certify4168 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4384])).mp certify4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2308, 6208])).mp certify6208 ht

end E19OutsideGapCombined4

private theorem E19OutsideGapCombined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := E19OutsideGapCombined0.main E19OutsideGapCombined1.checked E19OutsideGapCombined2.checked E19OutsideGapCombined3.checked E19OutsideGapCombined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := E19OutsideGapCombined0.checked
