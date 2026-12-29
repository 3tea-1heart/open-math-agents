import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2308_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x489195a6053475a761267984b2a35869067238957613214402310, (packedPaletteRows 10 0x22a0014408a1045022e21150c0585014242a1047024)) [(0x430148baa58929ba312958b765a79b05a875b9345613214204310, (packedPaletteRows 10 0x2b080d4083a0204841e408d108782254108a0605012)), (0x458781b90563793b5a30a284679a06987127b6492613224401530, (packedPaletteRows 12 0x5a402d01168053220a90244809e240d108b8605c24061055044))] [exclude, color 0x459748a915a60631952a4782738537867529336013246012540, exclude, exclude, exclude, exclude, color 0x49654ba6523b73265879a3a91579862b9a864b6013214014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4813582a076a269b659b403873696785ab49a5215613254014230, (packedPaletteRows 11 0x45201e811140219100c81022807120b88104112e084d012)) [(0x438a640b15771b3995720836b8964908b29176845623165024130, (packedPaletteRows 13 0x13810aa801d0222600f220a8a054482a2215108a8810c30260a0f024)), (0x43174a6bab72ab59b5709428893087913956128a5613245203140, (packedPaletteRows 14 0x2f020d4800a021d00a6404f12078843c409a180d0a0684804112e0297012))] [exclude, exclude, exclude, reject 43, reject 43, exclude, reject 43, color 0x8467348084b5a272b17a63839656874072b65a6123152051430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 43, reject 43, reject 43, reject 43, exclude, reject 43, reject 43, reject 43, reject 43, reject 43, reject 43, exclude, exclude],
    color 0x8352047417692097a3272568a45a9a8935064a756413186051320,
    color 0xa3581a9526708428357417365947696a476a48929601223401850,
    color 0x3968470a27508946585812364a6a9576028a65390914213312740,
    color 0x231a59798845a043877a20696740687a47246a384615312012350,
    color 0x92a0735314568561a787469a03a72609782978654512135802130,
    color 0x496575461528427938380a65718a948a91862794a702113306250,
    color 0x8796a24157a843185734596228650794846938519402113306720,
    color 0x3058794664837a76542917a5039a8520914492584112613302670,
    color 0x40673465a895451976925a738a297a64028497366712113302450,
    color 0x6a398566054272892910358748a70a954395746a5412113703620,
    color 0x906532947a5418766a704583786897652251a739a512143302140,
    color 0x9410748a57309367522691304a689708645264a8a413221561730,
    color 0xa0893a8243a90716855462791346587402935a683511253762a10,
    color 0x789479a1053a426a57a418799a432768015836925663125021340,
    color 0x3256397886470649947a0253a980a817651246984711234052130,
    color 0x93807486a94526872417390a4a9608745743a268a711223503610,
    color 0x87926415a503432587534096719a508724a178924762113306850,
    color 0x2a3465910753884673658a904217896a7728a6915634125021340,
    color 0x3076271559684916a88456738a4498052285973175a2113302960,
    color 0x6952461683054178098a35747a9479a623248761a852113302650,
    color 0x315a948462a7356808719654697a27093286517a5642135031240,
    color 0x57084232930682873669a5712479a46879065743a614115305820,
    color 0x458a69029a78418436284709657946071612583a5633215012340,
    color 0x680a565679384915484309715a984a0723a427681422113702650,
    color 0x78856415037a434587a03651a9240682761a78249422113306850,
    color 0x7a23768593086547069a1253a695807646475a184811243302790,
    color 0x687458565741943734256198849279860916283aa902113302750,
    color 0x4539677a1891952782394a0654a078645a8431576726123053120,
    color 0x923703a64897a456519a047845687609228147366415321021350,
    color 0x24895407a5369315a4923a7868746a8707a982455613215012430,
    color 0x35a48982630672a5749106a39a701789524659785613254014230,
    color 0x8475293548a96734648a0795a26036781759a8625613215012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_2688 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 2688]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 2688] treecertify2308_2688 (by decide +kernel)

private def treecertify2308_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x652809441038a3163875a06574978746018a9284a412352172350,
    color 0x3956148a583840792a761934256596a5973452a64701217203810,
    color 0x3985687246356a4079a8029574a53469a72a59864711217012830,
    color 0x483867209147549867a35076954596a482a98634a612312052310,
    color 0x74962a13284406762875804a59a350658475a8935811321703620,
    color 0x37549861563645a25719a07826893a983638a2744701217203510,
    color 0x39147892546623a56347869a65a87a194a3258474701273018260,
    color 0x3405971634a40325a36828579489476a89089a566711275201a30,
    color 0x36544a361775094a78636584148230697951783a8702125921340,
    color 0x739504238a587a0635879634a93458670216854a6912112072530,
    color 0x37a4469598643956a3270a54528135a898a352966701216012340,
    color 0x37644946958507aa576220a7489850a86956a8295711231201640,
    color 0x32963a05628450aa935857896487a5910148973a4761214012360,
    color 0x36a6534589247809a742473814a738a1959273168701256016240,
    color 0x3796932537840565480a6429a474a57635684a976711219203510,
    color 0x3745a3642a6892568397685aa6714837083257a45701215014260,
    color 0x946639a38754706725a42370893a8064935942368a11221051470,
    color 0x34685725317460a573a9a49086981a94719867326701256241350,
    color 0x37690a25a314960569345178847a3287648726396702159182350,
    color 0x7499633a74048515a88a4967a9763872021786955612125023140,
    color 0x36675154247a98956aa496879a858704313847524701231231560,
    color 0x366a1589249607589654723aa3894183087314a94701257231650,
    color 0x3864590475254a99847367018aa987a205936a755712116026480,
    color 0x94a836247903658a4573629a417a43760327a6985615215012340,
    color 0x3a4583457876092256199076a440475a8835a1421761213203560,
    color 0x3659a80631a49587395a04388467640292894a164712125026130,
    color 0x37548914936752381a60a82794686a394a7432895701217204310,
    color 0x3644536775468279811094a589a98a067a6879135702123123640,
    color 0x354345a796782746a3805942a8413908a25a78366701216215340,
    color 0xa355879471018158960923a469a7405a883a45974621342203510,
    color 0x6750143954978248953687019a6a8267987356244612314023510,
    color 0x9518258484573a7526374a096a9069a4174a61984612327301520]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3088 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 3088]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 3088] treecertify2308_3088 (by decide +kernel)

private def treecertify2308_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x387497a2765084632198564397546a98740a92864612531105230,
    color 0x85a543914260752671a7810964946948567853427631227083510,
    color 0x59a46484a2905856372913764887a6570387956a7613213012540,
    reject 43,
    reject 43,
    color 0x392653865436aa74918450a7961648a237a928414702159103250,
    reject 43,
    color 0x82a73655490465739a9412a3786a8756840942564a13112072530,
    color 0x321443a6785098627a547863a959a6751789652a6701234014230,
    color 0x284891767a7293956103a582356096a47a6548395714312206410,
    color 0x47658a461755917a23490568956a82967163987a37021a4024150,
    color 0x8529343a2605468795a4916873978765840489624611231072530,
    color 0x3496a4058a78356172247506a991530a8a2837518761224014360,
    color 0x3414a875929408257663945aa7965a8972635a785701263013240,
    color 0x3095482651a3773864a07395836567048786a452471124a206130,
    color 0x8625293a1751935892a8340645a07684554a8961a973112062730,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    color 0x316958537012a94764923a85a87475980561a9478702136426130,
    color 0x366875494a895a4124a86097a7519708383192755701236236140,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    color 0x436565a1189a72488350974698a739052218735a5702174423160,
    color 0x735a490456569894573208a66a74670a991823472612312013450,
    color 0x43501489690276a3a4927581768857a909a857365612314024310,
    reject 43]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3136 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 3136] treecertify2308_3136 (by decide +kernel)

private def treecertify2308_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x3529098714a67094a63536a897814a84520a72486412136051230,
    color 0x1984246493570a71358782a5496a95a86a6783915602317012340,
    color 0x6208347599508664574a72981378656708951246a413234102530,
    color 0x582705a7698435684a4a9607628a9307831478624613214012350,
    color 0xa08652a9345687641a283547093496907818974a4511325703620,
    color 0x53486899a6452165a77a0318922547645a9735848901213203610,
    color 0x54367a864405a2513773028996408574681a6534a312123708520,
    color 0x867a47960453738564930825a15482a097692a64a612113302750,
    color 0x143797587450a839645a4281a98012679286a3975662315012340,
    color 0x14670738742869a435a4690896aa8956181295a75623217013240,
    color 0xa38779656059512625103478468079846683479a5812123403920,
    color 0x39047859210488315a75163492a266875404276a4916231507830,
    color 0x538a8769a84907a54293210768507459a49638752611223053410,
    color 0x32a4a796584978596a96240379508564747832a56a11213302810,
    color 0x3626347a85490a89a4590367528071a68987a5124711234062130,
    color 0x94a55479864197a226731a086a808674553876298a31213205410,
    color 0x643a847a547682a73435287906861036981956349811225501a70,
    share 0x927763a284395156a94a8916036a4764539584a25601213402710 (packedPaletteRows 8 0x8c205e042ea017440ba105d040a8117402),
    color 0x87aa69943948525837402a7969408764541678a35712123301820,
    color 0x7240a947651899788253604aa7396802738651795613125023140,
    color 0x43929675a8058736681a0942a54078645864759393121230a1720,
    color 0x67569237084156a74a29165889458764024a7893a801213352710,
    color 0x3566829485307a57960493a12824376a435843674712198051620,
    color 0x4279568905746398a461240795a47386a76532a85613215012340,
    color 0x3852874606a35a74585a9041739709426941a7826412123301850,
    color 0x137256840438a7694552709a69a9a8516a1593685642317012340,
    color 0x38579663065a173a246a5079938a723484a127835712145042160,
    color 0x93a537a98462619583042197478086745798a4566712123503a20,
    color 0x14273965a988534a0765824978a91806aa9657315624315012340,
    color 0x7a43452895a07817a9529083697081647429861a5613235012430,
    color 0x7250a469480a5632346158a75979876104186a298613234019230,
    color 0x75878605a47298343410629a96aa0986764a19284613231201530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3200 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 3200] treecertify2308_3200 (by decide +kernel)

private def treecertify2308_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x39587a8202145627874a6383609a54792a948765479641136051230, (packedPaletteRows 6 0x278013420a8840430160885024)) [(0x357250378214469a09a823a864975748a295406a972641136051230, (packedPaletteRows 3 0x46201681110c0)), (0x631490617592982402783a340a6598a750674887546a71231581230, (packedPaletteRows 5 0x9a003a404c5026088b024))] [exclude, exclude, color 0x3095a76874662541a49829a305482830a67735899521175108620, exclude, exclude, color 0x3096458561a7a643739240a7964868370a5a53429721112205360, exclude, color 0x92373a2721a85674a468580463975948a25785926401136501230, color 0x307161a564875283a978695a03493830a54834299421261501260, color 0x529101278423a07a496a574298876948750697a86431351051320, color 0x537118a24028937634995607424a69476589a8676421351051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4114 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4114] treecertify2308_4114 (by decide +kernel)

private def treecertify2308_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x14782294346a9530878359815724665aa961a268579560317012340, (packedPaletteRows 7 0x4e10128409408791014420e1055042)) [(0x9682a328731546390893a67496a515a756741745982a50112042830, (packedPaletteRows 7 0x168013080d4086a013ca00e210f0a0)), (0x1254993a734638940675894627851a8618638a35279560215012340, (packedPaletteRows 5 0xf8802a043ca0124413108))] [exclude, exclude, exclude, color 0x387a4297219820168a75328a6994556746a348515940113063720, exclude, exclude, color 0xa769257893527a048a61248a57546938141827396830412019350, color 0x38954279813530178a526987434a956747425681a660112042530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4116 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4116] treecertify2308_4116 (by decide +kernel)

private def treecertify2308_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7982951445a60429878393a40817686a076565a7239a11213305240, (packedPaletteRows 6 0x1f10078109a042cc016210d102)) [(0x71924457a836052a483259165078a546a97437a8962866312019350, (packedPaletteRows 7 0x16802b100340298882440821807042)), (0x269974527a35a42068694061a7892546a485378a954851312017360, (packedPaletteRows 3 0x1c80821207042))] [exclude, color 0x45689726674151488a39394a27a7805761a795389202123306140, color 0x43998685a4687209a4987312a546a6457607a3585612113073940, exclude, exclude, exclude, exclude, exclude, color 0x629373474058695682417058a9546a97681276539a01213813240, exclude, color 0x76363588a1598764a94798a2015490756a9376251542113203740, color 0xa58939556731897a4342a3670883a07656287a499612124405130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4132 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4132] treecertify2308_4132 (by decide +kernel)

private def treecertify2308_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x52197a46637538650a83945a0877980839768327a49461214012350, (packedPaletteRows 7 0x4e800a9005408998054502a210d082)) [(0x52167948a27334570a95889405a86208297673a6982461314012350, (packedPaletteRows 4 0x5d0056201a5013108)), (0x521378a5925804376469a894275a76682970769438a461314012350, (packedPaletteRows 6 0x2710054082a0104502221010c0))] [color 0x5630837279144056896aa46987498923870a74358721115503260, color 0x5a12494a73597682956a873065385368962738944601214013250, exclude, exclude, color 0x30457637a8461543a68262079843a89a034785a39221521107560, exclude, exclude, color 0x30467645893652a1359aa58270485870463a86949221172108650, color 0x5217869a3850873454a94927659a54980738426a4631217012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4144 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4144] treecertify2308_4144 (by decide +kernel)

private def treecertify2308_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2a385392761474636597a4a23890198a0678457a486195112052730, (packedPaletteRows 6 0x234009810aa0234880e2407108)) [(0x28449732357676049a561182390a769405784618a94a65112082530, (packedPaletteRows 5 0x78808a1045021e21070a0)), (0x20a365414529457669487a81723058369708266a984711321803950, (packedPaletteRows 4 0x59805444162115090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4162 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4162] treecertify2308_4162 (by decide +kernel)

private def treecertify2308_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4529a376738173861a89528430a9669a674581259a7a60142042130, (packedPaletteRows 7 0x2f0027400b408389014440e210f0a0)) [(0x61385392a971768598a732843a0957a6574642658175a0142042130, (packedPaletteRows 6 0x1b10058101a104c880e2115082)), (0x42a135869715237889a363842a09767957467682a15a60142045130, (packedPaletteRows 7 0x4e200a841328019102c420e1213082))] [exclude, exclude, exclude, color 0x92638957a8415694a985830a7241534467572689a710271102630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4164 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4164] treecertify2308_4164 (by decide +kernel)

private def treecertify2308_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x21348a503769549a896754713826a85078467856129960132241530, (packedPaletteRows 6 0x68115300490154482a20470a0)) [(0xa972863535a060a45678192408348905684774a2956841132172530, (packedPaletteRows 5 0x5a003c404d08268089108)), (0xa2638749491043671a7363925a887a5068476842591970112582430, (packedPaletteRows 4 0x2e0056800e500f102))] [color 0x39248a80749537a7a6356132895796078456259a8910112562430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4176 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4176] treecertify2308_4176 (by decide +kernel)

private def treecertify2308_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x752a6482594394609a53124130a7883906784578a59186112072630, (packedPaletteRows 7 0x56800f080b5005a044c882a4089108)) [(0x4273554268a083a97a96392173568a696587409685a891112072430, (packedPaletteRows 5 0x7a004c20045016240b108)), (0x5a88434569a9a274639a5497123081590678451265a277132081630, (packedPaletteRows 3 0x55022a808d220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a73296754963936753214980a485608745428a77a01112542630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4226 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4226] treecertify2308_4226 (by decide +kernel)

private def treecertify2308_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x29a4652941389435a3879362a013760576486854a79177112082530, (packedPaletteRows 5 0x118409a044d012a440b120)) [(0x3625493861225749197a5a896028a20568477435861a94113073520, (packedPaletteRows 4 0x6a103502262113102)), (0x374162a02189a5766259779483a486507846a693541890123341520, (packedPaletteRows 3 0x3d021e8055202))] [exclude, exclude, exclude, color 0x73408692a46298162537240929a607845983764a4951113503620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4240 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4240] treecertify2308_4240 (by decide +kernel)

private def treecertify2308_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa067891449a42a7839829853607356870641546273a611512205490, (packedPaletteRows 3 0x3e80262813108)) [(0x847390372902518462573249a089825087466a14795a41163563120, (packedPaletteRows 2 0x128107202)), (0x614354272965936459a23819a077a806874597a3184a78123051620, (packedPaletteRows 3 0xd02126009108))] [color 0x358646a27976103983094576824a98279433184a9721125045160, exclude, color 0xa16474a498527908129365479577056486a98712850313226a130, exclude, exclude, color 0x24739055145936828a389a42071a857467893a418406123671520, color 0x5234095980a7142627a425084a870854665134879831163763120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4256 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4256] treecertify2308_4256 (by decide +kernel)

private def treecertify2308_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x48598a253466097326932904a715780678456a47528291132105630, (packedPaletteRows 7 0x45082a6013204990154480e2215108)) [(0x68aa443929897292651271304a876a0578463458a69185113063520, (packedPaletteRows 5 0x11408a91014842a4089108)), (0x75236879985430a98574812a0739a306784524a6159156112042630, (packedPaletteRows 5 0x7a005a042484222105102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4288 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4288] treecertify2308_4288 (by decide +kernel)

private def treecertify2308_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x69139644370753082568a0841a2935a780764525647a71221851630, (packedPaletteRows 5 0x98809a404d08268113404)) [(0x5276135496a7a842398750312689aa58807645a9754961231401730, (packedPaletteRows 5 0x98802a1015021a4401210)), (0x82a0546369441075637585382a791a7975864069284941231102630, (packedPaletteRows 1 0x5408))] [color 0x361687547aa9342258a37a0139868a94675948729801251201430, exclude, exclude, color 0x76817443052a93956856193a87948857640a86744921231051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4354 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4354] treecertify2308_4354 (by decide +kernel)

private def treecertify2308_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x90374494795a87625a6813218a657586a9206837a49162113203450, (packedPaletteRows 3 0x561002880f204)) [(0xa1208464987630a239a8656723a9157698409a57148852113307420, (packedPaletteRows 2 0x131009280)), (0x9724547a496360856a831831052a9506a947189a7465a2113307420, (packedPaletteRows 2 0x1f8011810))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4360 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4360] treecertify2308_4360 (by decide +kernel)

private def treecertify2308_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x13278698594947a045673742658a8461589a2a35769560312012340, (packedPaletteRows 3 0x4e100e880f204)) [(0x9481690631402569a3527a780498a75078462694571743132281530, (packedPaletteRows 2 0x128115220)), (0x872939a65a45780331569936048a470586474625791162112082530, (packedPaletteRows 2 0x1e8413204))] [color 0x2363589415897037a4687260a9a97087423437656a14126021890, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4368 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4368] treecertify2308_4368 (by decide +kernel)

private def treecertify2308_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x304566787944579689261238a0595aa308477a84319281221103460, (packedPaletteRows 3 0x2ca016408b202)) [(0x3097a638679673a4a655820731445898403a2485a96a51221108970, (packedPaletteRows 1 0xb210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4384 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4384] treecertify2308_4384 (by decide +kernel)

private def treecertify2308_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4829aa3365853757689a79421037450678452159a48186112042630, (packedPaletteRows 5 0x13a003c404502264085202)) [(0x51449389a8176567a5338a27409794057846826a791a22132061530, (packedPaletteRows 4 0x5d001e04068109202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4416 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4416]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4416] treecertify2308_4416 (by decide +kernel)

private def treecertify2308_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9245a18763a5a609897540183957a356479862a4836681321021450 (packedPaletteRows 3 0x17001f1005420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4610 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4610] treecertify2308_4610 (by decide +kernel)

private def treecertify2308_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7398a5786491384a673952a0631984a6674552a8764950152102730 (packedPaletteRows 3 0x16040e9007408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4612 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4612] treecertify2308_4612 (by decide +kernel)

private def treecertify2308_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a922349615652a486a57a873024790587465476a89741132081530 (packedPaletteRows 2 0x2a8115404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4624 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4624] treecertify2308_4624 (by decide +kernel)

private def treecertify2308_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7385643897a0417658442a8905796a2968a3a275196561125023140 (packedPaletteRows 4 0x3e001d200e8107402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4640 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4640] treecertify2308_4640 (by decide +kernel)

private def treecertify2308_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2474a39690516a5268739a7284178465874096374858a1123053620 (packedPaletteRows 1 0x7810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4736 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4736] treecertify2308_4736 (by decide +kernel)

private def treecertify2308_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4723a5619854939357a3a972801a8306874525a8764186112042630 (packedPaletteRows 2 0x1f800f408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4864 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 4864]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 4864] treecertify2308_4864 (by decide +kernel)

private def treecertify2308_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa309563427886a296928a258a410772930674947653981115503620 (packedPaletteRows 1 0x9880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5122 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5122] treecertify2308_5122 (by decide +kernel)

private def treecertify2308_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x722a3946517863595637894a82301a78674518964a7480112502630 (packedPaletteRows 1 0x13810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5124 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5124] treecertify2308_5124 (by decide +kernel)

private def treecertify2308_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5476253478a39a40625798369021a8078645a3491579a1123068420 (packedPaletteRows 2 0x171011810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5128 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5128] treecertify2308_5128 (by decide +kernel)

private def treecertify2308_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa44932a9813879067658a6240396a908654727854a1155112072830 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5136 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5136] treecertify2308_5136 (by decide +kernel)

private def treecertify2308_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x43768913589680475640972561325a96057a5a87294a71231402830 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5152 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5152] treecertify2308_5152 (by decide +kernel)

private def treecertify2308_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7a246291983547597a642683a019580768458157469a83112052730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5184 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5184] treecertify2308_5184 (by decide +kernel)

private def treecertify2308_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x82240a8906702436758a53147927495768404897a569a1132561830 (packedPaletteRows 1 0xd840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5248 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5248] treecertify2308_5248 (by decide +kernel)

private def treecertify2308_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x17389654a04379417537254a0688949a5861a628759562312012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5376 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 5376] treecertify2308_5376 (by decide +kernel)

private def treecertify2308_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5326395a487052797684543608987a9a4617619824a471213013250 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6160 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 6160]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 6160] treecertify2308_6160 (by decide +kernel)

private def treecertify2308_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2446065953a5a8812346389704aa797a80913918275571236016240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6208 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 6208] treecertify2308_6208 (by decide +kernel)

private def treecertify2308_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27963455409a87567188410a239a967086454827a56651213302710 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6272 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 6272] treecertify2308_6272 (by decide +kernel)

private def treecertify2308_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x53476a589960a3764820497512a2a181049634a9678671257201350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6656 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 6656] treecertify2308_6656 (by decide +kernel)

private def treecertify2308_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x54349a672052a3983754368509a75883a1672a76981671264014250 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_7168 : Classical.choose (branch_form_goal 1 3 [140, 584, 2308, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2308, 7168] treecertify2308_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308 : Classical.choose (branch_form_goal 1 4 [140, 584, 2308]) := by
  apply from_cover_form_goal 1 3 [140, 584, 2308] [2688, 3088, 3136, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4176, 4226, 4240, 4256, 4288, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6160, 6208, 6272, 6656, 7168] [44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 584, 2308] [2688, 3088, 3136, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4176, 4226, 4240, 4256, 4288, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6160, 6208, 6272, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 2688])).mp certify2308_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 3088])).mp certify2308_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 3136])).mp certify2308_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 3200])).mp certify2308_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4114])).mp certify2308_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4116])).mp certify2308_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4132])).mp certify2308_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4144])).mp certify2308_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4162])).mp certify2308_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4164])).mp certify2308_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4176])).mp certify2308_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4226])).mp certify2308_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4240])).mp certify2308_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4256])).mp certify2308_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4288])).mp certify2308_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4354])).mp certify2308_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4360])).mp certify2308_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4368])).mp certify2308_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4384])).mp certify2308_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4416])).mp certify2308_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4610])).mp certify2308_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4612])).mp certify2308_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4624])).mp certify2308_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4640])).mp certify2308_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4736])).mp certify2308_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 4864])).mp certify2308_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5122])).mp certify2308_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5124])).mp certify2308_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5128])).mp certify2308_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5136])).mp certify2308_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5152])).mp certify2308_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5184])).mp certify2308_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5248])).mp certify2308_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 5376])).mp certify2308_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 6160])).mp certify2308_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 6208])).mp certify2308_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 6272])).mp certify2308_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 6656])).mp certify2308_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2308, 7168])).mp certify2308_7168 ht

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7610536a18932520849856329406747945607887259982131471530, (packedPaletteRows 7 0x56802b1015840aa8035022a50150c0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2536497a5758a821487239907436aa48a6924598627460131105230, (packedPaletteRows 6 0xf800b408694034880e2413108)) [(0x592a487a52369831467348907256a746a58394869a7460121105320, (packedPaletteRows 5 0x78809a041c882221050a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3547102186a98536096492478a54856875943063a49972121031620, (packedPaletteRows 3 0x56802b0095204)) [(0x3048651748a97a684379795a308453658029a42a653922121105670, (packedPaletteRows 3 0x1e802b0807804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3099462477581a972319872540658a8560374935864462161105320, (packedPaletteRows 5 0x15a00ac0254882a4095108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x205639a73824a14879321a48a350776479024675296465191105230, (packedPaletteRows 4 0x8c4056101a500d220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x406a38467a25593168a739792a80453270986589537652141102340, (packedPaletteRows 4 0x4c404e10224415204)) [(0x4039a9455726a16388731a287695453692a750a8739652141102340, (packedPaletteRows 4 0x4c4005101e8413220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3077545059386a43719a28470964a68163904596a42962112215370 (packedPaletteRows 4 0xac2046012a8115204),
    share 0x207851945346a896237a8a02764758943a608567a84463121105320 (packedPaletteRows 3 0x1620270093204),
    share 0x3891a8175a397526426a4770436984a96728954652a640131501230 (packedPaletteRows 3 0x4f00229011408),
    share 0x30a45768698776241513893250443a8140397676943922152108750 (packedPaletteRows 2 0x2b800b900),
    share 0x30184921739268a793546a07852586854730a979a53642141501320 (packedPaletteRows 0 0x0),
    share 0x2079893457938167a432a2548095678530a46748597466121105320 (packedPaletteRows 1 0x15420),
    share 0x2398395767258a6137a4285864a0957a4389679a647460121105320 (packedPaletteRows 1 0x15840),
    share 0x417a03843762967258597a24590a6559a3601796a83652114014320 (packedPaletteRows 1 0x15a00),
    share 0x386a0765854956a20236197438a4397958a340748a9921212017560 (packedPaletteRows 1 0x7a00),
    share 0x288a312463959687438a569a7425a794305a6856943460121105320 (packedPaletteRows 2 0x2b4005880),
    share 0x25046387a598017749a279a246856989765a30a8493463121105320 (packedPaletteRows 0 0x0),
    share 0x2593756847840137a469960a2785980a789635864a9463121105320 (packedPaletteRows 1 0x15804),
    share 0x8148964165a30397853629920345a37a07564869824742121501630 (packedPaletteRows 0 0x0),
    share 0x5279063a837685434185a15403946964937028a4197981221026750 (packedPaletteRows 0 0x0),
    share 0x01865721a3654983658738069a449a795430a239457942121701560 (packedPaletteRows 0 0x0),
    share 0x899643426075a01621a53089764576a8172435345a8071229589160 (packedPaletteRows 0 0x0),
    share 0x8137a1659406423a5682309578446978204a36386a7942151701250 (packedPaletteRows 0 0x0),
    share 0x52072479488a36035716386514949a647395a0a9857951212032710 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [140, 584, 4114]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 4114] tree4114 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 43,
    reject 43,
    reject 43,
    share 0x6528a73797902824983836a92159a5a485637037654350141146720 (packedPaletteRows 2 0x130089420),
    share 0xa685976279a78304923864289501a3a434a97647563640121135720 (packedPaletteRows 2 0x174015840),
    share 0x318649757a465483432a6097168255725a30848597a982191021360 (packedPaletteRows 2 0xf4015840),
    share 0x65343484239798a152a67752869879a8907541675439a0126103420 (packedPaletteRows 2 0x1b4005880),
    share 0x37852a77a53594866480189623a493683a9054649a7962121107520 (packedPaletteRows 1 0x15880),
    share 0x5874a36a723698268599170254a49863594a7845673890121103620 (packedPaletteRows 1 0x7804),
    share 0x728a48096513989436a68a7240137aa394768565743460121137920 (packedPaletteRows 1 0xb840),
    share 0x4209371659458147a3568846293077a50786455619a961232802130 (packedPaletteRows 0 0x0),
    share 0x02747306819568a0358179265344798a435760a5347951212642810 (packedPaletteRows 0 0x0),
    share 0x01763706491a53385975a69407243a8954601343598952182286170 (packedPaletteRows 0 0x0),
    share 0x09847658a634a73769456a23981458781925a027594912113302760 (packedPaletteRows 0 0x0),
    share 0x74396476a853493a452a218730668a56098274538699812712015a0 (packedPaletteRows 0 0x0),
    share 0x5430748a007359359879a78432678985436a109a581a91212214570 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [140, 584, 4354]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 4354] tree4354 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 43,
    reject 43,
    reject 43,
    share 0x823296a746497a1763871a84509485a198569578632563012012340 (packedPaletteRows 1 0x15410),
    share 0x65393282875519608614a428079a57397a6891756439a1024417620 (packedPaletteRows 1 0x9810),
    share 0x7318a7534576984a8a639219a805462693579231876564021021340 (packedPaletteRows 0 0x0),
    share 0x78249253598634878693427409a456136a759a37658561012012340 (packedPaletteRows 2 0x2b4015880),
    reject 43,
    share 0xa386824256717949a131259a4686459758605839a47940321105320 (packedPaletteRows 0 0x0),
    share 0x7129346846479a96a5712a7805445a5938168257639563012012340 (packedPaletteRows 0 0x0),
    share 0x98624a007144a3725291a078563345563049a783954791218568210 (packedPaletteRows 0 0x0),
    share 0x42085a7a38656779542246389015797048656391547961321103a20 (packedPaletteRows 0 0x0),
    share 0xa8562785703948713544a301672843709a852649358341612206910 (packedPaletteRows 0 0x0),
    share 0x268a4450383567687599745160a53747892371698423a1021921850 (packedPaletteRows 0 0x0),
    share 0x25396768334a528392a92678014a2775a613671459a481084017520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [140, 584, 4356]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 4356] tree4356 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    share 0x169834aa5736719680574198a48994078a368a67492563212204310 (packedPaletteRows 2 0x1a8115402),
    reject 43,
    share 0x87a69259438147784a212698a0565457693449316875a0321106320 (packedPaletteRows 1 0x5810),
    reject 43,
    reject 43,
    reject 43,
    share 0x24391873850783529087496a14657a9038659a64532561612204310 (packedPaletteRows 1 0xf804),
    share 0x2993834756874a586736210943a37a0768458a25967461012512830 (packedPaletteRows 0 0x0),
    share 0x9502a146843385465720867933a9742930a5a315974591261701260 (packedPaletteRows 0 0x0),
    share 0x4628925734387891a351749a69a38356794069a8472a71012062810 (packedPaletteRows 0 0x0),
    share 0x825676a0434727a493718925695a79a38650436158aa61021931420 (packedPaletteRows 0 0x0),
    share 0x245635639784948a2325a8067a29830549614a67839681017715420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [140, 584, 4416]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 4416] tree4416 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    share 0x69734458a476a768925a10894465928560375289736781321021340 (packedPaletteRows 0 0x0),
    share 0x856a312475839069571024768a37a46807459248a61471312052930 (packedPaletteRows 0 0x0),
    share 0x464897a313506252716580973a9472a5349698627a4671018358210 (packedPaletteRows 0 0x0),
    reject 43,
    share 0x626377aa4529349827305648a8792584a0695924861481031157230 (packedPaletteRows 0 0x0),
    reject 43]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [140, 584, 4736]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 4736] tree4736 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    share 0x15989364762a7324892817405a768647039a5a81796642351051320 (packedPaletteRows 0 0x0),
    share 0x975313641748255a768493680a28540876452645791681032291730 (packedPaletteRows 0 0x0),
    share 0x7648a278a0921484295095683a375290436735729649a1651107280 (packedPaletteRows 0 0x0),
    share 0x72391589a08648527073942513a78460379a957a346a61621403820 (packedPaletteRows 0 0x0),
    share 0x694a7482601551729a28157434a98359674073586a9971032238610 (packedPaletteRows 0 0x0),
    share 0x7527685a4793538a462a48907947830945614526a83381012612570 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [140, 584, 4864]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 4864] tree4864 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 4 [140, 584, 6400]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 6400] tree6400 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 584] [2308, 4114, 4354, 4356, 4416, 4736, 4864, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 2308])).mp certify2308 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 6400])).mp certify6400 ht
