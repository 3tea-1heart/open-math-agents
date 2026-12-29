import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideGapCombined0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2816] [4132, 4176, 4288, 4360, 4416, 5122, 5124, 5128, 5152, 5248, 6148, 6272])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2816] [4114, 4164, 4256, 4356, 4610, 4624, 4640, 5136, 5184, 5376, 6160, 7168])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2816] [4144, 4162, 4240, 4354, 4368, 4736])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2816] [4116, 4168, 4226, 4384, 4612, 4616, 4672, 6208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [2816])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 2816] ([4132, 4176, 4288, 4360, 4416, 5122, 5124, 5128, 5152, 5248, 6148, 6272] ++ [4114, 4164, 4256, 4356, 4610, 4624, 4640, 5136, 5184, 5376, 6160, 7168] ++ [4144, 4162, 4240, 4354, 4368, 4736] ++ [4116, 4168, 4226, 4384, 4612, 4616, 4672, 6208])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] ([4132, 4176, 4288, 4360, 4416, 5122, 5124, 5128, 5152, 5248, 6148, 6272] ++ [4114, 4164, 4256, 4356, 4610, 4624, 4640, 5136, 5184, 5376, 6160, 7168] ++ [4144, 4162, 4240, 4354, 4368, 4736] ++ [4116, 4168, 4226, 4384, 4612, 4616, 4672, 6208]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4132, 4176, 4288, 4360, 4416, 5122, 5124, 5128, 5152, 5248, 6148, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4114, 4164, 4256, 4356, 4610, 4624, 4640, 5136, 5184, 5376, 6160, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4144, 4162, 4240, 4354, 4368, 4736])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4116, 4168, 4226, 4384, 4612, 4616, 4672, 6208])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 2816] ([4132, 4176, 4288, 4360, 4416, 5122, 5124, 5128, 5152, 5248, 6148, 6272] ++ [4114, 4164, 4256, 4356, 4610, 4624, 4640, 5136, 5184, 5376, 6160, 7168] ++ [4144, 4162, 4240, 4354, 4368, 4736] ++ [4116, 4168, 4226, 4384, 4612, 4616, 4672, 6208])
    [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 2816])).mp certified ht

end E19OutsideGapCombined0

namespace E19OutsideGapCombined1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x693247a40958a67a82152630897824a37168044756a081315534120, (packedPaletteRows 5 0x13c00ac403d40268105280)) [(0x56342036a8492a053727210698492a877469358937a081811746320, (packedPaletteRows 4 0x5c4055201a8109208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41259485346523067290378569a89a7a60826938241287311071450, (packedPaletteRows 5 0x15880a94054809a2055082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68254795463146a5a284389717a35976905a197a285a80311037640, (packedPaletteRows 7 0x17002710115008a041482122105082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x562725735834a70a24804863295913a26780519486a481314061720, (packedPaletteRows 4 0x6a045490264113108)) [(0x5a370468442537998a5642930179628a7165087568a381213026540, (packedPaletteRows 3 0x57001e4111108)), (0x58363a7231248705748a41506397649a69a85772698984211056230, (packedPaletteRows 4 0xac084502022207108))] [exclude, exclude, exclude, exclude, color 0x78226547a306591598458312594726a94877834a4806311307650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a282568a53194796755736a163598764802142a968980311032450, (packedPaletteRows 5 0x15c00aa043c821e4045108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5834a471846329a73925604787a2386278a3675921a280115065140, (packedPaletteRows 6 0xf80138108a014c84124107108)) [(0x47386465a5173a392a26403983892a796a259258167280114074130, (packedPaletteRows 4 0xac083d0216404b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x352887935681a5067380642913a493a75a904776a989a2112062530, (packedPaletteRows 3 0x3e202a4809208)) [(0x30a867584527941538a684a9302435a8490537179a5972112206180, (packedPaletteRows 3 0x57001b020d210)), (0x3528a7813659730468904726a834897a73a04564519962116042180, (packedPaletteRows 1 0xb408))] [exclude, exclude, exclude, color 0x356349691805746a4709a6287a354a85473473a58502112273160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36488792402596393a6581270a47615379464a53179962118058320, (packedPaletteRows 4 0x7c403500aa5011202)) [(0x3078876455a13429a3869375a046972a0698456a182952113206170, (packedPaletteRows 2 0x2b0809202)), (0x3688379425276405968072a931417aa930854a58196962116053820, (packedPaletteRows 4 0x5c205500aa4209202))] [exclude, exclude, color 0x3548673a214878344506729aa478976a376591388602115205140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6923a854243697056894856a3a746573a4895189a27780211031260, (packedPaletteRows 5 0x13c009a040d008e4107202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5633846574a2878599215706382a65749a38196437a780211021450 (packedPaletteRows 4 0xac404e04125007208),
    share 0x362847a195806349476093725a8483a77a859479816942112502130 (packedPaletteRows 5 0xdc003c402e101aa00d408),
    share 0x305897a235439618a7567a548097a89603a24162973962114402150 (packedPaletteRows 2 0x2b1015410),
    share 0x65236249a130475a6575741a9a1798789a627452693980413302610 (packedPaletteRows 1 0xb408),
    share 0x64285943a519794282308764a763487a96355863129380112706140 (packedPaletteRows 1 0x13880),
    share 0x563906a7413698973427a8501125387965a3a584729380214425610 (packedPaletteRows 1 0xd402),
    share 0x45a34563723867a69520274681a6a289795a0382459781811094560 (packedPaletteRows 0 0x0),
    share 0x64802a57673a5808942926a5413432732640417a398385118096750 (packedPaletteRows 2 0x2b1005810),
    share 0x63278542992a0635697532a78a9854765a8414a3659480311701620 (packedPaletteRows 1 0x13840),
    share 0x539a62416634984278290537662a3874892a7528a14480115705130 (packedPaletteRows 0 0x0),
    share 0x546757a82759364a9139284079a84668024a41938a6280311361570 (packedPaletteRows 0 0x0),
    share 0x568945642a361852a732a980667985730485312a794280112437160 (packedPaletteRows 1 0x13880),
    share 0x14306a53483a940789685396a9267565a8206925871572411021430 (packedPaletteRows 0 0x0),
    share 0x1468395877360695303257498354a869805a7a29641572411021630 (packedPaletteRows 0 0x0),
    share 0xa35928665480792a5041769237638a65973a1745a98372411041520 (packedPaletteRows 0 0x0),
    share 0x95465780352a9976aa41573687349868a2401a38279472311601250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4132 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4132]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4132] tree4132 (by decide +kernel)

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5922a57434162848a793789267643986390714a7835381015065120 (packedPaletteRows 8 0x9e0036011a8105220290424482a2115104),
    share 0x592676753349568a96a42858153aa4780163432a981381012042950 (packedPaletteRows 7 0x17002b0093404690414809e210f102),
    shareMany (0x34208579843a96713a49046289674868723095a6357862111502340, (packedPaletteRows 3 0x2e202b0093208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5124a2369458979825464578373a4670326939625a1688011701240, (packedPaletteRows 2 0x2b1015208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34708561a264a88976380539439769a85027756429a942114205610, (packedPaletteRows 4 0x5c401e012a8095280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3460565177068989a294a878a37459786a4073a9425942112205610, (packedPaletteRows 5 0x78803c025502164095202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8293774393509a9a862706485687a20a4386796157a564121104320 (packedPaletteRows 2 0x2b0095420),
    share 0x54226139761a35874964a2781759a87804a99358a76683012042310 (packedPaletteRows 2 0x128109402),
    share 0x3426a7450538265934271589687986095473164987a982011731420 (packedPaletteRows 3 0x56202b0095500),
    share 0x8391562431298763aa762914857a730a96849a76835562041104320 (packedPaletteRows 2 0x1f0095402),
    share 0x562747a63429453a2416538a8937230a687919286a7388011701240 (packedPaletteRows 4 0x5c0235081a8113402),
    share 0x742634386523a7a64896587a25a92682905473a4289981011701460 (packedPaletteRows 1 0x7880),
    share 0x359a846784652a5467929743a7a49370593623a6571681012201540 (packedPaletteRows 0 0x0),
    share 0x725a7639a687454536153894725394063a21369871a281018409650 (packedPaletteRows 1 0xf804),
    share 0x76464a5322a69838748a362328a7830925472957431985011701560 (packedPaletteRows 1 0x15880),
    share 0x5229375486a9a584237a6896a972869051744638a75781013403120 (packedPaletteRows 0 0x0),
    share 0x462a70632891135725194385943a324a0597953247a688018754210 (packedPaletteRows 1 0xf880),
    share 0x136a8764a569389254345269a5749aa354783987521872011021360 (packedPaletteRows 0 0x0),
    share 0x93458755439616a786593a48276aa41608926a82917372013042150 (packedPaletteRows 0 0x0),
    share 0x87563954739a53a81612489a8761950638474692753372012402510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4176]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4176] tree4176 (by decide +kernel)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3527771664358a49314620895938614589376a95a83682012042710 (packedPaletteRows 4 0xaa102d021e4415208),
    share 0x5329a7864529174826347091aa187369a7387634a85482014036210 (packedPaletteRows 3 0x4c88224113202),
    shareMany (0x354837235968a62789214a673a9346879a5017a6548682011041520, (packedPaletteRows 4 0x9c081e011e804f204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3428773461a49576148563a796a5156397805a23897682012052140, (packedPaletteRows 6 0x2b00894204a045500a64411208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3526a7985397435a41783697853a967258a01649a25482011061230 (packedPaletteRows 5 0x158109c0245022a420d208),
    share 0x3948a76567947186a625a9814a365245273890879a3182011023760 (packedPaletteRows 4 0x9e002e01168213408),
    share 0x5436a796485775492321a48969678a6723a01235a67a88011031540 (packedPaletteRows 3 0x1604128105402),
    share 0x314567a6695a427899283451a3788579326065a9847a82014023610 (packedPaletteRows 3 0x4e0406840f404),
    share 0x452277863046768a3518a7434a5886974a536a53492980112302610 (packedPaletteRows 1 0x15402),
    share 0x35497768637416382965a146a58945293870183a92778201102a360 (packedPaletteRows 3 0x56012a810b402),
    share 0x3529276561936a45142986a73a46781437a590a8345587012042160 (packedPaletteRows 0 0x0),
    share 0x4335264557a4817936250798aa983679a3642a46793780112602150 (packedPaletteRows 0 0x0),
    share 0x6523a748379678a43526489a1794942378608365a27481015025310 (packedPaletteRows 1 0x13804),
    share 0x564647284950283a529348771a23835072919a25376380116796540 (packedPaletteRows 1 0x15804),
    share 0x5676579a312a63892350647a792614a39728324719a284015045160 (packedPaletteRows 1 0x13810),
    share 0x3647395936548766287514a95687847591307123589182012042360 (packedPaletteRows 1 0x15804),
    share 0x84a9365851965624963257a483968a73a8101a45329472014023160 (packedPaletteRows 0 0x0),
    share 0x2369869554738a15359a86456471a41368903784a92471022012350 (packedPaletteRows 0 0x0),
    share 0x36a69448592497a43610578758469527816aa763829571023013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4288]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4288] tree4288 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x436807a3931478658a9a892056746589275034732a1155211042360 (packedPaletteRows 2 0x1f1015810),
    share 0x2192936a0a34874a2688547019376578a296758426a645314051230 (packedPaletteRows 4 0xac2046042a8403402),
    share 0x3160524849268a7a2537946388976437a0958746951980211571a20 (packedPaletteRows 2 0x171015420),
    share 0x4578796506195436a682a9037a6881430a95294a871951322012460 (packedPaletteRows 1 0xb402),
    share 0x3467578621697a95114039a589a76935a82785743a2950214204610 (packedPaletteRows 1 0x15420),
    share 0x53172647290898a4379468052a7606589a71894173a641234051320 (packedPaletteRows 1 0x7404),
    branch [
    color 0xa488742729360236790671435858a6708495264a6451391051230,
    color 0x77a54280982764952a0a43565946a405389467a88521311301720,
    color 0x9438673628435742072619a84897385609497a3564512a1051320,
    color 0x9a4a7983402463287385106971a021985742947a6415366051230],
    share 0x359686356478527a4391296a4088a3739a255178a93480211201760 (packedPaletteRows 0 0x0),
    share 0x360452a7492673874595a368293a6789a03473864599a1211501720 (packedPaletteRows 1 0x9840),
    share 0x3a8965235236a045704728a194a9785904a64856973961211048520 (packedPaletteRows 1 0x7804),
    share 0x3704693452987a382462857a95a7548973608973a61981211604320 (packedPaletteRows 1 0x15804),
    share 0x35537862a043987a18473529669776948120146798a480215265130 (packedPaletteRows 1 0x15804),
    share 0x7284463903952826a87195360a4a67820497914a268645311051230 (packedPaletteRows 0 0x0),
    share 0x250789349783a66a9126a570346548056279a974518761321104230 (packedPaletteRows 0 0x0),
    share 0x280453940a578759149178a366186758a9407a96842941322302510 (packedPaletteRows 0 0x0),
    share 0x1647950a8293a38477543a069564942705688a92471672311081230 (packedPaletteRows 0 0x0),
    share 0x07568975061484a9323a7619551a4795a8609285734641322302810 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4360]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4360] tree4360 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x74319673a8528546aa19834675a6732567849024875641021051230 (packedPaletteRows 3 0x1f00271009408),
    share 0x5132a6894a7289237927a8456265797468507589361683011051320 (packedPaletteRows 2 0x2b1013810),
    share 0x3492628571a37536916a490823465476a9838693457982011074520 (packedPaletteRows 3 0x5620170095410),
    share 0x92193a8985707a264260798a468205387694874163a641431051320 (packedPaletteRows 2 0x170085480),
    share 0x4a25398586073766509843197a450748925a89462a7562131104230 (packedPaletteRows 4 0xae003e012a900f408),
    share 0x653a764798a25741284905339a829547638a81345a7782011031620 (packedPaletteRows 3 0x4e01168109404),
    share 0x43a927a95213752865247a0893752a9a68573147563891064014620 (packedPaletteRows 0 0x0),
    share 0x64364376514072a5152a048799873678296313975a6a8081a593140 (packedPaletteRows 1 0x5810),
    share 0x365974387839257861279405a26a852a3496916a528684011021370 (packedPaletteRows 1 0x15880),
    share 0x89327369652024538a702965a478057683949386475641411051320 (packedPaletteRows 1 0xf880),
    share 0x569974a57539a78a2185364632a88374629018736a9382011021750 (packedPaletteRows 2 0x131015810),
    share 0x642a785643a3695927350188597a4395687a72a8694381012042610 (packedPaletteRows 1 0x13810),
    share 0x936aa514672848369542a9637765494751a015937a8372013025160 (packedPaletteRows 0 0x0),
    share 0x7394346565876a178869a45a94618517394042a5937571022012360 (packedPaletteRows 0 0x0),
    share 0x58469a97286284316a93047345767306a5988172635972011351240 (packedPaletteRows 0 0x0),
    share 0x9986248479352472768a0595867279a5638447a8361641031051320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4416]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4416] tree4416 (by decide +kernel)

private def tree5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6654457304a73173829930a6284854928079159a857372116206140 (packedPaletteRows 0 0x0),
    share 0x5a04741693651a3a158736049697a8563970484897a471222032510 (packedPaletteRows 0 0x0),
    share 0x58436495037a367820786935174a56987062544178a561221104230 (packedPaletteRows 0 0x0),
    share 0x603a5a93254667289a49827057845a450768a169473572113301620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5122 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5122]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5122] tree5122 (by decide +kernel)

private def tree5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x48a715a66354275896465830a73a5963487141738a9372012201450 (packedPaletteRows 0 0x0),
    share 0x54862479963a987466345180a7a3546a9827a387529371021105240 (packedPaletteRows 0 0x0),
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5124 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5124]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5124] tree5124 (by decide +kernel)

private def tree5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x64a28572539a809163a0458931795747065a7856942172311042630 (packedPaletteRows 0 0x0),
    share 0x53a646a9934615674588a97037380435879279842a5571221102460 (packedPaletteRows 0 0x0),
    share 0x66078453493a417899325407a158758a9061294a758571322012630 (packedPaletteRows 0 0x0),
    share 0x54a78994635a847610395871a627763840923a29486572115032410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5128 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5128]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5128] tree5128 (by decide +kernel)

private def tree5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x68a535a9740536784032478196824a40695a57a9286472117302510 (packedPaletteRows 0 0x0),
    share 0x398a47683a8672519972506a72956540397875a6314561241104320 (packedPaletteRows 0 0x0),
    share 0x83647432082571a026a89754957a87a03964974a831561291104320 (packedPaletteRows 0 0x0),
    share 0x97646a5a3807284085429134a592847359a6389754a952111036720 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5152 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5152]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5152] tree5152 (by decide +kernel)

private def tree5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x57566864308a89a25138697249a34749a530315729a472011231560 (packedPaletteRows 0 0x0),
    share 0x59466a2340a878412258973396756437095aa735416571021136420 (packedPaletteRows 0 0x0),
    share 0x43896a5742429572386150a97863a56409376357489571021136420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5248 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5248]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5248] tree5248 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 4 [140, 2816, 6148]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 6148] tree6148 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 4 [140, 2816, 6272]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 6272] tree6272 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4132, 4176, 4288, 4360, 4416, 5122, 5124, 5128, 5152, 5248, 6148, 6272])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4132])).mp certify4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4176])).mp certify4176 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5122])).mp certify5122 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5124])).mp certify5124 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5128])).mp certify5128 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5152])).mp certify5152 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5248])).mp certify5248 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 6272])).mp certify6272 ht

end E19OutsideGapCombined1

namespace E19OutsideGapCombined2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x623306a4578249a3765959a307878295715802a4786584116021430, (packedPaletteRows 4 0xac4044900e4113108)) [(0x503639248792108a7326648a37546a53724650a9456a88111504230, (packedPaletteRows 5 0x1384029403c42261813048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x652237a368516928456743709829a427783a959a84378011105a620, (packedPaletteRows 6 0x2b10094205a0424820e2407108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x412527034856247837596930a84849a7598062a6359983711061540, (packedPaletteRows 4 0xac0254810a2415104)) [(0x402a9867a43624537652543790839a5610294a9863a287118501670, (packedPaletteRows 3 0x45402a4407120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x523685794021876429479603876a3446850972a748598311102a530, (packedPaletteRows 5 0x158042a045482222115104)) [(0x50326772532149653a6a983047983a9480256747598488111607230, (packedPaletteRows 3 0x4e012a408d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x51232675967a8692543a47658745a98436927087423480911031250 (packedPaletteRows 5 0x1580439101c82224095108),
    shareMany (0x6a397342782159054328562497a286a4754a989a863780111056320, (packedPaletteRows 6 0x2b8009880aa402508224813208)) [(0x54386761362749535a794a92806926837928438732a28011a041760, (packedPaletteRows 2 0x128111220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60997528a7a3016a6483452608746538270459a8579472131192360, (packedPaletteRows 5 0xb8808c024520165013220)) [(0x4059aa6728a301469543264897a465392a567087659572131102340, (packedPaletteRows 3 0x46101e9011240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x306736a5852a6844a74705938495a78913406a84639982112201650, (packedPaletteRows 4 0xac402e102a880f204)) [(0x30679695852467aa93530a78447539871340698a643982112201650, (packedPaletteRows 2 0x2b0089208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x20388582416797931695673086794a9740682aa2974463151105230 (packedPaletteRows 4 0xac4054a02a4411208),
    share 0x53245a683830972967a447a89522986a713486a5976680115401320 (packedPaletteRows 2 0x2b1007420),
    share 0x468930948521a038a3456748a925643a26589095a67a72111026340 (packedPaletteRows 2 0x170807804),
    share 0x507793a27628a1438996058348496798542067a8459462131105230 (packedPaletteRows 1 0x15880),
    share 0x852972784132a74a19407a582a685935a9478695834460131105320 (packedPaletteRows 1 0xd408),
    share 0x51397746258097936a60781a282a412489a753a2583380416624510 (packedPaletteRows 1 0x3420),
    share 0x352a27693427085965744a86293589437a96853758a680111401720 (packedPaletteRows 0 0x0),
    share 0x73484049332a70696572629375aa28a5826940769a4285111051430 (packedPaletteRows 1 0xf804),
    share 0x533a77428620589a236a045379543a07925468496a7488111601230 (packedPaletteRows 1 0x5840),
    share 0x5449a2763658975a643762a49a3742628957309835a380111201540 (packedPaletteRows 0 0x0),
    share 0x3545a79129a367632a4760581a17949635704a48637680212245310 (packedPaletteRows 1 0x13804),
    share 0x5834736035a9279248647a9838a93692786450648a7642111051230 (packedPaletteRows 1 0x13804),
    share 0x935044786641a3536279a7390257a859576048248a7a92111028430 (packedPaletteRows 0 0x0),
    share 0x038364513a0971548a486291764975967a543097468a72512206310 (packedPaletteRows 0 0x0),
    share 0xa3474151496805793a528093486a570682a5175328a372613062140 (packedPaletteRows 0 0x0),
    share 0x064a47381a93239786365790473a969706542824a57465121105230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4114]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4114] tree4114 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a386572354a36297a892168073374296897546298a785011041530, (packedPaletteRows 7 0x5700270203410aa0444821a240d108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3a246364a46305957a15724967869a795843219537a580112072160 (packedPaletteRows 6 0x2b801140889102482124045102),
    shareMany (0x52346a7464673859782130a967958a6789a518a4957983011051430, (packedPaletteRows 6 0xaa0054082a0154809a210d102)) [(0x5234a964845637a5292130a877628a78964587a4916183011059430, (packedPaletteRows 5 0x138106a0415009e410f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3148995a76534257684a2045389435a97893266a871682011201750, (packedPaletteRows 5 0x13880ac083d081e5011208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3425596125a438a6947740a9365839736a181986a72682015702140, (packedPaletteRows 3 0x4e2012900b202)) [(0x3480369532967a8674156a498027a8a058377185243942114205160, (packedPaletteRows 2 0x170215410))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4125a75896723a8964230869796a5475491a3476185682013305120, (packedPaletteRows 2 0x131015208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x312449576685a298374023a9565a877695a88a79136582014304120, (packedPaletteRows 4 0x9c405500aa4109202)) [(0x35267468a563a7a79140593869386479254a8194527782011401260, (packedPaletteRows 2 0x168115280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3726316a759483a4359840a2517518977594868a469482012602310 (packedPaletteRows 1 0xf500),
    share 0x312a77650549816859a840a59233467932164a86237982018637150 (packedPaletteRows 2 0x169003402),
    share 0x36275859463a924a367410a82279a5746293a824679985011031650 (packedPaletteRows 0 0x0),
    share 0x31279657a645838495408612a9342a7a3569859a473482018601720 (packedPaletteRows 2 0x68103402),
    share 0x48332755a743763a9129850649748264975aa169487582011061320 (packedPaletteRows 1 0xd420),
    share 0x542487368693718793a32a49056937a2726518a6987681014024130 (packedPaletteRows 1 0xb880),
    share 0x634763489523a78952612780a937387a694591a8264285011051630 (packedPaletteRows 0 0x0),
    share 0x2647894a6350626135852a789a284974a9238952174580115704160 (packedPaletteRows 1 0x13880),
    share 0x4362aa592657385943278501a5836976a4397298346981011072450 (packedPaletteRows 1 0x15880),
    share 0x5478274350766734132956a48438a9689350a129387980112652140 (packedPaletteRows 1 0x5810),
    share 0x45253a0635a9619787293548a38647768940a278146980112462150 (packedPaletteRows 0 0x0),
    share 0x43a897459586435723a1370a83a469628594165a829972011021530 (packedPaletteRows 0 0x0),
    share 0x7358696523a86542794120a684a93764859318a9547372011041520 (packedPaletteRows 0 0x0),
    share 0x6a39583458974a986239150673657a67a458827641a571022012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4164]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4164] tree4164 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x36287a475693483450482a6194598a79156083a6975982112032740, (packedPaletteRows 4 0x5c203e011a8115204)) [(0x3528679a068435a976a329475476597945a180173a8952112082160, (packedPaletteRows 3 0x56040f0091208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x54389756a47238a356285a90796a756271847148a63380113049150 (packedPaletteRows 5 0x158402c0825020a4811208),
    shareMany (0x3688997602437a32456a704191467429a86345a6892972115035810, (packedPaletteRows 4 0x5c085504164215202)) [(0x362888495a96477560417563aa317634908245a7289952115032810, (packedPaletteRows 4 0xac203e011a8055202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57342796a2594815a64751898a53846270931a38469680211037250, (packedPaletteRows 7 0x1f002b080f4087a012482224087202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x562377544168a58a382907149a258649a37593756a4180211039620, (packedPaletteRows 4 0xac081c8222408f202)) [(0x573287546a389a512457098a28958469a273316427a480611031650, (packedPaletteRows 2 0x1e8113204)), (0x6a2397565842758731960a4942a1546879a24375968280113043510, (packedPaletteRows 3 0x57002a8051204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x36a89843095826754562739a8489a7751a649037a14942112053180 (packedPaletteRows 3 0x57000f008d408),
    branch [
    color 0x648779653a768653a2549307783595321869a5283810214204170,
    color 0x544a637738921987625a940156a7635a89765a433810219206710,
    color 0x5337684624085135462798a2947769345497631a780821150a320,
    color 0x53257944a938349275a816a18756438503a985244807112207310,
    color 0x5465a821069a72a37681591983776548073948a26803412273410,
    color 0x143a587530a64598385a74895726748a976423914720611201650,
    color 0x54735682a548916305497a876a96a9378a9467813710221106250,
    color 0x8568a9325749742461a7037a8965368a947613a86710521401520],
    share 0x36584a370493787695618042aa61782a364948956a7972115025310 (packedPaletteRows 0 0x0),
    share 0x5124a739830a9663745681979624968432a73458a72680215705310 (packedPaletteRows 3 0x4e012aa003408),
    share 0x4728378354a6982a30794266a943965a71383126a85280112607140 (packedPaletteRows 5 0x158109c023d0216808f402),
    share 0x64948732320671689039458a77236585703912729862815145041a0 (packedPaletteRows 1 0xd804),
    share 0x54426798832954327628a3504956a765418771386a9380113706120 (packedPaletteRows 0 0x0),
    share 0x4602378452a3969547358a102957650784a994a7586a81312201430 (packedPaletteRows 0 0x0),
    share 0x542397344273a58753a2869a296896a540371587a94780611601520 (packedPaletteRows 1 0x13804),
    share 0x5692473a36899534270a6186147a34a89765a836429780112204310 (packedPaletteRows 0 0x0),
    share 0x4537295286a46a463109578a92519648705a7348a92280113763410 (packedPaletteRows 1 0x13804),
    share 0x5363864374a96068aa5270839894727a91469125784472115025130 (packedPaletteRows 0 0x0),
    share 0x7358465494623896587a9044a9750523978631867a5672a11021340 (packedPaletteRows 0 0x0),
    share 0x63504653847978524a980319173a8591a03772a9856371422012540 (packedPaletteRows 0 0x0),
    share 0x74a68484205a9572379156865a39a5689740941873a571321301420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4256]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4256] tree4256 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x8971732625384a5a36831648907457a664a7258749a641021051230 (packedPaletteRows 3 0x4f00268413408),
    shareMany (0x35736214168a43845694867950a9a79a35727285a93942018072160, (packedPaletteRows 1 0xbc00)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x41268654230657597a25783a6a85797a948274a2981680311301450 (packedPaletteRows 1 0x13420),
    share 0x34a86127295a1395a561374089746886973a736a849841025096210 (packedPaletteRows 2 0x2b800b810),
    share 0x815923a97368923763178409a76a34687a45a418726645021051230 (packedPaletteRows 1 0x9402),
    share 0x584a75a304729672a4215986362a58678940796831a180311345720 (packedPaletteRows 4 0xac201604228405408),
    share 0x4577968a82349556943a3168702395a77426a5864a9682011021430 (packedPaletteRows 2 0x271015810),
    share 0x6556347972a6859473aa314980584373a982192a647482011021650 (packedPaletteRows 1 0x15810),
    share 0x647835269230a4a73483a2956498367a98241649a78280511501730 (packedPaletteRows 1 0x13840),
    share 0x5aa379033176585642897460386479459a71921854a461022812530 (packedPaletteRows 2 0x1f1007840),
    share 0x63472568492a72a43128037653a26874356a516a439980811501420 (packedPaletteRows 0 0x0),
    share 0x5477686290359a5612316074816948754a29382541a480813327560 (packedPaletteRows 0 0x0),
    share 0x2345354674159887a6968a7049a786693a155817a32671022012340 (packedPaletteRows 0 0x0),
    share 0x6377854954939854624168a074916a6a371532a5769571022012340 (packedPaletteRows 0 0x0),
    share 0x2431a5a5896763a4883947602976a2658391561894a471024031520 (packedPaletteRows 0 0x0),
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4356]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4356] tree4356 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3204645846793078a5359a38126836a5849a2096a87971217021430 (packedPaletteRows 1 0xb810),
    share 0x378a69845847614983704265a31379753a4069695a79a1212502810 (packedPaletteRows 1 0x7880),
    share 0x28513728a63095972a4174a287a928856a743998675640131501320 (packedPaletteRows 1 0x15840),
    share 0x34867923573a487a408962a154859662a4709373694961211052780 (packedPaletteRows 1 0xb840),
    share 0x320658944382748a34679305183659695740288967a951211076230 (packedPaletteRows 2 0x2b1015804),
    share 0x367376521768a8459842a0597978a415498026941a3480213523170 (packedPaletteRows 0 0x0),
    share 0x7892634659702784a031694a584763a52408679a728643511051230 (packedPaletteRows 2 0x271015804),
    share 0x450234a85197a69761286149035735686940878792a672131054230 (packedPaletteRows 0 0x0),
    share 0x2a015467453a607498186a97389571675849a079a82961322032410 (packedPaletteRows 0 0x0),
    share 0x054269483072396a7846713957a56898745a208956a561231104230 (packedPaletteRows 0 0x0),
    share 0x860906432a57672a815a04963a49685734209818497942311531260 (packedPaletteRows 0 0x0),
    share 0xa55496672140437820a6497819487328a50963768a5861321035240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4610]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4610] tree4610 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x1567973879a63238516a28419267458394507639587564021104320 (packedPaletteRows 1 0x11804),
    share 0x56731457428396316823469072954779514297423a5a80818205160 (packedPaletteRows 0 0x0),
    share 0x7627842a4256a359347519678789938250a41a56983683011401270 (packedPaletteRows 1 0x13804),
    share 0x342747856298a348652394a9374576a390588596a17581012607140 (packedPaletteRows 0 0x0),
    share 0x197492788263285a676259162985843657903579418560431104320 (packedPaletteRows 2 0x2b1015804),
    share 0x56247562730a796a43856423546984079531432798a981012a31760 (packedPaletteRows 1 0x15804),
    share 0x819324567940285979608247568a054368a74981635643121051320 (packedPaletteRows 1 0x15880),
    share 0x46812938089634723953047563897aa0678997a5628645121501230 (packedPaletteRows 0 0x0),
    share 0xa35826485a6367915429a7396472850749a6495a781371021104520 (packedPaletteRows 0 0x0),
    share 0x5874689207a5274534127394391683a19465a953486691062201870 (packedPaletteRows 0 0x0),
    share 0x3494a6a3281556972586173875a926975084754986a671023304210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4624]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4624] tree4624 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x78176a29029a836a8813654793574694a825705671a564231104230 (packedPaletteRows 2 0x2b1013804),
    share 0x3562967a426371a935489a207a9738768a417185493180215405620 (packedPaletteRows 1 0x13880),
    share 0x358a783659642a841029374169576748309a42a69859a1212703810 (packedPaletteRows 1 0xd804),
    share 0x247647981a36822a6821a57a8729837940566a43579560351104320 (packedPaletteRows 1 0x3840),
    share 0x85236a987513762138654a94a789724a9680962a587560341104230 (packedPaletteRows 2 0x2b1003810),
    share 0x35837a149803a41421058695697a7623958a986a527680214427310 (packedPaletteRows 0 0x0),
    share 0x1768a43a26599630937851a75a9882697054985a276564231104230 (packedPaletteRows 1 0x15840),
    share 0x5208694738752a1954536701886a59a46079791426a961233014250 (packedPaletteRows 0 0x0),
    share 0x24056930481697a680875399653a57918046789a452851322712430 (packedPaletteRows 0 0x0),
    share 0x396a784350827190289567a42796870539649687531561241104320 (packedPaletteRows 0 0x0),
    share 0x5608a47528904251372694a89a4647395a80915a638642311031520 (packedPaletteRows 0 0x0),
    share 0x8249a67850129351a036897687930249768596857a4563241104230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4640]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4640] tree4640 (by decide +kernel)

private def tree5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x678a6573934052a54784a298649836856a975369a71372011201540 (packedPaletteRows 0 0x0),
    share 0x772489328056a29155a74266a8973a5469784658731561031104320 (packedPaletteRows 0 0x0),
    share 0x4a693553694a48657547923158a7761320989a73681372014201650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5136 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5136]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5136] tree5136 (by decide +kernel)

private def tree5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x64988456536179532534729a867a58184760139a726372013204150 (packedPaletteRows 0 0x0),
    share 0x5a48269443185293a3095286a7599378654a84573a6371021106420 (packedPaletteRows 0 0x0),
    share 0x4a759853869756a6314a7921673a563927804a69528372014204510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5184 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5184]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5184] tree5184 (by decide +kernel)

private def tree5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x337894958a628652a6410a379547937680451587642472011251830 (packedPaletteRows 0 0x0),
    share 0x4a953863547a3971483a7062a938862049a54658219571021162430 (packedPaletteRows 0 0x0),
    share 0x449650294a397822375a86158367753a9840a681439671021135420 (packedPaletteRows 0 0x0),
    share 0x6476345729683a5139860a4a3978954a80277159862872011241530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5376 : Classical.choose (branch_form_goal 1 4 [140, 2816, 5376]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 5376] tree5376 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [140, 2816, 6160]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 6160] tree6160 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 1 4 [140, 2816, 7168]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 7168] tree7168 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4114, 4164, 4256, 4356, 4610, 4624, 4640, 5136, 5184, 5376, 6160, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5136])).mp certify5136 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5184])).mp certify5184 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 5376])).mp certify5376 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 7168])).mp certify7168 ht

end E19OutsideGapCombined2

namespace E19OutsideGapCombined3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x45203965823186769a370a8948365996a32085754a6a82114405210, (packedPaletteRows 5 0x1380479043c811e210f104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x532478a65939527a732463908678a474658291268a7280111046530 (packedPaletteRows 8 0xac4045400e9007408a9404482124051082),
    shareMany (0x412895a78554203a93269370a648037a2984237a981387511041250, (packedPaletteRows 7 0x56201a500d204690134411a204d082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54279a765a31609748a65940889265043a579283741182311032a60, (packedPaletteRows 5 0x158404a0434901e410d108)) [(0x49302874372186575425069a4324a9a6573098697a3588111a03740, (packedPaletteRows 4 0x9e0036011a2805104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31262875459a3a7436789a496257743908628437961480511061350, (packedPaletteRows 4 0xac0254422a2085102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x302638a645819439a574506274a7967942803a739a8972111802360, (packedPaletteRows 4 0xac402e102a810b240)) [(0x357867526021a9395388095a64837569308427a7983962111407250, (packedPaletteRows 2 0x2b0095240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x413782643925467287a572a808a523796a5356a3981380611051420 (packedPaletteRows 5 0x13840aa044c901e410f202),
    shareMany (0x60746a2858930a4a8498925674653427965075983149521311023a0, (packedPaletteRows 3 0x562016804b280)) [(0x307837916564098a954a5473283168974a20465a239952115207610, (packedPaletteRows 3 0x1e012a5011202)), (0x40275a7928a309468459a48674653875a69068a7315962131102340, (packedPaletteRows 1 0xb204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82971478113a945862569075a864356978a49724358640132052310, (packedPaletteRows 4 0xac40550212500f208)) [(0x302974863158a86a2742590a958685a0937663a1598562141104320, (packedPaletteRows 3 0x3ca01e410f202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x35a89758a08156446a37683024397a6427035a75694962111027580 (packedPaletteRows 1 0x15c00),
    share 0x5273478390618a5839a20a769967543a8765a926438644112502310 (packedPaletteRows 2 0x231005500),
    share 0x5073446a383967168a928957019a9a302476724685a642115502310 (packedPaletteRows 3 0x4610270095480),
    share 0x4057238741952679524a8602a567973046856891a37568131104320 (packedPaletteRows 2 0x270095408),
    share 0x53982780167a976436a570441a98925403a87486a52642136052310 (packedPaletteRows 1 0x7402),
    share 0x73a58360582590a7364547986928a4649237804793a081211621350 (packedPaletteRows 2 0x1f1009804),
    share 0x6447313825270499a865139768a623796a48967548a380215501420 (packedPaletteRows 1 0x15880),
    share 0x56a230487321985987a37509669a97245068653a274784113064210 (packedPaletteRows 1 0x13804),
    share 0x63a3a7468527376899204184975a978460a384325672a1512504610 (packedPaletteRows 0 0x0),
    share 0x458577462153aa96862a930283497390a824a328547380116627510 (packedPaletteRows 0 0x0),
    share 0x458374971a092378a20a785982460875a394a641589562131104320 (packedPaletteRows 0 0x0),
    share 0x7405845a2a304619a786259388193757a940638495a372116602410 (packedPaletteRows 0 0x0),
    share 0x740953912268764a87086458a549458170936371549561236903120 (packedPaletteRows 0 0x0),
    share 0x597843a06297884978653044a85365120a373762519972119065240 (packedPaletteRows 0 0x0),
    share 0x0a4952a43978684976517308a53274095a383781459571221301420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4144 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4144]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4144] tree4144 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3a264876a57438895244597139436a5632097818a96180211056240, (packedPaletteRows 5 0x15c00aa1055011e4113108)) [(0x612745785568348947a4a29739438a5379a0283a691380211021540, (packedPaletteRows 3 0x36011e4115104)), (0x64273773259a84564a84152798a943235690788369aa80111052640, (packedPaletteRows 3 0x3c820e2413104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x523746745659037389218507aa943804867293a2984386111024650, (packedPaletteRows 6 0x2702054088a0244841e4115108)) [(0x47309871660745a8562537489a4962856429109538a582113203170, (packedPaletteRows 5 0x7c007a041c842a4115108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x29352491758693359a878a2304686347648a1574869640112052130 (packedPaletteRows 6 0x2b100f810aa084d022a500b208),
    shareMany (0x35a8475396957446a81048352a976362149037273a6972118062150, (packedPaletteRows 3 0x5700168415220)) [(0x9218908746398a5a671754369085a74761059a85a62643122052130, (packedPaletteRows 3 0x55081e4211204)), (0x35a88652976a344956109324a57769721490a647a38962118072150, (packedPaletteRows 3 0x57000f0091220))] [exclude, exclude, exclude, color 0x54736236a79784910a598743a658917a052954a66432114052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23476857275a23a86191096836a5890824965798a45564131104230, (packedPaletteRows 4 0x3a043c881e4101204)) [(0x542718134a650938a676790349a6470751849a92a65642132052130, (packedPaletteRows 4 0x8c405502225015220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x308857a939a465651524a760347638671043a837a49962112207150, (packedPaletteRows 4 0xac402e04225015210)) [(0x3079949322638756a71a536086875a8a2069744a759562141104230, (packedPaletteRows 4 0x8c025504264111204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x827a69a323a98478a4132089765496756127944756a640118502130 (packedPaletteRows 2 0x171005408),
    share 0x20847793a790a65483183269457a58951784a06425a643112502130 (packedPaletteRows 0 0x0),
    share 0x572018134346893a567693074483759761408557268642192052130 (packedPaletteRows 3 0x46202b0095420),
    share 0x30285658346a32a9758197406497a57630294a784a3972111408250 (packedPaletteRows 0 0x0),
    share 0xa350761347989654352a93068783a5892a601796274642114052130 (packedPaletteRows 1 0x11804),
    share 0x53376a6574795398a2442a589061943878a63116983680212201750 (packedPaletteRows 1 0x15880),
    share 0x6485843297520a29a7572134068629056438197598a983117063520 (packedPaletteRows 1 0x15804),
    share 0x632863458540a6529472679389a438a785923493521480711701560 (packedPaletteRows 1 0x15804),
    share 0x54923761376809694a254603767a850395741827489388112052160 (packedPaletteRows 1 0x15810),
    share 0x3676973579a693425425a8106a165414a8037945397580212241360 (packedPaletteRows 0 0x0),
    share 0x67385393a5967524a1280347992a782496508a18a75580411421630 (packedPaletteRows 0 0x0),
    share 0x86032483735a79a789665921a037a386065847496289a2141102430 (packedPaletteRows 0 0x0),
    share 0x0786975a66598338a5413a8094372a5920346765794932111402680 (packedPaletteRows 0 0x0),
    share 0x0767959548363a5815a374809483528310294664a32962117207150 (packedPaletteRows 0 0x0),
    share 0x685952347036389a703971486738454605792aa1985571221401230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4162]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4162] tree4162 (by decide +kernel)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3825375a946752749a85134a66987316729038a6187482014061250, (packedPaletteRows 4 0x9c20560116440b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x49376728a253413158a586a741a47964a0796725983582015036210 (packedPaletteRows 3 0x4f002b0813420),
    share 0x382a475374153a69758538764a6916728039964a182482014062150 (packedPaletteRows 4 0x592054882a4093202),
    shareMany (0x342a37851490766416135896a98575069284852693798201374a210, (packedPaletteRows 5 0xb8044a042500aa4091202)) [(0x39446712a259387536384795a3818527906118a7965682014054230, (packedPaletteRows 5 0x13c00ac204d021e4089202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4127478337252a85653a794a95348654a03236984a1586011021670 (packedPaletteRows 5 0x138049a043c881e4113202),
    share 0x3470968452378a7a32992a4689586468193057673958a2112051340 (packedPaletteRows 3 0x2700170809420),
    share 0x452a9769238a547158a537419842676720481a47892983011036a50 (packedPaletteRows 1 0xb408),
    share 0x314467a5a287537589169481a3a68579306252a7893982014024510 (packedPaletteRows 2 0x2b080d500),
    share 0x31287746549302a986852739673845386a797594361682011051420 (packedPaletteRows 0 0x0),
    share 0x572a37a631921832564258739567645780a386a7351984011046a20 (packedPaletteRows 1 0x5c00),
    share 0x65a477247265a8983654198372a759834690a282645583011031670 (packedPaletteRows 0 0x0),
    share 0x4523a62472368198a653482575739a754039867539aa81018074120 (packedPaletteRows 0 0x0),
    share 0x65757789926a343926a316a84487843590721a84359a82011021560 (packedPaletteRows 2 0x270809804),
    share 0x639487a8724a96329415736a7468256730a9196a258385011051240 (packedPaletteRows 0 0x0),
    share 0x96358274496a81a35a207892374167a29543a982675780118502610 (packedPaletteRows 0 0x0),
    share 0x46a714324876573693269a8732a9259730411a94357988018021460 (packedPaletteRows 0 0x0),
    share 0x145676a8836409923a4596827a3257574a8348a3751372011021460 (packedPaletteRows 0 0x0),
    share 0x93465673874a749a5421856a6879351690872a53869571022012340 (packedPaletteRows 0 0x0),
    share 0x395649436a056843a425891a96488531679a2a87316571022012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4240]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4240] tree4240 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x531a072892854386724784196034968a65079a74965642131051230 (packedPaletteRows 3 0x5620270807408),
    share 0x4085873a51a6722674963298501469759038a47864a963121103720 (packedPaletteRows 2 0x131015440),
    share 0x2319a6270574287a84984a3968697397568a2082467645131051230 (packedPaletteRows 3 0x5620270087420),
    share 0x59178347a6543026a0831a6977659847a602858a274643121051230 (packedPaletteRows 4 0x9e005610269013404),
    share 0x3219a6735602584397831409a9458307a96425578a6648121051230 (packedPaletteRows 2 0x2b1009408),
    share 0x12388405a47676a3987169035578a99a5708249172a643421051230 (packedPaletteRows 2 0x270095440),
    share 0x368315907285464165a547382096549a79612a47896980213273150 (packedPaletteRows 0 0x0),
    share 0x398674a30a45814863952304691a56680493575987a961212702810 (packedPaletteRows 3 0x3e202b080b810),
    share 0x513482970752837342a81a0954a87693750486864a7642191051320 (packedPaletteRows 1 0x15804),
    share 0x37856295042a68487586790134a9737532a9644637a961211045280 (packedPaletteRows 1 0x15880),
    share 0x9503437219567932a3705a9818a673628790544a576562141104230 (packedPaletteRows 1 0x15804),
    share 0x350872427a597684554a63809895736907a82139a679a1214401250 (packedPaletteRows 1 0x7804),
    share 0xa5886417023915361787604938249a5770465a469a5571232204130 (packedPaletteRows 0 0x0),
    share 0x480654973274917a9420a56839561a6725801938a67861233105240 (packedPaletteRows 0 0x0),
    share 0x2301649546837549848035796869455681703aa8172951322702140 (packedPaletteRows 0 0x0),
    share 0x528485a610544a27307391a2676a8395046718967856a1232709430 (packedPaletteRows 0 0x0),
    share 0x0737415206989a815756a4912a97648659a340356a8641232207310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4354]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4354] tree4354 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7534327a8697209a4368159374869aa52974866845a642011051230 (packedPaletteRows 3 0x560116840b408),
    share 0x8392724323a8709724651a968486a5a684371573a94645011051320 (packedPaletteRows 2 0x1f1015440),
    share 0x31625473428a90798367a52345a7683745a98495a61952011081620 (packedPaletteRows 0 0x0),
    share 0xa139862428597086724596a57a2449a6835796743a1643011051320 (packedPaletteRows 2 0x2b100f408),
    share 0x241296a279a83867496a7027594205378694a716345645131051320 (packedPaletteRows 1 0x11420),
    share 0x51a938394726856346789a242578783460959634751642011051320 (packedPaletteRows 2 0x2b800f804),
    share 0x18348294a36287235a67183597a9344527908612a94645061051230 (packedPaletteRows 1 0x15840),
    share 0x6537546a921768145a73a4109a964579842573892a6480213203710 (packedPaletteRows 1 0x13840),
    share 0x6357972432a9408529a413587a562586a739197285a784011031240 (packedPaletteRows 1 0xd880),
    share 0x7593368752a87035436451984693a4756982612a948482011026730 (packedPaletteRows 1 0x15804),
    share 0x5365748597624732a7a8941a24758269a05339286a52a1011038670 (packedPaletteRows 1 0x11804),
    share 0x437473629085862a4526a173796a260574939543678581018a93410 (packedPaletteRows 1 0x15804),
    share 0x845a765443296036a58517382a7285937a46138497a672011021450 (packedPaletteRows 0 0x0),
    share 0x31297a69840387324945026928a6035647984a16897645171051320 (packedPaletteRows 0 0x0),
    share 0xa8912485376026397946825751a45a78394149583a7641026051320 (packedPaletteRows 0 0x0),
    share 0x3565094360989a64762a471a978574813a59275a318871022412360 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4368]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4368] tree4368 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x389227715a38294854a6509218a249654170a875643541063316720 (packedPaletteRows 2 0x1f0815810),
    share 0x54237173896a974a6126745086a35465913aa568923380812205970 (packedPaletteRows 0 0x0),
    share 0x54a67592364187a262304798159a3689504a6938475481012235610 (packedPaletteRows 1 0x13840),
    share 0x65427682703a135983854179836534a78926716a349a80211406250 (packedPaletteRows 0 0x0),
    share 0x79a83a357468746264a05135369a416870596215798841022512730 (packedPaletteRows 0 0x0),
    share 0x4587766851586a292406a316379223154a971a43598780318204560 (packedPaletteRows 1 0x13810),
    share 0x15968a47304359203a1479857986978402657921456642361051230 (packedPaletteRows 1 0x11840),
    share 0x41879a063a98765241894035a3894727a4969581627645231051230 (packedPaletteRows 0 0x0),
    share 0x43796a246a186895223a907a7835350689a49546378571021143620 (packedPaletteRows 0 0x0),
    share 0x63a8674a3232598845913079a645250879a6597648a471021156230 (packedPaletteRows 0 0x0),
    share 0x9563437609a876424a97583798a5856a419062587a1571022412630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4736]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4736] tree4736 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4144, 4162, 4240, 4354, 4368, 4736])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4144])).mp certify4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4736])).mp certify4736 ht

end E19OutsideGapCombined3

namespace E19OutsideGapCombined4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6a2929857446830412593567218785a274a896374a9185011067420, (packedPaletteRows 6 0x2b801542039401c880e41070a0)) [(0x69258615324a79034659358a4677834571423a7a381482016071250, (packedPaletteRows 4 0x9e005620268111120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x692347a567438a085694315689a8a27495231a48957587011031460 (packedPaletteRows 7 0x17002b1005280291014808a1405082),
    shareMany (0x532a7a7989372506439541523684863a65984767489281012061730, (packedPaletteRows 4 0x9c2045022a4409208)) [(0x5938a2789326a047a5364176359643786748925697a482011051230, (packedPaletteRows 4 0x9e004d02224415108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53269469373180252a4753a698a7257895a646a8592281014074130, (packedPaletteRows 4 0x3a043482124053108)) [(0x582673642436a097984a39752a9728758a269156a78283011051630, (packedPaletteRows 3 0xd00924809140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5928346143579782a346982a527a687360494a35967680115071320, (packedPaletteRows 7 0x4f00268115402a9044480aa2405108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x392775614a40657685a354289171a84976a3845983a482012302610, (packedPaletteRows 4 0x9e00561022840f208)) [(0x3948765a4520641a6589657928373a59719a32837a4482018207150, (packedPaletteRows 2 0x278007880))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31258a694840765679a15a6379868a75291494a5832482013302160, (packedPaletteRows 5 0x158807a100d009e480b220)) [(0x3546a7569a204638173469378158a7735482478925a182011209460, (packedPaletteRows 3 0x561026500d220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3726a9657140382853592486a86a957395a64186a97582014407120, (packedPaletteRows 3 0x4e201e8115208)) [(0x3560864174279a396a705986383a659437087a43982952112201460, (packedPaletteRows 3 0x2d20168051208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53289230568319a48745079a6746a976a2434123678680118745290, (packedPaletteRows 4 0xac4055080e8113220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x314938695a283405a48352674194795675a6926a758682011027340 (packedPaletteRows 3 0x561006840f408),
    share 0x3460a641859874073965a74932853a29653a8237965952117021640 (packedPaletteRows 2 0x2aa009420),
    share 0x34502693752a38479a76a3098815a7a847057984162962112051430 (packedPaletteRows 2 0x138015440),
    share 0x68230251346a74a8293946087a367975a926749865a980118741230 (packedPaletteRows 1 0xb880),
    share 0x5237876a206484a791498253665a37672518815a297983014405130 (packedPaletteRows 4 0xac2015080a8103402),
    share 0x34595453782034aa742969a72587a2367286939a673281011601450 (packedPaletteRows 0 0x0),
    share 0x463897534a249606183a3a57619658752a3417a4952982011027460 (packedPaletteRows 2 0x171015840),
    share 0x453967325520a7148a64239858a953798a42a362497281016706150 (packedPaletteRows 0 0x0),
    share 0x7aa96643550292965a9248173549786584a74823765821012704610 (packedPaletteRows 0 0x0),
    share 0x5442669a25684783453a0589661897735a0989a7132980112231460 (packedPaletteRows 1 0x15840),
    share 0x35674151263504286969273455743a73a491247968a988018027150 (packedPaletteRows 1 0x15880),
    share 0x13a5764584390795a358967124a6856274a88623974972011026350 (packedPaletteRows 0 0x0),
    share 0x64a931583745045678597a463728496892a15a38712372013062140 (packedPaletteRows 0 0x0),
    share 0x393a58443a081179a6497236885a67618594642795a572012602130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4116]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4116] tree4116 (by decide +kernel)

private def tree4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x493386745684036a258a256709419405289a317a358581216021340, (packedPaletteRows 6 0x2780158109a103c881e408f110)) [(0x69370872651298258735249603a73a846a3017a4578381415046120, (packedPaletteRows 6 0x2780134209a022c842a4085120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5126957a4475a848726638729698839240a1a436195280315031470, (packedPaletteRows 3 0x3c881a4095202)) [(0x612547783546a9739244a8635948835790629623a71a80211051740, (packedPaletteRows 4 0x3c021d08164047102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49382a7236794a4670215698a823756a9083a578634381514052710, (packedPaletteRows 6 0x27800d4049a0104440a2085102)) [(0x57338a74549a7056402186a59649962708a44825963681213023710, (packedPaletteRows 4 0x5c0255401e8053204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3528869758a7604139804925136693763409a846a57952112042a10, (packedPaletteRows 4 0x3c403e0116840b404)) [(0x30a83675329084416585879a1328a779456a3067954952112207610, (packedPaletteRows 4 0xae003620124411204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x692472468549635362aa3178024529783a951a53789380711051620, (packedPaletteRows 6 0x2780158109a4044a02a4209202)) [(0x5137964596738a862539286704aa8374a593425a891380211021560, (packedPaletteRows 4 0x9c083ca01e4409202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x712876305460a934a5868475997645a987239523481580211321a60, (packedPaletteRows 4 0xac4055011a5015220)) [(0x34285756a6a37953648415387973678490a21726459a80211021630, (packedPaletteRows 2 0x264411202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35688691352470497079658a17a6783509644a79532922112048310, (packedPaletteRows 4 0xac4056012a8051202)) [(0x357836513a269045804a967539a7798403a1467a982922112047850, (packedPaletteRows 2 0x1b1015410)), (0x35987753648a9015806a4812967a684903a54236957922112046310, (packedPaletteRows 3 0x3e202a8211202))] [exclude, color 0x358762a9943671644507318a9a4639a7276453298702115205610, exclude, color 0x3465287986516754a791087a3680472a373986428502119243610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3528a67396085a4867104132579956784039566983a952112702810 (packedPaletteRows 2 0x2b0095500),
    share 0x62396a5724937885941420853a7a637182a678a2619380514406150 (packedPaletteRows 2 0x2b1005420),
    share 0x462a397135049a39a7868542159873a248598456237580116706310 (packedPaletteRows 2 0xb8013880),
    share 0x30a8678935207a1a4567a4139489698724304365298972115506210 (packedPaletteRows 1 0x15c00),
    share 0x46234715067889a2653780921a597652893a9876234280114354610 (packedPaletteRows 0 0x0),
    share 0x36694047a7a328759624295730a843a52706312a698281519051640 (packedPaletteRows 1 0x15804),
    share 0x35972569a413a843851826743097287692a5185679aa80614407130 (packedPaletteRows 1 0x5810),
    share 0x5376226937a258385742a854954a847930261489a63480911601750 (packedPaletteRows 1 0x15804),
    share 0x3747404976038586a825a06136596530a729a865294981218234710 (packedPaletteRows 1 0xb804),
    share 0x457277363a45895316219840aa695380a9679685a23380112267510 (packedPaletteRows 1 0x9804),
    share 0x4573615390689738a52a9407128a87329a5664a3958280114674310 (packedPaletteRows 0 0x0),
    share 0x5396406a452837792588416790a6798a0963173a562372411021540 (packedPaletteRows 0 0x0),
    share 0x13506a457526306487373a845a45469287a078a4691372811021650 (packedPaletteRows 0 0x0),
    share 0xa396286648904138a0465a9379a48574019215234a8372513052160 (packedPaletteRows 0 0x0),
    share 0x06554a368a97a4572432916083788504a367791385a371221601520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4168 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4168]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4168] tree4168 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5742265893876a8a54932148706693a276a5393694a480114031520, (packedPaletteRows 5 0x138407a103d02264805220)) [(0x563a468482769a327891459a306493657153a8a8342280712051760, (packedPaletteRows 3 0x4d02264215208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30a83297547a864659a681354028637640a2395479a952115201780, (packedPaletteRows 4 0xae003e012a4811220)) [(0x352888340976454a59767493a8167176125380937a29a2119062540, (packedPaletteRows 3 0x2f002a8415204)), (0x306852a665847349785583a970215a7a40326173694972118201650, (packedPaletteRows 2 0x2b0095210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5629879483562aa43686375197a854347290581579a180211037260, (packedPaletteRows 5 0x98044a1035022a4413208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3088497a5216346936a9758044a3787430a912546a3962116207180, (packedPaletteRows 5 0xb840ac083e012a810b240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x683757945a2642635a2154839549682463798078946980311021750, (packedPaletteRows 4 0xac080d041e4415210)) [(0x4a2657485376815a97394251658374367298406a498180211032a50, (packedPaletteRows 4 0xae004d042a808d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    share 0x7448639326854956b723a79104467597b867b2986810512201540 (packedPaletteRows 2 0x2b0817810),
    color 0x742a67842507919a53349a1891763538a27694823806514206510,
    color 0x64935684285716a4839a4207a54867a5926236a55810713703140,
    color 0x542a61a3465169434278391595782739a208359a3806714207610,
    color 0x5469a6317a013894a2504187784697284a9a95264803815625310,
    color 0x234a6596407139658496375a57368549a38845923710a21102460,
    color 0x73056944a908634a542137894a8755183708567aa716322012640,
    color 0x7359614835a91a48a37961056a897658274652983720413406210],
    share 0x35a8497402673a415636783924a9a57536219028795962118058140 (packedPaletteRows 1 0x15c00),
    share 0x453967891206736782a6941a381a597543a892a7348380216205710 (packedPaletteRows 0 0x0),
    share 0x365826a70734981435893a0274763579450186896a4922112056130 (packedPaletteRows 1 0x15804),
    share 0x653297a541a3a48611206789397a587584369a67825380412207410 (packedPaletteRows 2 0x168411404),
    share 0x5498573812856a263a1a3762509694736a978417398380412204150 (packedPaletteRows 1 0x15810),
    share 0x462047587395a45268982135067a929584703aa7689683116031420 (packedPaletteRows 1 0x13804),
    share 0x654837193290451739a4a26189a6785368a729476a5780214206310 (packedPaletteRows 0 0x0),
    share 0x54720795428a9628a63a07215928a53679504854639081811637420 (packedPaletteRows 1 0x15804),
    share 0x634a6742498a917355286497a89a5325a3718078953780116506140 (packedPaletteRows 0 0x0),
    share 0x56775662a3509284a1379a846a3297349a285015892280411431560 (packedPaletteRows 0 0x0),
    share 0x647496588325a453a6905123768a768989704aa4579372113021460 (packedPaletteRows 0 0x0),
    share 0x248356730369a87354a9a85769a1656517948086712571422012430 (packedPaletteRows 0 0x0),
    share 0x1370564375a84893794a8703662489859640a26a941a72511021530 (packedPaletteRows 0 0x0),
    share 0xa5365783092447268941072a5796a5058347a6a5968672311401320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4226]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4226] tree4226 (by decide +kernel)

private def tree4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x31a3864208237a5479578634a46789729a45808a961645211051230 (packedPaletteRows 3 0x570027020f804),
    share 0xa936067a4952088433817496a7a69324876012974a5645211051230 (packedPaletteRows 1 0x11810),
    share 0x48740836952a07a795a197486564796583201935a62a62311021340 (packedPaletteRows 2 0x1a8091402),
    share 0x1827485a750983a677412699684264379a85394a618560231104320 (packedPaletteRows 0 0x0),
    share 0x7658427a8316a8991046527a29473497a568146739a560231104320 (packedPaletteRows 2 0x27020d408),
    share 0x5824730a579875919a8742649a267369a4809148a35642311051320 (packedPaletteRows 5 0x11c00ac202e012a8211408),
    share 0x188329a60725a35977463951839a48957486207189a564621104230 (packedPaletteRows 1 0x15804),
    share 0x38066578523791a5447935a0895a74a4387674683a2841212206150 (packedPaletteRows 1 0xd880),
    share 0x378369a70892745a15629431736574865a90465983a921212406810 (packedPaletteRows 2 0x170207804),
    share 0x25aa3824793286957462a18849654a68903568745a9560131104320 (packedPaletteRows 1 0xf840),
    share 0x3804672a29a47454567980a89675590287637a85961961211508240 (packedPaletteRows 3 0x1e20130215804),
    share 0x366a7494873658312390a575437a751a60488759124480212251630 (packedPaletteRows 1 0x13840),
    share 0x2704698a4a3615a57540781968945763709a7596382961322102340 (packedPaletteRows 0 0x0),
    share 0x325196840746a2793976a8476285495873608a14795641231051320 (packedPaletteRows 0 0x0),
    share 0x697a84350a5728a28407961984620a794365453169a561321104320 (packedPaletteRows 0 0x0),
    share 0x7961423a045938586a0472946a87028961755217683971233506140 (packedPaletteRows 0 0x0),
    share 0x0997a4432816518a5794106846752607594876582a3541323307210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4384 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4384]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4384] tree4384 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3590529a897524682a3a12367092487a7a3658756347a1041681520 (packedPaletteRows 1 0x11840),
    share 0x45a686756389727925a32a6910443572843594723a8281019301760 (packedPaletteRows 1 0x9880),
    share 0x45725310129837876a26984516475a7640533859a67980218364210 (packedPaletteRows 0 0x0),
    share 0x954686733a857165427a18903a9716839476728a594631022402510 (packedPaletteRows 0 0x0),
    share 0x469565143728249378273a9161a8767349807968345380512205410 (packedPaletteRows 1 0x15880),
    share 0x4557697324051874a821594a3a986176a89034a8796980213326710 (packedPaletteRows 0 0x0),
    share 0x5416703298a575a39231978049648178542a8a59476480613326510 (packedPaletteRows 1 0x15880),
    share 0x536a9583740856a67919432a53754962814724a173847102a102650 (packedPaletteRows 0 0x0),
    share 0x54a77598634223914430a96873a48962378598653a1871021105240 (packedPaletteRows 0 0x0),
    share 0x4683265293a7a7928951a04637a4987540681856a47643211051230 (packedPaletteRows 0 0x0),
    share 0x38652923975a76394a47618029a5466374854516389571021401320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4612]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4612] tree4612 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0xa415376096438748528690a17386a07826517a546412324501230,
    color 0x96251a80731544873676839167a784916502a7858621342502430,
    color 0x87367947a58456930465a231a465a49607871a498512321102730,
    color 0xa0143983672354a7a367805973475894021169a46412526051230],
    share 0x34036a945876a37a348428971055846a5923867952a951217021640 (packedPaletteRows 1 0x15880),
    share 0x3408582045962773856647a026486705a34885964a39a1211731520 (packedPaletteRows 0 0x0),
    share 0x4962835657093284902438a173a87a60543938574a6981211706520 (packedPaletteRows 2 0x170815804),
    share 0x344715897693597647210865a3a1962a548386432a9680217502410 (packedPaletteRows 2 0x2b1013804),
    share 0x320698468325897a6574a30923876879503175693a8941214071620 (packedPaletteRows 2 0x170215804),
    share 0x386a288746a1175397410953a985495760825642798950213342610 (packedPaletteRows 1 0xd880),
    share 0x87a5542a78940313567461239a8a966875409472615652311082730 (packedPaletteRows 0 0x0),
    share 0xa8055408762a19931829476054652a694873416973a891321734250 (packedPaletteRows 0 0x0),
    share 0x27095687387a8a5124a5680296596819a03774a6153951324034120 (packedPaletteRows 0 0x0),
    share 0xa678248a372049a67054198625a958190437976435a641236051320 (packedPaletteRows 0 0x0),
    share 0x6498758924705371224a1065885a059683477689413471321036920 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4616]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4616] tree4616 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x533426a7468185974427a5896695a79786251089523781013203140 (packedPaletteRows 1 0x13804),
    share 0x4639153a3729986a762a47803a134679645124756a9780512201530 (packedPaletteRows 1 0x9880),
    share 0x538724a572a99582742935086a65760943a1387914a681018431720 (packedPaletteRows 1 0xb804),
    share 0x67892a439675935262958347824a5328607aa563981350411a01640 (packedPaletteRows 0 0x0),
    share 0x17653498a6829768245179a4872595a647307349516562031104320 (packedPaletteRows 2 0x230213804),
    share 0x56957332a5296343285410741976147209a673a8649680818421a50 (packedPaletteRows 0 0x0),
    share 0xa279a5169287213178624599547a64398750397568a564031104320 (packedPaletteRows 1 0x15804),
    share 0x8435a59763721a423730a6849675a86981755184692472014205130 (packedPaletteRows 0 0x0),
    share 0x9357245a62136a398098642765483584697a84639a5471021105320 (packedPaletteRows 0 0x0),
    share 0x5869a33215932867605a89134756497628a316839a4872041104250 (packedPaletteRows 0 0x0),
    share 0x633589471a893a493084657a45734657981a7a45162571022602130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [140, 2816, 4672]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 4672] tree4672 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [140, 2816, 6208]) :=
  from_hybrid_multiple_tree 1 4 [140, 2816, 6208] tree6208 (by decide +kernel)

private theorem checked : E19OutsideGapCombined0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2816] [4116, 4168, 4226, 4384, 4612, 4616, 4672, 6208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4168])).mp certify4168 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4384])).mp certify4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 4672])).mp certify4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2816, 6208])).mp certify6208 ht

end E19OutsideGapCombined4

private theorem E19OutsideGapCombined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := E19OutsideGapCombined0.main E19OutsideGapCombined1.checked E19OutsideGapCombined2.checked E19OutsideGapCombined3.checked E19OutsideGapCombined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := E19OutsideGapCombined0.checked
