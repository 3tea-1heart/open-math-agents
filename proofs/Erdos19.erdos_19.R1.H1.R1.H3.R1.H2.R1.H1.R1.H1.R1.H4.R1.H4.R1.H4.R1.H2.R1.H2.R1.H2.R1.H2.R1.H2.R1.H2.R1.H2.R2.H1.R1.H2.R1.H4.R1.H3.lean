import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2688] [3328, 4240, 4384, 4610, 4616, 4672])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2688] [4132, 4162, 4226, 4288, 4416, 4624, 5128, 5152, 5248, 6148, 6208, 7168])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2688] [4114, 4168, 4256, 4354, 4360, 4368, 4612, 4864])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2688] [4116, 4144, 4164, 4176, 4356, 4640, 5122, 5124, 5136, 5184, 5376, 6160, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [2688])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 2688] ([3328, 4240, 4384, 4610, 4616, 4672] ++ [4132, 4162, 4226, 4288, 4416, 4624, 5128, 5152, 5248, 6148, 6208, 7168] ++ [4114, 4168, 4256, 4354, 4360, 4368, 4612, 4864] ++ [4116, 4144, 4164, 4176, 4356, 4640, 5122, 5124, 5136, 5184, 5376, 6160, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] ([3328, 4240, 4384, 4610, 4616, 4672] ++ [4132, 4162, 4226, 4288, 4416, 4624, 5128, 5152, 5248, 6148, 6208, 7168] ++ [4114, 4168, 4256, 4354, 4360, 4368, 4612, 4864] ++ [4116, 4144, 4164, 4176, 4356, 4640, 5122, 5124, 5136, 5184, 5376, 6160, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [3328, 4240, 4384, 4610, 4616, 4672])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [4132, 4162, 4226, 4288, 4416, 4624, 5128, 5152, 5248, 6148, 6208, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [4114, 4168, 4256, 4354, 4360, 4368, 4612, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [4116, 4144, 4164, 4176, 4356, 4640, 5122, 5124, 5136, 5184, 5376, 6160, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 2688] ([3328, 4240, 4384, 4610, 4616, 4672] ++ [4132, 4162, 4226, 4288, 4416, 4624, 5128, 5152, 5248, 6148, 6208, 7168] ++ [4114, 4168, 4256, 4354, 4360, 4368, 4612, 4864] ++ [4116, 4144, 4164, 4176, 4356, 4640, 5122, 5124, 5136, 5184, 5376, 6160, 6400])
    [2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 2688])).mp certified ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x58346a32395a075894627098a96a2707a4863579364641121051320, (packedPaletteRows 5 0x114808a043c4812210f0a0)) [(0x5a3267893750a457366947082849a2073846956a934641121051320, (packedPaletteRows 6 0x270815420aa0244422618090a0)), (0x52347a603a6878952378a9046749a59678024554689641121051230, (packedPaletteRows 4 0x9c021cc00e41150a0))] [exclude, exclude, color 0x3a54385937a07896a59807626450872954a2a7989421161021360, exclude, exclude, color 0x8734432957a09852669a784356983a26845a89766401121051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4572889934a011364552374686745868597aa613759370123062140, (packedPaletteRows 8 0x9c205500a6480f22028841440a21053048)) [(0x3418a5324870a95637579683a7a596628594a642951670121041230, (packedPaletteRows 5 0x134204a0444481e2111102)), (0x421345063570a98a745a89726a73286458937365941870121961420, (packedPaletteRows 5 0xd4402a10544216140d048))] [color 0xa2908838564778314372a0965479a91a705942656414612052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4523873a629457359a4082768a963795831489766701214051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a7290585713484a9329a01674365946870592587a4571132062830, (packedPaletteRows 7 0x46102a900940829803c821221110c0)) [(0x897a84767a125345602496a3735a944867052654198561132208130, (packedPaletteRows 8 0x9a40050402420f20879011c422a204d048)), (0x72345a602a41992a38a1965376589748675054a8762961312708430, (packedPaletteRows 5 0x118100a2004900e4111090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2438aa7051674a5967240985891a9657438a7682395641312052310, (packedPaletteRows 7 0x4e011281134044a0104302a1041044)) [(0x23486a9075a414598829706581a9957803647623485641132052310, (packedPaletteRows 5 0x13804aa4024821e404f082)), (0x23487a7095a616594729408581a7964803757923846641132052310, (packedPaletteRows 3 0x5520124115082))] [color 0x35a6989425a737415438607865906a12397647a99712124036180, exclude, color 0x5938076a4159a9782856a076a410a2867a1842730621343213450, exclude, exclude, color 0x37688506a194894674a538493a75924637067a599a21121072680, exclude, color 0x90386748179389754206a565a7296503885a49675621314402310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9780443567a8346972653809a5a934a895601782764641212052130, (packedPaletteRows 5 0x158047a044488224115204)) [(0x53729066a548a76818254a70394a634981075628749641132052130, (packedPaletteRows 5 0x118109a0414c01e41150a0)), (0x9870a4379438316872358406a5736aa8651047a2769641212052130, (packedPaletteRows 3 0x4e01129011408))] [color 0x3097a658467658246910374768914275098a53848752123391260, exclude, color 0x879443753a8318762a673094586949456a89a6756401212052130, color 0x978908856035931725348a7667a4715a980a27696431212052130, exclude, color 0x49698426a805173987a2545a2747814596073496a721353063120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x429871557139a3654534a9068765a46942176a34782370123062150, (packedPaletteRows 8 0x2a0444c0264413208990144422a1403082)) [(0x438639556a91a452773260a89289746715841948675570123043120, (packedPaletteRows 5 0x154203a013c841a240d108)), (0x3598618568a92a54764310a79a479167428579a3428470123053210, (packedPaletteRows 7 0x150816810b40288843c4086140d090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4905a7354639687241374850aa8486037a523216a89a72121501640, (packedPaletteRows 6 0x23008d4209a022c409a140f082)) [(0x43865a965a97583261327840a76305a94876761a849972121401520, (packedPaletteRows 6 0xe90014043a0104811e204b0a0)), (0x972830a34507a38655491a86764531874a9061973824a1262012350, (packedPaletteRows 3 0x2e04168215220))] [exclude, color 0x56845a38729239a54768a19a676539082a2478539701124034510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x369238553874a954642167847682768409351475369570121091320, (packedPaletteRows 6 0x2a8415220990414482a1411082)) [(0x39524a7428a574a935a176265739460987531865439870121301420, (packedPaletteRows 4 0x9a4035020a2115082)), (0x38a26744a3899345667195259872456907831574a68670121031420, (packedPaletteRows 6 0x229015300a9102c822a408f0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x325633840729a514645809a627968a0678519369a57971124403120, (packedPaletteRows 6 0x2308154202a04548816410f108)) [(0x58493924358aa562803a94567641577628a0916a798371123061240, (packedPaletteRows 7 0x2e0122810f40449103c81022213108)), (0x526956037a84a41753458a7968976576a4219089462471123302150, (packedPaletteRows 4 0xa201502024807110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46726493758aa8347691345859761524a098538912a370123051260, (packedPaletteRows 6 0x27080d420a9103c811e4045120)) [(0x487686a391759764a63a2812a95635249087153a749570121032460, (packedPaletteRows 4 0xac20450222804f208)), (0x3618992453a7785235a736953a78967850a4a264598470121061230, (packedPaletteRows 4 0x9c0235081a8103202))] [color 0x463700872697a896680a145198387950a13367459a12214435720, exclude, color 0x45948634a0783561673954968756189a2a2739183720123052140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57a25404693838993a640174217a869705a2653a978371123062510, (packedPaletteRows 6 0x2702118048a022482222085102)) [(0x429684a36705947750a38168a1593680945257623890711273a2410, (packedPaletteRows 5 0x158402a042d0096404d108)), (0x46879a0593287435387641a951a4a625478023687a9371123056210, (packedPaletteRows 6 0x2b008d4088904548102280f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4732a85469a2469836107259a7585639478a1587639670121031420, (packedPaletteRows 8 0x8c083d0826810722039042c81222205108)) [(0x35168764a37694a2486a9538357995a72180a239187470124052160, (packedPaletteRows 6 0xf008b4209a022d0086440d108)), (0x45a23a634794186637849a5765a9852691701976852370123052140, (packedPaletteRows 6 0x230091404991054812a4045108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x302aa574a658973464567920851962863079a19573a671214401320, (packedPaletteRows 4 0x8c0245010a4411204)) [(0x36837924709345682a50248679176806897531356a9571214401320, (packedPaletteRows 3 0x56042a8215210)), (0x34692974026a5147895a04682873a5068751936a597a71214503120, (packedPaletteRows 3 0x4e041a440d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38691625417a735a8a49763015783962389595a2738470124056210, (packedPaletteRows 4 0xac0855041a410d202)) [(0x42658635478995a4113896a07793a1674a82a389465570125032410, (packedPaletteRows 5 0x54082a01348806420d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x469875051a698a57623849a717635647a830a325846371212042510, (packedPaletteRows 3 0x4c88264093202)) [(0x354326a5027983a540475a836476761048299a68741671215801230, (packedPaletteRows 3 0x5610168053202)), (0x5343970628947a548186970a2975874a0395a518374642121051320, (packedPaletteRows 2 0xe8411404))] [exclude, exclude, color 0x3668494085752a31578329943a639718418749a64702125506120, exclude, color 0x598137864869373a725914479692473507a342584802168502610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52460a948a067632964172869873a3598740137a859873121041520, (packedPaletteRows 6 0x2708158047a101502124109202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a07395a6408495402781641867064783a9273948a8712129a2310, (packedPaletteRows 6 0x27080d4805a083500964215208)) [(0x3a938464908a5732504791671895063a4798485673a571212602310, (packedPaletteRows 3 0x3d020a4213202)), (0x3a69870458769a325876a349453a76148950562a419471212052130, (packedPaletteRows 2 0x2a808d208))] [exclude, color 0x5778964059a3672a835074458a3913856a6285193801212462170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4658a863a417469234697589a7488519a730752169a370212052140, (packedPaletteRows 5 0x118046a04350116440b208)) [(0x4a8316631a657899346285a795642584a91052a9487370123052160, (packedPaletteRows 4 0x9c083d02264211208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x379869254a63534270426789aa694886a730918a475471125501320 (packedPaletteRows 3 0x460102820f408),
    share 0x56a59a13792428435342876098574a649815796815a470123306120 (packedPaletteRows 1 0xd408),
    share 0x582465032987946a134607a1876aa60754297983465471123305210 (packedPaletteRows 3 0x5601229011404),
    share 0x3287a5540839631585943679856716732a987a49612470124602150 (packedPaletteRows 1 0x5408),
    share 0x42346903478a6a5a508716998a51867095427a56493571123302410 (packedPaletteRows 4 0xac0846010a8105402),
    share 0x45359852a67682a23076189a9174167a8954846957a670123301520 (packedPaletteRows 1 0x15408),
    share 0x53a6098672875a9172490a67598496a705384916835642131051320 (packedPaletteRows 1 0x9402),
    share 0x36537a259784a6273948a6205849160674a381846a7471215501320 (packedPaletteRows 1 0x13810),
    share 0x468a7425a9139124a13786905a6437679834593724a370215506210 (packedPaletteRows 0 0x0),
    share 0x57369604a875259a8438a5796596a69213708734a21671214401250 (packedPaletteRows 1 0x15804),
    share 0x321996847a657165857a314a8549465380295387426670217403210 (packedPaletteRows 1 0x11840),
    share 0x3069a0853a743a7247509167a41656973048462839a971212852310 (packedPaletteRows 1 0x11840),
    share 0x3158a66a29627a594706853796432539784a8a39471470121501260 (packedPaletteRows 1 0x13810),
    share 0x37634526979742a243081a5a91785648a0198a95617170123543620 (packedPaletteRows 0 0x0),
    share 0x49605734857073a562504a9618961aa73948a629817061232142350 (packedPaletteRows 0 0x0),
    share 0x8045a62457187a6950a7268632899578a04334967a5561231103420 (packedPaletteRows 0 0x0),
    share 0x32099574a08456174968a53a6839458716906a15782561232042130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3328 : Classical.choose (branch_form_goal 1 4 [140, 2688, 3328]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 3328] tree3328 (by decide +kernel)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa79852a56785044a3866147292376953694a7846735941021031a20, (packedPaletteRows 4 0x3c021d020e4411208)) [(0x76a43753249a085839491826792785865947a346735a81021061420, (packedPaletteRows 3 0x35081a8107220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x385a826a4a98069124867492564375935768569371a271012053140, (packedPaletteRows 5 0x98408a0445009e4415208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4895507632a498a1829a723154657359604892a8764681012347910, (packedPaletteRows 4 0x2c203e010a804b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5284362564a75336729a7853758987139046748a613a61012042150, (packedPaletteRows 3 0x1500924113202)) [(0x341a72697569833474583a6583a1287140598a791429a1026052730, (packedPaletteRows 4 0x6a202502164115204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a46527740aa8795218a96895466309784572a8954981012632710, (packedPaletteRows 3 0x1d080e8105402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3582198a451306745637643a983a576927a815745989a1024072130, (packedPaletteRows 2 0x13080d804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x87117344258906328a99a724546a97396a489568a31645021051320 (packedPaletteRows 2 0x1e840f402),
    shareMany (0x8153128a5237047456978649269a9674a83549a7861642031051320, (packedPaletteRows 1 0x13804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x26837589560a94347a462154a36774190368924a387a31052712950 (packedPaletteRows 2 0x23800d402),
    share 0x91321788526a546a96a497879548486709358593641643021051320 (packedPaletteRows 1 0x15804),
    share 0x5813243674a92564886a9277a985a73860954957381641021051320 (packedPaletteRows 2 0x2b0093402),
    share 0x52a3a675894102732947932582795a64a0875154736931063816420 (packedPaletteRows 2 0x230809804),
    share 0x17826a18524936a97829260757529a5470689654781643431051320 (packedPaletteRows 0 0x0),
    share 0x8525927917603491a656a419364a63890547345a7824a7012382510 (packedPaletteRows 0 0x0),
    share 0x384657055948a6637623914a69839a312058295437a841024a12560 (packedPaletteRows 1 0xf804),
    share 0x4a752735709693587824136346a88369054729a6345651012842910 (packedPaletteRows 0 0x0),
    share 0x7a46062948759278349231a85a936379504838527a6a21012346710 (packedPaletteRows 0 0x0),
    share 0x178769383827064a68314a2592594a34a9789651a47645021051320 (packedPaletteRows 0 0x0),
    share 0x257593a1930a34618471685a684743a9867268523499a1025072310 (packedPaletteRows 0 0x0),
    share 0x83a68724a17964921613587954a675269084497365a571023043210 (packedPaletteRows 0 0x0),
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4240]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4240] tree4240 (by decide +kernel)

private def tree4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x367924835840a69370286547a45761740a3961a7139962152102350 (packedPaletteRows 0 0x0),
    share 0x375403485a968347681259a03934a78a24572687914a70121152630 (packedPaletteRows 2 0x1e900d402),
    share 0x302a498664a357942581a7403381768032a94786392972115508610 (packedPaletteRows 2 0x170215440),
    share 0x72a5674961049a367842675975a836890541a524139590132182370 (packedPaletteRows 2 0xb8011404),
    share 0x564356381a4537627058934473a88624075a7982461a90121172630 (packedPaletteRows 2 0x230093402),
    share 0x3669858704a1763a457103a86457697503a28484539912121405260 (packedPaletteRows 0 0x0),
    share 0x3794604351987a45789a7560375a23538462284a561a60121192470 (packedPaletteRows 1 0x11810),
    share 0x58243604a273082873715294a471736985404579a688a9112059610 (packedPaletteRows 0 0x0),
    share 0x5744a996a65084357162834843593928076a2876a19680121132740 (packedPaletteRows 2 0x2b0807804),
    share 0x98447a6473655677a25981339784563928402685394850121102670 (packedPaletteRows 1 0x15810),
    share 0x89746a67358a54751792403928743280596a2439518450161132670 (packedPaletteRows 1 0x7804),
    share 0x697732875a04964a3031962854a38180a374328597a962115502710 (packedPaletteRows 0 0x0),
    share 0x046691855a23473a6a73405475897360a8493147a68951221801620 (packedPaletteRows 0 0x0),
    share 0x389763874a05564a42580714a7980514a67979146235a1223013680 (packedPaletteRows 0 0x0),
    share 0x6934890a43677935780269a467a5740a51833127584932112502160 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4384 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4384]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4384] tree4384 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x367524985219636a314147a9605a978476a893437a8480215507210 (packedPaletteRows 0 0x0),
    share 0x5223a4468736597829a097a82469629a487031917a5641315501320 (packedPaletteRows 2 0x230815804),
    share 0x377425645189634a7315489a6238a48693105259873980127602140 (packedPaletteRows 1 0x15804),
    share 0x3854a6890a27945736950273446985760431987168a921212306150 (packedPaletteRows 3 0x2e402b080f804),
    share 0x47621054648935a9898237a1619643836957403a654a90212832510 (packedPaletteRows 0 0x0),
    share 0x16a218073269346974597308a97a4578590a26a7641642531051230 (packedPaletteRows 2 0x2b2011804),
    share 0x49605a925816a1579184230763845a637980453984a072712643910 (packedPaletteRows 1 0x11810),
    share 0x7208946847a130a376939162458945a85876406579a841232012730 (packedPaletteRows 0 0x0),
    share 0x6295745a043589a48369068a738721860917525a764471234102530 (packedPaletteRows 0 0x0),
    share 0x42859408793a35a719417a5065681276350892a6758a71234024310 (packedPaletteRows 0 0x0),
    share 0x68348254a87035a270a918634475a67946028516497961231051230 (packedPaletteRows 0 0x0),
    share 0xa4917a07258456728867430196587a328609a53596a9a1231063270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4610]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4610] tree4610 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x456284870326143a796596873a24a9769a381095a74981215305120 (packedPaletteRows 1 0x9804),
    share 0x215762923589a48379a4a783106a8686172979a4625640135501230 (packedPaletteRows 1 0x15810),
    share 0x31956347869073a862594a8272847a38459154719a6640126501320 (packedPaletteRows 2 0x23080f804),
    share 0x64a5248a493786637976013548613a98705257392a8731214502a10 (packedPaletteRows 1 0xd804),
    share 0x785629a9903747613023a754854694078a56265a489851312402130 (packedPaletteRows 1 0xd900),
    share 0x18427a3594809423706571a2869a793806548a16479642531051320 (packedPaletteRows 1 0xf804),
    share 0x5a837639472a978420629548a976478690318346957641215501320 (packedPaletteRows 1 0x7840),
    share 0x42381a057536095a7619a05478369a7052868947a12a71234824130 (packedPaletteRows 0 0x0),
    share 0x82651a4904792a93586607852546560738497a19534a71231401320 (packedPaletteRows 0 0x0),
    share 0x672a910a49088276479348651546a6853790518732a981321053240 (packedPaletteRows 0 0x0),
    share 0x3a2050867539a4796076954185649286403a69487a27912311a2350 (packedPaletteRows 0 0x0),
    share 0x6a3507762149a987694560a8189a35a480275471832481231025360 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4616]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4616] tree4616 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x48672a2023195a89385940a729628a7a59381664753a31014754120 (packedPaletteRows 1 0xd900),
    share 0x6279405351348a329a89416071768938674536a57829702125a6310 (packedPaletteRows 1 0x15810),
    share 0xa7782454931838a57420693a1834836907452a369589410125a2710 (packedPaletteRows 1 0x15804),
    share 0x984715706425a6738a18439394a7637908451586397542021391620 (packedPaletteRows 0 0x0),
    share 0x4358236879a364779a4625336a7826781450a4295188a1019502130 (packedPaletteRows 3 0x2e40270205804),
    share 0x251928876091a37036749a8794a3478901658467a92643512052130 (packedPaletteRows 1 0x15804),
    share 0x2a92505347958637826391a487a983795640a937684671012482510 (packedPaletteRows 1 0x7804),
    share 0x4762019a958473598281935a6397a66857405864127851032271430 (packedPaletteRows 0 0x0),
    share 0xa423987556a397568834a7262918860751395347196371024104520 (packedPaletteRows 0 0x0),
    share 0x436a5862579753174039a822578985a97361a984315371024104620 (packedPaletteRows 0 0x0),
    share 0x53289564172a946a4976823675a9758a93103647185471024305120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4672]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4672] tree4672 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [3328, 4240, 4384, 4610, 4616, 4672])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 3328])).mp certify3328 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4384])).mp certify4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4672])).mp certify4672 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3816573095295a7498649032a677a14857860167928061243213540, (packedPaletteRows 5 0x11c008a4055021a4115090)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5973a41203a2509498676a435828693586702675819624112073140, (packedPaletteRows 5 0x13c00a9801c80aa2051082)) [(0x86792694542301a87a374a508925a3308576a168953054112276140, (packedPaletteRows 2 0x1a9005102)), (0x8763053454219a09a23a9821654a693586709258a372a4112078340, (packedPaletteRows 3 0x37001a1213082))] [exclude, exclude, exclude, exclude, exclude, color 0x69a421885803673674325649659784391249a357a501512702860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a2324685619a7635493476a6758440a9384271385a50112802160, (packedPaletteRows 6 0xf200b4809a044d00964107108)) [(0x276369424371459a938a95864587a33580679261583850112072140, (packedPaletteRows 4 0x7a0154809a2115082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54239a7110186373a69835240977652a7a90569784a642184052130, (packedPaletteRows 3 0x4e400e4113108)) [(0x402a75627681395568459a83607895a4a89472371a4972113402160, (packedPaletteRows 4 0x6c201c900e220f108)), (0x3084a79575a17865634694025377a26462a4086819a952113302170, (packedPaletteRows 2 0x238011140))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x1762984a32794a8603581a698a94582460715a846432571051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x786a053499a72154728923a863a5943586072198365584112073140, (packedPaletteRows 4 0x6e0045021a4115202)) [(0x7a252983693174a3467846a0549a7845806787214596a3112052130, (packedPaletteRows 3 0x5500a6480b208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x923836129487aa483a27508367534684675956a9714470112052130, (packedPaletteRows 5 0xd900ac081500a24111202)) [(0x32a98732546a18493a897063564357976a844156892560112042130, (packedPaletteRows 6 0xb800f90089803c84264111108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6497514a5823904a638946083723859a3087657391a072112265140, (packedPaletteRows 4 0x8c202d2012810b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7863532049a74032789249a1586a613587606159827a24112065340, (packedPaletteRows 4 0x8e004e10264807202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x658493237270a16a6753279847436546089a9185a468a0112943170, (packedPaletteRows 3 0x2f000b0815240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa4508158663978a647906a543694384a39085784312932112205160 (packedPaletteRows 2 0x1f020f210),
    share 0x543a2860579a318975497243a0836574478056147658a2112092130 (packedPaletteRows 1 0xd408),
    share 0x60839157593476a76a44a9026856452a980752a7913a72113302160 (packedPaletteRows 2 0x238009810),
    share 0xa2836925a416508798624713a637a940857675619a8970132142530 (packedPaletteRows 2 0x238005402),
    share 0x2948a35766198587408a325766894570a63452613a9a34112702180 (packedPaletteRows 3 0x4f000ea013480),
    share 0x45a63049586432a89a29407166179a3687058791623392112057840 (packedPaletteRows 2 0x16810b402),
    share 0x98a73a10457234896856179530a4389a65709852764851221061230 (packedPaletteRows 1 0x7900),
    share 0x8692a737834a08532140724561976939a468648932a421512507310 (packedPaletteRows 1 0x15900),
    share 0x486963209791a4857a4547a08549833780568651729322112056140 (packedPaletteRows 1 0xf840),
    share 0xa4595720a641989434893a7067568336807561a3582322112065140 (packedPaletteRows 2 0x272011810),
    share 0x8a7063835941a5a4852467309983a776298a4152768642114052130 (packedPaletteRows 1 0x7840),
    share 0x8976408345a17498a4a360927615a93687055a29681a22112056840 (packedPaletteRows 0 0x0),
    share 0x5870925866741301a63367a544938a378a903a94728951225018260 (packedPaletteRows 0 0x0),
    share 0x3a498438128075976057169a856714786594a9524636412230a3210 (packedPaletteRows 0 0x0),
    share 0x45a680354230989768316957a9743a697a807a12864671221041230 (packedPaletteRows 0 0x0),
    share 0x75423896940a7381a05a9831747168a049363857624981225605210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4132 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4132]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4132] tree4132 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9833281665940375a98728463a45374679a815a2749640112052130, (packedPaletteRows 5 0x59005a1045021e440b208)) [(0x3287a94395a4684751a26873993a87571609845924a640112052130, (packedPaletteRows 4 0x8e005640222115104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a4312a497508165a78965247528484319a70684a3582136073120, (packedPaletteRows 3 0x4d021e4107108)) [(0x6423973a78a2405610a872954a69578514097695643742113083120, (packedPaletteRows 5 0x139005c02250222408b108)), (0x46935a79824860561073a29549258785140976a7358762113043120, (packedPaletteRows 4 0xac8046011a8115210))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x549216a254851703a2947878a698174a095398a66432173053120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5827796439453897a16a3524068369a7614a57a8279640112052130, (packedPaletteRows 5 0x5c00ac0845020a4207208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x542687435690378129609682413a54730968458759a941212305710 (packedPaletteRows 3 0x3e012a4415204),
    shareMany (0x873a61408593065a739948376359844765981026745642112052130, (packedPaletteRows 4 0x7a403d02264115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x976a48609534072533a4258164139883597640a73496212120a9710, (packedPaletteRows 5 0xfc008c022d012a4111204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x9287236563a794a781387034a6939a8561584249a25640117502130 (packedPaletteRows 1 0x5408),
    share 0x2064872749305a518638724396aa989586174097a65643112502130 (packedPaletteRows 1 0x15804),
    share 0x38125a6499738a54193a6325773946920714a82a764640185502130 (packedPaletteRows 3 0x5540228411408),
    share 0x3a469284559076157960a3284574a20789146535487782113603120 (packedPaletteRows 3 0x57002a9011404),
    share 0x527a49338a904951602687a437a985891407a556289643112052130 (packedPaletteRows 2 0x230095408),
    share 0x5467a84372190a897269630148a15a3638674563582a80412293710 (packedPaletteRows 2 0x1f2013810),
    share 0x92064924350738753165648a9125848379564084753381212609710 (packedPaletteRows 1 0x15804),
    share 0x8a472699465807516489530a7a73890587149692a68642112052130 (packedPaletteRows 1 0xf900),
    share 0x38402a3a965790516573982a497268691854704a7567a2113043120 (packedPaletteRows 1 0xb810),
    share 0x28481923a70651a7407234859765389571648a48a76643192052130 (packedPaletteRows 0 0x0),
    share 0x5833a9775694468130a92483773968891470a5458a6642112052130 (packedPaletteRows 1 0x15810),
    share 0x67743a9928906384316013258a738a270574a6568a9562141102430 (packedPaletteRows 0 0x0),
    share 0x0975a7186830643462a5342a848a3562a4879018936961251201750 (packedPaletteRows 0 0x0),
    share 0x58715826984034175013487a64a697647a059262a49972191062580 (packedPaletteRows 0 0x0),
    share 0x60597847546037926596a17344358a7423a950a14589a1221031260 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4162]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4162] tree4162 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x815a2843492367392a6537698047653a6a78514875a640214051230, (packedPaletteRows 4 0x9c204d08068113208)) [(0x69a03856a4739553624851a47094587280467247683371213201650, (packedPaletteRows 3 0x4f001e8813408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x246517a985320a758260a196743879972186a5a6478643134051230 (packedPaletteRows 4 0x8c205604270089420),
    shareMany (0x783aa536081295126846a07456457a45081673946785223127031a0, (packedPaletteRows 5 0x98048a044c88264113204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x978862364357a03572a19856454a91a5947860a2597671312042310, (packedPaletteRows 4 0x4c2016041e8111208)) [(0x829625760a1365457578a90433a8499374086139872741412032650, (packedPaletteRows 4 0xac202e042a8115210)), (0x56a447938957a0467a728046378234021a835993615961216052170, (packedPaletteRows 2 0x230809204))] [exclude, exclude, exclude, color 0xa5736486a7336791230584345a92907845a982166801421192730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80794265365761784a298560354a9879a03451827a4451312302760, (packedPaletteRows 3 0x1604230093220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x57297641869a303a5270a3719464598798024546a58641236051230 (packedPaletteRows 3 0x46102b0215420),
    share 0x87521a923a48069324742178095672079135a68467a645134051320 (packedPaletteRows 3 0x5610230095500),
    share 0x85721a944396807384662075998562096a3754147a8641321051320 (packedPaletteRows 3 0x2f00230095500),
    share 0x4576a496713680a54062739483982582140965857a1981237012a30 (packedPaletteRows 2 0x178015900),
    share 0x54896285a317167348709564a7924839a4765276a51640231102380 (packedPaletteRows 1 0x15404),
    share 0x53872a09728475649419506a386a93924765a819a67641231051230 (packedPaletteRows 0 0x0),
    share 0x5334a98407a5637562996871043871391a08456472a642126051230 (packedPaletteRows 2 0x2b2013810),
    share 0x7295462709a83638a944803a516674a590821737159831213407260 (packedPaletteRows 1 0x15804),
    share 0x175839a408637a45627a410987a942953704a681657642321051320 (packedPaletteRows 1 0x13804),
    share 0x3676948a572609924045318a6485a1853274a994387981216053210 (packedPaletteRows 0 0x0),
    share 0x6348953625a7a162424901587548711a7946838764a780312203650 (packedPaletteRows 1 0x13900),
    share 0x9576a74a8015a657452034698849520496271a14967673213203150 (packedPaletteRows 0 0x0),
    share 0x7285631669a027492750a564938317980a856785a41971234401230 (packedPaletteRows 0 0x0),
    share 0x850a4186983425325744957067926a460a3782a1963621231701850 (packedPaletteRows 0 0x0),
    share 0x6aa837450957928647530a6414859608432a7997128591321103260 (packedPaletteRows 0 0x0),
    share 0x87428534096776a34a24096519a64806927a5337a18651231102740 (packedPaletteRows 0 0x0),
    share 0x426517580a4676584a480951394873059632a729a76671321309240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4226]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4226] tree4226 (by decide +kernel)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5468752a493aa2736231a85699856268749150367543a1013048720, (packedPaletteRows 6 0xb02094204a043d011e4413208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6399a27a580316398240a871581649358746a725369780412462310, (packedPaletteRows 2 0xb020b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa56372495a63615989270841347983096745432a786741012852a10 (packedPaletteRows 4 0x2c084601168045202),
    shareMany (0xa492270356898135772493a7a63153098746387a645961012542810, (packedPaletteRows 5 0x9c00ac0225021a4105202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa89472834653467925a64833a94768739150512a697761012052140, (packedPaletteRows 5 0x5810ac024502228045202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x359416386a42726892715039a938576479a53849a86851021071420, (packedPaletteRows 1 0xb420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x31701234857989a43753480a64897626a0799a26841645261051230 (packedPaletteRows 1 0x15402),
    share 0xa6379154296a87946368a0571581482765a95a83742972013023410 (packedPaletteRows 3 0x260106a00d402),
    share 0xa5802679571a814367410697a6989635407832a8795642432052310 (packedPaletteRows 3 0x4e0106840b408),
    share 0x3594618a8397427257a0643923a56a87315976593a8841024056120 (packedPaletteRows 1 0x15804),
    share 0x5813a365a03962408694a27a2784974368a54759631641721051320 (packedPaletteRows 4 0x9c0245080a8111402),
    share 0xa3748695521a576242783069a89a7496a4578153764641023013520 (packedPaletteRows 1 0x13804),
    share 0x782359834a9145a688a2506735734636a8746472a39a61012072150 (packedPaletteRows 0 0x0),
    share 0xa478792a251398365612807945463879a415234597a49106201a360 (packedPaletteRows 1 0x7804),
    share 0x427a8765594163a57a2483984396536908473a52476971012032510 (packedPaletteRows 0 0x0),
    share 0x5a4298664975537612a05849587aa8714369832a417761032012350 (packedPaletteRows 1 0x5900),
    share 0xa238045973536987685291a9647a63795840258a364871012a62310 (packedPaletteRows 1 0x15804),
    share 0x234375045a86a69278a064591781949a8257915a673691023713240 (packedPaletteRows 0 0x0),
    share 0xa4723799528445a6785a6923618a861407939365a17571025013420 (packedPaletteRows 0 0x0),
    share 0xa44379573461a8553862a94758a68625917026158a7371023062140 (packedPaletteRows 0 0x0),
    share 0xa9425664832368a43510927589a765a47918893651a371023015620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4288]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4288] tree4288 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x38452345735aa947871a8694556a91261948307a392981027012350 (packedPaletteRows 2 0x1b008d408),
    share 0x938416856a4776953034a8692693a87093411283457425212701560 (packedPaletteRows 0 0x0),
    share 0x567a39a8824089357765a093446509167a283a78692932113026150 (packedPaletteRows 1 0x9804),
    share 0x924752736940687a92a8631418358309674537a9584580112642910 (packedPaletteRows 2 0x2b0085402),
    share 0x384563677548a75713849269278626159380596231a481024019570 (packedPaletteRows 2 0x2b0091402),
    share 0x3654739873842a1854a592067a269189475a6146753651023019820 (packedPaletteRows 1 0x11804),
    share 0x569a5478236029586a970254364375873a4641a6398840112297150 (packedPaletteRows 0 0x0),
    share 0x89a5285a2749932a72746183557a73896540457936a3a1012048910 (packedPaletteRows 0 0x0),
    share 0x4937329651847a59387a561174598359674058647396a2012082310 (packedPaletteRows 0 0x0),
    share 0x24a723678a238a9468715927946153698740356984a9a1012046310 (packedPaletteRows 1 0xb804),
    share 0x7a495043a68932792658a713187953796840647a523a80112235410 (packedPaletteRows 2 0xb020b804),
    share 0xa573258798045927a081349a664a95086745439a527972113603210 (packedPaletteRows 0 0x0),
    share 0x4384679a5217a96585a8392273a6761938403859647571025013420 (packedPaletteRows 0 0x0),
    share 0x56476942637a438a359871696a588531a9202839574471024015260 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4416]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4416] tree4416 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7489629256840a298a42a3876a5912480a7951647356a1016751420 (packedPaletteRows 2 0x170807804),
    share 0x379167712638a482953592804a46898347a648a3957640125501320 (packedPaletteRows 1 0x13900),
    share 0x23a76887354a295a643825a67498469730819831674641015501320 (packedPaletteRows 1 0xf900),
    share 0xa72591855608436371684954857a9823674a739a612691021402350 (packedPaletteRows 0 0x0),
    share 0x6117944093579586a8425a7387a6537908468a53641a52021681920 (packedPaletteRows 1 0xf900),
    share 0x1582160742383a7949806a249a769834a5677684a91642531051320 (packedPaletteRows 0 0x0),
    share 0x18717a3a08945743954a82691a67493786a18934157642025501320 (packedPaletteRows 1 0x7840),
    share 0x198a4373460a2838976721a9526457a793469716458645021501320 (packedPaletteRows 0 0x0),
    share 0x683497420859759833427612a3648932a760a741839971561102850 (packedPaletteRows 0 0x0),
    share 0x7435a953086736a855a2614857499623a47868473a9471021102350 (packedPaletteRows 0 0x0),
    share 0x342574237169689a56a815795a188567902449678a3571023304210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4624]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4624] tree4624 (by decide +kernel)

private def tree5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x743642a69a807562589895a173465498a6705a79826782113301240 (packedPaletteRows 0 0x0),
    share 0xa8965107389274a6985870a646455934a07241536a9641231021380 (packedPaletteRows 0 0x0),
    share 0x6a34756a062994815035984727a885906471734915a571223103620 (packedPaletteRows 0 0x0),
    share 0x642a9704869a753842391765a85285476390a194578671321031420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5128 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5128]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5128] tree5128 (by decide +kernel)

private def tree5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa7058a8467294063a596273844759a541380398651a942116025170 (packedPaletteRows 0 0x0),
    share 0x965421870a59763698a34154a893763284a0367a289912151402650 (packedPaletteRows 0 0x0),
    share 0x7932670402574186590824a586a9495806737354a81841231193720 (packedPaletteRows 0 0x0),
    share 0x57458a531024893028361a443176640a3957372a5899a1292607510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5152 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5152]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5152] tree5152 (by decide +kernel)

private def tree5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x98167402a589749384a619035357a48206a79162478645231051230 (packedPaletteRows 0 0x0),
    share 0x5a23705496187259664a3289a387863950a738765a9671021143520 (packedPaletteRows 0 0x0),
    share 0x696427a53673a8943580a96546a7a59410272739481371023154260 (packedPaletteRows 0 0x0),
    share 0x672364580383a6743a07519394a7a576894224956a8571021142630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5248 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5248]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5248] tree5248 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 4 [140, 2688, 6148]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 6148] tree6148 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [140, 2688, 6208]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 6208] tree6208 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 1 4 [140, 2688, 7168]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 7168] tree7168 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [4132, 4162, 4226, 4288, 4416, 4624, 5128, 5152, 5248, 6148, 6208, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4132])).mp certify4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5128])).mp certify5128 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5152])).mp certify5152 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5248])).mp certify5248 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 7168])).mp certify7168 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x69301a0454a87620189648a6397763547a9350578a1894212273160, (packedPaletteRows 5 0x7c009a404d020e4115048)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98a62895a5142787381650967345743a76a49827a46460131105230, (packedPaletteRows 7 0x16400e8411408690414480e21150a0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x832417a278a17455638954096317a66309584798346a49212502810, (packedPaletteRows 5 0xd8043a4005011a408f0a0)) [(0x704959a3493851632768874250a56486307a596a879652121104320, (packedPaletteRows 4 0xaa804c882240870a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30a7597246723a8896650479a41a3582941053358a4942116601270, (packedPaletteRows 6 0x2b800b9008c023c82224095140)) [(0x3578648590a461339a2073a954a3787610928464275952115207630, (packedPaletteRows 3 0x56102a8115204)), (0x367852a78082693934a0934754128a764015a83a674942119501620, (packedPaletteRows 5 0xb9003c02554012410b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50486a72a786132794260459875984983450679536a462131105320, (packedPaletteRows 6 0x2b2013804a91054822a408d108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x251982176a69732846a95389a073746878a456a2785640131051230 (packedPaletteRows 4 0xac202508168109208),
    shareMany (0x8064a15583978241a63954093a737173598046934a6a46212205810, (packedPaletteRows 3 0x4e101f0093204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3546914860a28378537025a944a9857630a49893746922112701650, (packedPaletteRows 4 0x5e005610169015408)) [(0x30664798352a487985853a90748a39794051a617643951212206180, (packedPaletteRows 4 0x3c02551016480d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8956748a32a3616a286103549374515309684785a494a0212295810 (packedPaletteRows 4 0x9e003d021e440d208),
    share 0x23107819285462a4529697a3408764a38947a6a7689645131051230 (packedPaletteRows 1 0x7420),
    share 0x6410a918535768073926428679565459a472808532a982131041360 (packedPaletteRows 3 0x5640128415404),
    share 0x305513987689025461763a9484a78179854a302a743922162107560 (packedPaletteRows 1 0x15408),
    share 0x53471628287a92973a25a8746a869267085349a9456460131105320 (packedPaletteRows 1 0x13420),
    share 0x53681970728968a43224908577564a498a7356976a4642131051320 (packedPaletteRows 1 0x15420),
    share 0x27383979209864a43527564083a7a915a2678948a62645114051230 (packedPaletteRows 1 0x11900),
    share 0x8603a0464925a174789a49278056547935682aa7893a72131126340 (packedPaletteRows 0 0x0),
    share 0x38759638406a5278754308a1647613650a483754a399a1212204510 (packedPaletteRows 0 0x0),
    share 0x54031757887499362a29a6407a52868709a3456495a462131105320 (packedPaletteRows 0 0x0),
    share 0x572012643697a89732954a0867a345924580a78a962643181051230 (packedPaletteRows 0 0x0),
    share 0x644a6a39285467182989034153571a53698047a3987890212253610 (packedPaletteRows 1 0xb804),
    share 0x9140751688932a03a925570394654896076548258a7a82131641230 (packedPaletteRows 0 0x0),
    share 0x046596383a8473957a870a53241a897654108989245952112201630 (packedPaletteRows 0 0x0),
    share 0x0766a835697843495a9a04518458237a2490638376a931221102650 (packedPaletteRows 0 0x0),
    share 0x6582185056349348a76a094754856a7a043298397a8941221701350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4114]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4114] tree4114 (by decide +kernel)

private def tree4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x546731287354909a1630a15467882a8793065236789642194052310, (packedPaletteRows 5 0x158108c0225081e4415204)) [(0x502739a8583547a7614931276088a68490265a635946a2113402510, (packedPaletteRows 4 0x4c024c841e4087120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9244a6726537048a6132183979387309584638a4765680112592410, (packedPaletteRows 4 0xac803e010a804b104)) [(0x852327367348a941a86a62179a94a69705387849365640112052310, (packedPaletteRows 4 0x5e002d08268085102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a0451369062784a73928541297524a6890678945aa42113503610, (packedPaletteRows 5 0xf8109a081d009e4213102)) [(0x5430a794695827765768a3501a96680714a991384628a2113203450, (packedPaletteRows 4 0x3e001c808e2215102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x57447306569a809681a0a169823a358309674585934392112245710 (packedPaletteRows 4 0xac0846011e900f420),
    share 0x9324813a854093896a5740269a1a7436874527956836a0112572810 (packedPaletteRows 3 0x3e040e8409202),
    share 0x4265a123985034a376828a691a64630987458739a64790112452310 (packedPaletteRows 5 0x134802a012c8826408b202),
    shareMany (0x24685266983094a73a97340181a77309864598435720415125a2610, (packedPaletteRows 3 0x56040f0087210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x46a073587653a431946539a1028879792860a448a97952115027610 (packedPaletteRows 1 0x15c00),
    share 0xa788312067439a3a9744526098154693a087297436a645112052310 (packedPaletteRows 2 0x1e9013402),
    share 0x89206733a385a975846a69701465493187a5a172548572142012360 (packedPaletteRows 3 0x3640268413402),
    share 0x8a30a73696159a468396720855645789102a92a8174741223053160 (packedPaletteRows 1 0xb804),
    share 0x52873a6a0354715a996421783a6483596740498236a340112782510 (packedPaletteRows 3 0x17001b020d480),
    share 0x5870a4246435909a81382143a769a763795840367a9392112082510 (packedPaletteRows 2 0x2b200d804),
    share 0x572a84386a395731a7474281506849376489496238a690112502310 (packedPaletteRows 0 0x0),
    share 0x6a45246a8530a42187583179a6a8835907463759624740112236510 (packedPaletteRows 0 0x0),
    share 0x388a673959410875672369058654012a8794492176a671243023150 (packedPaletteRows 1 0x15900),
    share 0x51746788349094a1809a1275665a379206588563a74642134052310 (packedPaletteRows 1 0x15804),
    share 0x5649364430a5817593286179aa57735968402984a75970112286410 (packedPaletteRows 1 0x15804),
    share 0x3454812a9984309a758032a9761597680745873a2547a2113062810 (packedPaletteRows 0 0x0),
    share 0x2338457086452956197743a0296a45a9018691a6485a71723013820 (packedPaletteRows 0 0x0),
    share 0x0a72983756a147539569384024866980741a3645791951225108720 (packedPaletteRows 0 0x0),
    share 0x75a7883953404213607a5246964963890a5134a6518961227017320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4168 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4168]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4168] tree4168 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3687903405142a39552a8609442a878690431776983941215576120, (packedPaletteRows 4 0xac0255041a8115208)) [(0x35284a5067340a1980593742647268764091388769a981215635120, (packedPaletteRows 3 0x56012a4115204)), (0x3688927906394513a540a63274a28775403198768a9971216508120, (packedPaletteRows 4 0xac0255022a4209208))] [exclude, exclude, exclude, color 0x358502a247568a613598a7479867a2639409a7848901241163250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x809a38653a20476494579261a642596a58705187463941213305820, (packedPaletteRows 3 0x3d041e4115202)) [(0x3988a625092a374677205961aa79546a08945178463641213305820, (packedPaletteRows 2 0x1f0213402))] [exclude, exclude, color 0x347a655750286a499237a56972468a9745187436a401213301820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a8532860a9475769840a6735576794052a1312a489951213301260, (packedPaletteRows 5 0x98107c02250112480b202)) [(0x5067415539a0874934a8396159829276a48083a7452a86213206710, (packedPaletteRows 3 0x1e10170089210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x89305635470a96a84984735a47156415a87057684217a2312201630 (packedPaletteRows 4 0x6c024d02068093402),
    shareMany (0x57983465805764a043956276872996207418312946a421213a03150, (packedPaletteRows 4 0x7e0056011e8047202)) [(0x602538758347495a713460247a691590a6788a21459742312601530, (packedPaletteRows 3 0x5604268091202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x469584680128745a9751430a63a5268a3205197a592921237013840 (packedPaletteRows 5 0xdc007c0856012a810d404),
    share 0x139851aa670945563568709a446528846372a7896219a0231271350 (packedPaletteRows 2 0x1f0807402),
    share 0x46a5789709134a581780a21543a8852036a92956873931324402610 (packedPaletteRows 1 0xdc00),
    share 0x7196a2764309857596857a39a647584a1269a523461850213301270 (packedPaletteRows 2 0xf0803408),
    share 0x74593286136797a180345965897489a65247275148aa60321105230 (packedPaletteRows 1 0x9c00),
    share 0x546a7909a8238641259876a72a14831495709356874643216051320 (packedPaletteRows 2 0x230095440),
    share 0x327597256a8417a380645a3974983285394012a6438941216605170 (packedPaletteRows 2 0x2b0811804),
    share 0x65734157984a256488329760a19267789654586a431490213301520 (packedPaletteRows 0 0x0),
    share 0x8237a987094a25841473056195675602487a9573468a51213603210 (packedPaletteRows 2 0x13020d804),
    share 0x96412a67873a45589897624645895a973061213546aa50312201380 (packedPaletteRows 1 0xf840),
    share 0x48872437a49659a96301528a9763136a8547216548a670312201490 (packedPaletteRows 1 0x13810),
    share 0xa3963724a076625084a2539784a9690845715268417471312508630 (packedPaletteRows 3 0x1610230215804),
    share 0x0787a86568a1491a9593026743975262308a4291a58921234403170 (packedPaletteRows 0 0x0),
    share 0x0a7681559548366a72497055962a2380479a879a423a41321301850 (packedPaletteRows 0 0x0),
    share 0x7409725608678713912854aa59424836a9506913457851231a03620 (packedPaletteRows 0 0x0),
    share 0x278675048956a69a94027316934296043a587358416431321107520 (packedPaletteRows 0 0x0),
    share 0x02a49746a7358655908162782469736580a46517483951321301a20 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4256]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4256] tree4256 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa452967281057a2a38537620891678a268534a37645580141136420 (packedPaletteRows 1 0x7810),
    share 0x462a758a594023387950798621a187760a3815597a3952119306420 (packedPaletteRows 2 0x13008d480),
    share 0xa9723a6849027a724911a426826958835761a946735340154105720 (packedPaletteRows 3 0x460126900b404),
    share 0x309a268665409717356874a294a583785431a0784a3922112308160 (packedPaletteRows 2 0x1f0095408),
    share 0x8657945a123937561490726a8983a7763a589146753a30124104520 (packedPaletteRows 2 0x13020d408),
    share 0x7844a0a0096518956346349572a573646a7380976a88a1212297150 (packedPaletteRows 1 0x7810),
    share 0x4779828353a967365a40a947218348624a301556a43982119052670 (packedPaletteRows 3 0x2e102b020d804),
    share 0x8745905412364996a136837a2653a873896045a56743a0212285910 (packedPaletteRows 0 0x0),
    share 0x5448560a897306598926a1743798a163897540379a8a71212042510 (packedPaletteRows 1 0x7804),
    share 0x39745868a3248246521607a595a639a679083445763450121197820 (packedPaletteRows 0 0x0),
    share 0x86293a5a29866a45242870519348279475608a56743a50131143620 (packedPaletteRows 0 0x0),
    share 0x89663006a7042537a594a19783274598578640a8795982131241630 (packedPaletteRows 0 0x0),
    share 0x5a6765830694a734815038957487937920386a79614981221102650 (packedPaletteRows 0 0x0),
    share 0x5374788960a43859a08a3259441953690438714a3769a2112201750 (packedPaletteRows 0 0x0),
    share 0x68938052670a3586709a15642479a37680194334987971252241850 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4354]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4354] tree4354 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x302a98856845794a753541937068a37930428a764a8972116601250 (packedPaletteRows 3 0x3610170215420),
    shareMany (0x127291984862a083a7405194736a75640798758629a645331051230, (packedPaletteRows 1 0x5420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x75382904827369365426a074997a958430714167358642116051320 (packedPaletteRows 1 0x13804),
    share 0x35978a8365a73414a024967152697a649038473562a942115028310 (packedPaletteRows 3 0x36102b0095440),
    share 0xa48213809365275939568a721a616359874039756a4570712248310 (packedPaletteRows 2 0x13800d804),
    share 0x357a79845461834a839018a659796a6935401235674961227012380 (packedPaletteRows 0 0x0),
    share 0x5943297897184664753263a850163a8675948726439340112502710 (packedPaletteRows 1 0x5810),
    share 0x577634986918742a5974325a19a583695047a5683294a0112203610 (packedPaletteRows 1 0x7804),
    share 0x8aa6345925467a2580928a413538736980454852637321912709610 (packedPaletteRows 1 0xf804),
    share 0x244630869325917535a789412964735986403854976650112278310 (packedPaletteRows 2 0x2b020f804),
    share 0x5376894765389247301a8492656a3891a0578431795641224051320 (packedPaletteRows 0 0x0),
    share 0x374927088a6239a186276530a194659540785a98674982113054210 (packedPaletteRows 0 0x0),
    share 0x477a38920695738a3156098a4564390a58725826a17651241102340 (packedPaletteRows 0 0x0),
    share 0x7385690945a75a47894238a0681646570891a163597671223013520 (packedPaletteRows 0 0x0),
    share 0x45677a038a15356899470386191456084972825967a671223302510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4360]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4360] tree4360 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x32475993617834486a76938517a52985174092685a7581026012430 (packedPaletteRows 2 0x2b0095408),
    share 0x9a678a5915079a6751441863973648356487429576a380212402510 (packedPaletteRows 3 0x57002a8415408),
    share 0x12871a745674324629a2a968596a953680743514897648031051320 (packedPaletteRows 1 0x13804),
    share 0x63274879a81395a3890a625975a4835960475842a63452112607810 (packedPaletteRows 3 0x56100e9007408),
    share 0x94816a3772948a73651403959846730958461367958640221581720 (packedPaletteRows 3 0x56012a8409402),
    share 0x8795635976842aa41864278932a5916a58709164735491024015620 (packedPaletteRows 1 0x7804),
    share 0x92756364873049315878a45194761a3875465829367a60212902310 (packedPaletteRows 0 0x0),
    share 0x582a2390a43798798166a45135868359604764a5728371012645910 (packedPaletteRows 1 0x9840),
    share 0x89223a309543687957254137561a537980466a45978a61012872910 (packedPaletteRows 0 0x0),
    share 0x2a392a09754aa37564528017461953690847974356a451612072310 (packedPaletteRows 0 0x0),
    share 0x165a1647839a82a375714069584203a47658749865a643221051320 (packedPaletteRows 0 0x0),
    share 0x0879136954216a876515304894a589587046369457a961223403120 (packedPaletteRows 0 0x0),
    share 0x6336248957965798a4857212a1587518306994a7536a71024014320 (packedPaletteRows 0 0x0),
    share 0x664a5a736928a84395937a227154845790619357614371023015620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4368]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4368] tree4368 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x589132496245a88246a367182092a87995473a75634a41031601520 (packedPaletteRows 0 0x0),
    share 0xa724537838451646893820975a14a99380a459a6423951612207610 (packedPaletteRows 1 0x7840),
    share 0x2841279a85643239a8598a1725726973906571956a4640138501320 (packedPaletteRows 0 0x0),
    share 0x5776846a4a961773598512304825a334586a2689457a91029302610 (packedPaletteRows 1 0x9840),
    share 0x732645878376186936410a527a5739a681533a81459590412204870 (packedPaletteRows 1 0x5900),
    share 0x183619053274498a7975480638674a27096a7462981642531051230 (packedPaletteRows 1 0x13810),
    share 0x576578a30826956a4024a85934a935a974862649371691312201750 (packedPaletteRows 0 0x0),
    share 0x6334577485091aa93688a2647978a66283592a69375571021102340 (packedPaletteRows 0 0x0),
    share 0x63259338587a529a1840a69377a684674981a471625471025106230 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0xa3568724a71968a9495682a03429766983145314687371025405120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4612]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4612] tree4612 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x46a33929a1458257a51862709958676503981a75634a71024416320 (packedPaletteRows 0 0x0),
    share 0xa56387430875786535420961a315a9931a471978463976212402850 (packedPaletteRows 0 0x0),
    share 0x52944a965713693a53a062841a588369704523589a7a41012862910 (packedPaletteRows 1 0x11804),
    share 0x2694403a582767a1585a9429a651538970468943a67a51012269310 (packedPaletteRows 0 0x0),
    share 0x4213347653a975658724a039a864630178492849716a71052682150 (packedPaletteRows 1 0x11810),
    share 0xa18a5647507856947912a833789a8359764013a4896692021431520 (packedPaletteRows 1 0x15804),
    share 0x57294839608a6373a1806759578a068275947654829642131051230 (packedPaletteRows 1 0x15810),
    share 0x4279980834a2275468a1730593a9866207847582496645131051230 (packedPaletteRows 0 0x0),
    share 0x735845540918a674926a0356957a86a4273924a9367371021162450 (packedPaletteRows 0 0x0),
    share 0x9a9372596836a152548a3076728482034796a842931481561102950 (packedPaletteRows 0 0x0),
    share 0x64a5549730375844306278a7a891258a761962958a1871023312540 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4864]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4864] tree4864 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [4114, 4168, 4256, 4354, 4360, 4368, 4612, 4864])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4168])).mp certify4168 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4864])).mp certify4864 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x725302978334a67516848623059974a8689107a8467641412052130, (packedPaletteRows 4 0x39101c822a21150a0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x429958a4866450938617512743a37935867467325897a1012032610, (packedPaletteRows 6 0xb801550099105480962415082)) [(0x87239a02586a03969517914765a4783586744395a82a71012642310, (packedPaletteRows 4 0x2e003d008a6007220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x389a453866804151752445397265467a217a98a96787a2013203140, (packedPaletteRows 4 0x9e003610228115220)) [(0x52734987a8635099643831a6475798141492a756a29641026051230, (packedPaletteRows 3 0x46100a8407208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x578867346a2031596591a8743147a9a592643a59482932013207510, (packedPaletteRows 7 0x364012810f402498044821a210d102)) [(0x4788563a5190426a39a1587349471826945839674a2a52013207610, (packedPaletteRows 5 0xfc006c80348096210b102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51a2640963851a967462087a574356754a9143a2579980312732160, (packedPaletteRows 4 0x1a014488224111202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x258496882a517406937573a2694375a23a956146735741014038120, (packedPaletteRows 2 0x2b0813420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93663488545097678a23a145726a38897a3427594a8a41012201960, (packedPaletteRows 4 0x5c202d200e804b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6954478768a036585473a58295a91791634a147a396a32012201480, (packedPaletteRows 3 0x4610269007240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8a3257465605741983927a84558369a4893679a2483941012602150 (packedPaletteRows 5 0x7c00aa4055082a8107208),
    share 0x5827643973768524368a304a695a97148a9207194a7642115501230 (packedPaletteRows 2 0x229011408),
    share 0x8366a8757142908795125a639744567542a64139652922013043180 (packedPaletteRows 2 0xf8015900),
    share 0x39574288441a9066a763a5974a87637163282759a81681025015240 (packedPaletteRows 2 0x178013408),
    share 0x7a83264859086596a3a1857421357a64a9579231476432012701980 (packedPaletteRows 3 0x35402a9015402),
    share 0x7385a8942130a126376491578675893587645649382942012065310 (packedPaletteRows 0 0x0),
    share 0x92256808478041a497354582396673457359686a937351012a72140 (packedPaletteRows 0 0x0),
    share 0x98624598732086556374a4736925a453a87979413a5431012201860 (packedPaletteRows 0 0x0),
    share 0x428a8629567809a5375971834739519734565a673423a1012402610 (packedPaletteRows 1 0xd840),
    share 0x724a40268a09753769863145a9a6833785643497582861012532710 (packedPaletteRows 0 0x0),
    share 0x1672a1958a3048243694a87259587657649a4856971643021051320 (packedPaletteRows 1 0x15900),
    share 0x34a54872a073545273983264a936a87a58967289461521012901730 (packedPaletteRows 0 0x0),
    share 0x8445326936305a718659a48733a578617a2525897a6671024014230 (packedPaletteRows 0 0x0),
    share 0x83527379456082693a5a18627694a764a93571364a9471021051320 (packedPaletteRows 0 0x0),
    share 0x5238673340a984671a57349689a875651a79829561a671024402130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4116]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4116] tree4116 (by decide +kernel)

private def tree4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x536409819aa79261a64795304726a5815740964378a641223053120, (packedPaletteRows 6 0xf8011804aa402482224095108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x23a489139736574896a527069548a169a45875623a4640112052310 (packedPaletteRows 5 0x15c008c805442222053082),
    shareMany (0xa91639605a845a658495832707a542098176831729a062143213450, (packedPaletteRows 5 0x7900ac0234809e2051082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35776219a094238954660853a483a1852076a43a857942119607210, (packedPaletteRows 4 0x3c022d0212410d108)) [(0x2857a742649a310963462807551a970a39685475869643112052310, (packedPaletteRows 6 0x2380138408a0424901e4093108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x958a32499618734687260458a71945638a79275a648640112052310, (packedPaletteRows 6 0xf200b4087a013c820a4047102)) [(0x8532921a96738a943726045a487135846a794653a98640112052310, (packedPaletteRows 4 0x9c802d020a404f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x796a53404427819829aa250835176a63598047a3569892112075410 (packedPaletteRows 4 0x4c201e0126810d204),
    share 0x93584260878620a14833a597464375a7935059a3618a61212059140 (packedPaletteRows 4 0x7c2025021e4811208),
    shareMany (0x583986479a1785343956a5740564470a39623271a69642121102350, (packedPaletteRows 4 0xac204520028091402)) [(0x5a204123789436a96587043926717359804623a7458469112807510, (packedPaletteRows 3 0x5700230815404)), (0x54904158a2a386753767243908a173098546362a548a89112709510, (packedPaletteRows 3 0x161012900d402))] [color 0x4089366971495375a476048a576832a7069a17825632121102340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68422144aa9533a97860397a538173096845528764a390112752410, (packedPaletteRows 3 0x3e01229013204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x35462a5890817456973a208634761975043689897a4962112302510 (packedPaletteRows 2 0x1f0095500),
    share 0x72a02479385163a89a78629405781939876535a6847644112052310 (packedPaletteRows 2 0x2b8005402),
    share 0x236732a980a5914439757840616887a40359492837a645112052310 (packedPaletteRows 3 0x5610230095404),
    share 0x728923456a17248673a9584397188903a6574728396640114503210 (packedPaletteRows 1 0x5404),
    share 0x529819407359aa76828607446a718374a659759238a643112052310 (packedPaletteRows 0 0x0),
    share 0x34608348656129775a97a320448913759a6048874a9922112058610 (packedPaletteRows 1 0x7804),
    share 0x539384248891a7568a32769a02a716a364757245638640119502310 (packedPaletteRows 0 0x0),
    share 0x7804213a58435976a78902a468616379504852683a7369112402510 (packedPaletteRows 1 0x5900),
    share 0x4a5a51338764968252907a864a918379054625784a3780112263510 (packedPaletteRows 0 0x0),
    share 0x52726a8035418869a94206a915474a93765886a3495643112052310 (packedPaletteRows 1 0x15804),
    share 0x5937894081a93346728540747916835704967623859642112052310 (packedPaletteRows 1 0x15804),
    share 0x0875a728469351aa39762a450419389084533546278952116602710 (packedPaletteRows 0 0x0),
    share 0x3449a13096728a57697804582a69538940167568143a71227053120 (packedPaletteRows 0 0x0),
    share 0x057138a5976033947a925044658167409a583247986942112862710 (packedPaletteRows 0 0x0),
    share 0x60158865732a043726902744a738740a6983374951a932191146520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4144 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4144]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4144] tree4144 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5a336a1468965717894870a35269872a2598a445719492013203160, (packedPaletteRows 5 0xd9007c083d081e410d108)) [(0x647535166428a7857949302856a19a25289467a4731a82013301450, (packedPaletteRows 4 0x7e004e041e4407120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8972a217864593769855340211a637358647423578959601204a810, (packedPaletteRows 7 0x564026811530029101c808e2115102)) [(0x27468a1095a4781359760931245a63368547a832694375012246810, (packedPaletteRows 4 0x8c803d021e8051120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4786915653927863380a754995748294a161a3846254201320a170, (packedPaletteRows 6 0x1f800d9003c083c821e220d108)) [(0x317489256459a74866a0235899a6425971a458a7431a62013301720, (packedPaletteRows 5 0xfc008c800d0222210f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8077a94939580651a64436085296435748937aa5847a52112273160 (packedPaletteRows 3 0x1e04029007208),
    shareMany (0x73965738685967a8423260745a9a5434895191a8423541012201870, (packedPaletteRows 3 0x160412440d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x48967123782a902658935746a743655a8379539a872920112053160 (packedPaletteRows 1 0x11408),
    share 0x687434a32a9875357251790649a62125386aa625843741014062810 (packedPaletteRows 3 0x4700170213208),
    share 0x3954175746a49362a3954190827a6785738a568257a281021061340 (packedPaletteRows 2 0x278013408),
    share 0x642391687a04757685408a52693546587a9459a8237a72113302160 (packedPaletteRows 3 0x27000f2009402),
    share 0x5922318657034887a94846753384a94357694a95362a90112602180 (packedPaletteRows 2 0x26900f420),
    share 0x354628347624a9a7815970a34938457691588159372782012051640 (packedPaletteRows 0 0x0),
    share 0x6439a858643771843358016291958a403567526741aa22912705480 (packedPaletteRows 0 0x0),
    share 0x368921a6754938586437402856a4976a83457137419172012502360 (packedPaletteRows 1 0x13900),
    share 0x246a6948792a76368244a0285395343891a79a75381581012301640 (packedPaletteRows 0 0x0),
    share 0x627495656530789851339274a81a39473a683a28461a70112402650 (packedPaletteRows 0 0x0),
    share 0x946758a4a39715547a16809433246a8532675719862871021032540 (packedPaletteRows 1 0x15810),
    share 0x4893a17946087542a5360842967345635987298537a870112263140 (packedPaletteRows 2 0x2b200b810),
    share 0x769503a93428298a5a407896364375a7641558a3712481012267190 (packedPaletteRows 0 0x0),
    share 0x5498324a357698281a76a05297936a6185374a57913371024014820 (packedPaletteRows 0 0x0),
    share 0x834963552389765a8947106a25a7266483956195a48a71021041320 (packedPaletteRows 0 0x0),
    share 0x98364795269aa5123248a0576578a36375816457813371024014920 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4164]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4164] tree4164 (by decide +kernel)

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x749982345a1576176a448a6725a394a607195368529653012203140, (packedPaletteRows 5 0x590099104448222111104)) [(0x749385395615279671448a762578a412046859a6493682013203170, (packedPaletteRows 3 0x5601222415108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7865137254298798451496264a519806a5732a76438493012306710, (packedPaletteRows 5 0x11408aa015482164055104)) [(0x9865a742541a5697832417a1a897750638492796438483012302510, (packedPaletteRows 6 0x1b801590069022c80aa208d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6584962927a98327546247a8981a75759806a136745a41014051620, (packedPaletteRows 4 0x3c021c880e4107204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x719a48585548a6274936392753a619a073845637421436012201890 (packedPaletteRows 3 0x4f002a4415202),
    shareMany (0x264352073a5698a15869a27439748309674597a45385710128a2610, (packedPaletteRows 3 0x270023008d402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3955a27466194334774298667a3579860a532a36975a81012052140 (packedPaletteRows 4 0x9a044501224111202),
    share 0x36214978a738a65863951923497a85460359785674a782012402610 (packedPaletteRows 2 0x2b0095480),
    share 0x7254819a043508694756a829358369345687962a475890112732410 (packedPaletteRows 1 0x5c00),
    share 0x82796387a31475489a3a92465456540a18676572498a53012602130 (packedPaletteRows 2 0xb8013900),
    share 0x37462a3436975884556419a9158a175a02988269a37582016071240 (packedPaletteRows 3 0x1e012aa00f408),
    share 0x9871249865305376a41a7397a69463098745a514796360221451820 (packedPaletteRows 3 0x4520228411402),
    share 0x6559236489a4171938a412a6776a4383790645879533a2012052910 (packedPaletteRows 1 0x11804),
    share 0x4969a8475748265796352a3848a5733759a636214a7a61012301980 (packedPaletteRows 0 0x0),
    share 0x28479623443715693576254916a85379064885a3697971012082310 (packedPaletteRows 1 0xb804),
    share 0x9a8764238574a95374935265391827509648627853a48101a602710 (packedPaletteRows 1 0x5804),
    share 0x45326a424053a78157368926179a83690745785349a5a0112276410 (packedPaletteRows 1 0x11804),
    share 0x7652a978160aa38969271051a43503596748642789a3a8412052610 (packedPaletteRows 0 0x0),
    share 0x54636a2023901597586817093164980857467894a62892413372510 (packedPaletteRows 0 0x0),
    share 0x63a2387657845a643491752785a235480a769145a38471021061320 (packedPaletteRows 0 0x0),
    share 0x323718568597a3764428a654a6826509438776a5341571021401320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4176]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4176] tree4176 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3726a946954a37a5749143658026941871326a87369582015021740 (packedPaletteRows 1 0x13840),
    share 0x47938a620a16788a9245638092756424596aa639754972113053180 (packedPaletteRows 2 0x170207410),
    share 0x796a76a88235106a7235089414139735864752946a3382012459610 (packedPaletteRows 2 0x278003408),
    share 0x345689831276a9137742a16096a8757938a59674538582014024310 (packedPaletteRows 1 0x15408),
    share 0x894976785013513891639a0424a7593687456243587a22012546810 (packedPaletteRows 2 0xe8213402),
    share 0x384943936128502917585a026737568a76a98156734561024714920 (packedPaletteRows 0 0x0),
    share 0x8593a478073a15268734a0396217649706a86952487361512209510 (packedPaletteRows 1 0x9810),
    share 0x264a4879893065a169845762367354759a485872a19980112207160 (packedPaletteRows 0 0x0),
    share 0xa9387a5845a730546642057132546964187a7382469971023612850 (packedPaletteRows 0 0x0),
    share 0x85248639a53852796674925084635763491a9781423a31012074150 (packedPaletteRows 1 0xf810),
    share 0x46272995871383a573214a6091436a3786457953a48695012042710 (packedPaletteRows 0 0x0),
    share 0x94a5233873564961795346a088697a6718a22a58619471024012530 (packedPaletteRows 0 0x0),
    share 0x5385933847a926a7494a68703a71436248917196a25471025015230 (packedPaletteRows 0 0x0),
    share 0x659a9a745386a6745834127093857a62918a2746895471024012630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4356]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4356] tree4356 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3704298459861093a6534a7284a583785a6410876a9921212057130 (packedPaletteRows 1 0xd810),
    share 0x36921384a427569831576420a6a97878a3695346798480215501320 (packedPaletteRows 2 0x272015840),
    share 0x346897860a8924a175674a319856725a43804263a78971219305210 (packedPaletteRows 2 0x2b080b810),
    share 0x5a89250832461a9754a3706a746973690548438a972961212048510 (packedPaletteRows 2 0x23200f804),
    share 0x692465951a9383648201a793a87283790645516a483a70121385620 (packedPaletteRows 0 0x0),
    share 0x344826a7503879661a70593815762698a1549645a28590123314270 (packedPaletteRows 1 0xf840),
    share 0x5a87846470293163298451a4159a738965409245736a90212638710 (packedPaletteRows 2 0x1b080f804),
    share 0x84629701753406a3937251a9497a58684a70456a728591232081630 (packedPaletteRows 0 0x0),
    share 0x5a073686698410459059726428a5729083a437945a8981231127360 (packedPaletteRows 0 0x0),
    share 0x8579254608a54170619327559a8637a04968931684a681231703420 (packedPaletteRows 0 0x0),
    share 0x02958769307a14554a8612746a81785634a03872459971232408310 (packedPaletteRows 0 0x0),
    share 0x6435850571866a776a410955287aa74602384879a32981231024350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [140, 2688, 4640]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 4640] tree4640 (by decide +kernel)

private def tree5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x44a97105569837732593126084a86942876045586a9952131021730 (packedPaletteRows 0 0x0),
    share 0x9651428306a435351a6706a98465977a038195a7483942172802160 (packedPaletteRows 0 0x0),
    share 0x470628867340356a75784139249a7563a598402396a9a2112051670 (packedPaletteRows 0 0x0),
    share 0x6657875734693a9450485a32749a1879483061386a9982112201650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5122 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5122]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5122] tree5122 (by decide +kernel)

private def tree5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x55948767436a187a46548a903a23596937828962a57371021102640 (packedPaletteRows 0 0x0),
    share 0x55742864945328735436017a993a686397a8876a925371021106240 (packedPaletteRows 0 0x0),
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5124 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5124]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5124] tree5124 (by decide +kernel)

private def tree5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7301a4948329704352696385779864678a902519764645121051230 (packedPaletteRows 0 0x0),
    share 0x59a37678689a8254643192a53724364a50986948375471021103620 (packedPaletteRows 0 0x0),
    share 0x5a36375360486498a6495717a82994857a322935418471021102360 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5136 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5136]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5136] tree5136 (by decide +kernel)

private def tree5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x443a95085a27627858936140aa69747806459a34287582113063210 (packedPaletteRows 0 0x0),
    share 0x4463a7856894276598327a492a8575604189a391675571023103620 (packedPaletteRows 0 0x0),
    share 0x4789655a242754343206819a68375634798a8a65937371021106520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5184 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5184]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5184] tree5184 (by decide +kernel)

private def tree5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x348368276049926a5a95724188459a7865407a951835a1023173620 (packedPaletteRows 0 0x0),
    share 0x5a68587346a949516245a078a975647028a92679318371021142650 (packedPaletteRows 0 0x0),
    share 0x4a5645382027489932718a63857656a947307639a45671021135420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5376 : Classical.choose (branch_form_goal 1 4 [140, 2688, 5376]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 5376] tree5376 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [140, 2688, 6160]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 6160] tree6160 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 4 [140, 2688, 6400]) :=
  from_hybrid_multiple_tree 1 4 [140, 2688, 6400] tree6400 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2688] [4116, 4144, 4164, 4176, 4356, 4640, 5122, 5124, 5136, 5184, 5376, 6160, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4144])).mp certify4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4176])).mp certify4176 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5122])).mp certify5122 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5124])).mp certify5124 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5136])).mp certify5136 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5184])).mp certify5184 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 5376])).mp certify5376 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2688, 6400])).mp certify6400 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H4_R1.H3 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H4_R1.H3 := E19OutsideMaskedGroups0.checked
