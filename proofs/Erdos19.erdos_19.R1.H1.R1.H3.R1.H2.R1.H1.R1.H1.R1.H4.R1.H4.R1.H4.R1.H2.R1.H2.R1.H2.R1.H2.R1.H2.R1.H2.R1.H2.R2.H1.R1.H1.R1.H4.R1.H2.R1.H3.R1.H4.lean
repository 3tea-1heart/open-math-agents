import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2320_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x49a78661b50341385705728926a80b76a372986b5623115402310, (packedPaletteRows 9 0x178409a404d10268115220a90114422e180d090)) [(0x41a5b7940539a6a547254b68b76763490891a6733623121021950, (packedPaletteRows 14 0x1a8411402a9085481224041140588444408218110828821140c1e0285012)), (0x4985b46475031a35923a086bb8606ab1416b8a922623129104530, (packedPaletteRows 14 0x1f080b5007a204d0422441120478a02c4116204f0c068503c141e088f042))] [exclude, exclude, color 0x9b74123906487357b609254256b597574961ba7121334602130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 43,
    color 0x421096169374a58a53208764784a6348075567485813221701320,
    color 0x3649234478520a51a93586927a8695a38a8369141702161054320,
    color 0x3870a93244651a27457398069a8408675615798a5811223603120,
    color 0x72a401795853a04562087669536708495a8136945813221647320,
    color 0x304a276686593497858a0476725956830a235a795712141102340,
    color 0x413a24975697a527346850298a55648a7971a8433702131061420,
    color 0x35462a8836937a874669a597645230a9871a94821702151052460,
    color 0x4137629686530a9578048a9628a95a307427a8255732141041360,
    color 0x4531723a25493a9487678398a8675402a61a58723702161061490,
    shareMany (0x3248637996a857650b5843a8b75642089459a6325712113042610, (packedPaletteRows 8 0x9c205e012e8205408b9024480a62817108)) [(0x473504862697424a3560876ab851360baa87235bb712117053240, (packedPaletteRows 9 0x118049a204cc026421320499014c42262093102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x31492a8768765a385239a779485610394a376198470215a051620,
    color 0x32498403a560865a32816a9447a76a39480984375711225061320,
    color 0x314a73492539a8692352804a78a6a785995148766702161051320,
    color 0x314a84977529049758038562a86590437561a4896722131031420,
    color 0x32456803459a7839817a059a3765908a3a7248396711262052410,
    color 0x354a2316678986436a8945736251983a08917a234702154051260,
    share 0x453297748624b9a63868a302a780568a947b5a393712151061420 (packedPaletteRows 5 0x11840bc022d2016840b410),
    color 0x3246589385a377694a405893197679182a8321675702145102640,
    color 0x42369385168a49745a47533a4750a2369a6573925702171102640,
    color 0x483264640619853a5930a872a95a80462a7689343712153052610,
    color 0x36489a75241a587427a30689246073a18134a7855702165163420,
    color 0xa5383a2749075725980893a469197a05831746355311224401720,
    color 0x3495a783159876853a75a409a2668934227349a84702141102350,
    color 0x35503678649a0a6123423a89996a4827024856378712175045610,
    color 0x35987a63146595a7688a73a297685209429647854702131102630,
    color 0x5a096535679a8647248603a784807235982139577912141302560,
    color 0x34972a5363428491a9582715645a781306735a948702189105320,
    color 0x3564871490aa653723a5799a25679a84072498568702131162430,
    color 0x3564491479a5698323a80778396207845a4725698702151162430,
    color 0x247659a7053869a6453180a74876a0985592a8768613212012930,
    color 0x342a640580779134678a359a84516798082756415613252012430,
    color 0x6039522561749258947081a7634a5807685176937613241043520]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_2688 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 2688]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 2688] treecertify2320_2688 (by decide +kernel)

private def treecertify2320_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x624130a08458a1439638770654597a75018529a77413262812360,
    color 0x358646915a7249a0943867a862a871375712598467021540219a0,
    color 0x308595a468354a61748aa47209794079313629852762125103640,
    color 0x6a450733982832a4469a67052989a403873815645811217067320,
    color 0x365475385126a4018924078936a3896083447a354722117065210,
    color 0x31944366583698a7a89424a07687a7539a6179385702121021340,
    color 0x3a645687593647a15726398498a4038a7875921a2702121103560,
    color 0x370549863414a79a4967906a8285363508767a535722121103490,
    color 0x184709234695367369a8a501658a3587671835a95622419012340,
    color 0xa0942573486873a3568a259478953847039a42564512116602310,
    color 0x34149a8683537a675427698359375049a6124a9587021a1021430,
    color 0x38065a246965083a95789731a64a9783920347255711275201860,
    color 0x36274874564537aa95381a490687a987592a53675601212012340,
    color 0x371663048a859069a5432579a8469a470a1497364752121021350,
    color 0x3476946473250a96a8089a67a368074939a835715711212203460,
    color 0x31744665386a1271a9a5304898585936756a37824702124025610,
    color 0x39647505842430686a396a9382a567395404a7955712171021460,
    color 0x396564257814039a39867a2485647a64948a23768702151102350,
    color 0x36620574381596094a355687a8743a78957982348702141192360,
    color 0x3867696413a5709a5825403743a07486a94537685712125024610,
    color 0x3452696964758537817082a4a5416a09598275138702137132640,
    color 0x38639502649a71438a574809a6527985a72843514701214512360,
    color 0x345579745886430a9746286a9596a036a87a89736712121021450,
    color 0x365934a4638607117958098742670a5635a782962742129103540,
    color 0x3566574538a463914327a2798797940a6984a6152702121105430,
    color 0x3260a794736538aa5849507274984307aa5946285712115024310,
    color 0x37527a54306519a368468237a43640819159467a8702127194530,
    color 0x38557661745096a9342908a5a841a93849178a634702127321650,
    color 0x36484650854a178a59239a049a4153968a7398655702127123640,
    color 0x1753768463509a824559a07692509a6726a197384623141021350,
    color 0x694075827546089715318694a295a486025689374613217032510,
    color 0x96585467054a14a67870a385a7980461912439763623132102450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3076 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 3076]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 3076] treecertify2320_3076 (by decide +kernel)

private def treecertify2320_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x98510142736480758a676854a9545693720236496413221091380,
    color 0x3415837a464509568a7893749a467358271a25362702121061540,
    color 0x3404a37786579a562326590a8966095379a345185712124104320,
    color 0x9a6779a5303489395a508686434056a8727836544611212207310,
    color 0x9a0527a5645088276a389264769469837504359a6a13121143520,
    color 0x31946a78668457952a25a093578563947a3159744702121031620,
    color 0x38255a77464981763a389496464930a87a2983764701212062a10,
    color 0x392667387568aa892543a60781904a1523947a385712147041260,
    color 0x319624755483a75a91749686a65a28043a9354624702119062510,
    color 0x3a25749406358982863075978648709a245637295712113064a10,
    color 0x3594a87a613631282785497a94593687084659731702121045620,
    color 0x325648730457a86432a91065975653908a7a75344711224061320,
    color 0x182337a5359477a45641690867a768a3592a63875604212012340,
    color 0x3a866a79948756458a07146922534907859748a34711236032510,
    color 0x32a68459053a8653697a48875745396a09a234754711212062310,
    color 0x3214a9676439735a856971a61453a796079235a45701252042310,
    color 0x3760841595a786485aa3704945a849320151943857221170326a0,
    color 0x3766571aa49875493623490886a5826179a248164702134102530,
    color 0x366934a51408725978a6544768543a96778a54635702121103820,
    color 0x35604367857a1978289034912a462805773864954712143052610,
    color 0x3566a47460a19a38235984a8785029167948265a4702134152630,
    color 0x36647a84961a58292038579a71587a069539867a4702123153620,
    color 0x3a567986745a09682a29458748306a189437596a5712127041620,
    color 0x3749a86a1583723954a965085746579a485369474702121106320,
    color 0x3048a67916798293466453073a507238993875a24752121105860,
    color 0x36428049159705789a37a28a59637a8457653849a702121163420,
    color 0x3847a2936570854aa67048589065a397224687354712114062310,
    color 0x37523a48641689578a6952976146398a0a5486935702125103420,
    color 0x394a701697327384586a49a59654738a086549a74702121165320,
    color 0x8a309764457393485a2157099a8326a78759238a5612415012340,
    color 0x19554a78706826353670a96a804526978a8179524623131021530,
    color 0x845619a54769a83439a207679046729187248516562313a102430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3200 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 3200] treecertify2320_3200 (by decide +kernel)

private def treecertify2320_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x648138a005745734aa57380568479534286097197369a2121621350, (packedPaletteRows 4 0x4a045488222115024)) [(0x54109731247863a5082563076849543684097593a54a71221691320, (packedPaletteRows 3 0x3c5022240f108)), (0x863250a35694975403165a07864746a17093852973a4a1212812360, (packedPaletteRows 2 0x230815204))] [exclude, color 0x782093a2a497a34817853065744693147984361998521125023a0, color 0x89a13560754457a0279058646480236498719768a632121821350, color 0x5120974276449897631058748a54837905653a96a632112802310, color 0x8520942351443a681378606754695463058753a9a672112802310, exclude, exclude, exclude, exclude, exclude, color 0x4a26632a798543315860786459783640a9543a577502112892310, color 0x6245a8164a850951673087649867a301495924a34931212752360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4114 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4114] treecertify2320_4114 (by decide +kernel)

private def treecertify2320_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x58639a752498932401378a567847a67142a964291734a0115035280, (packedPaletteRows 8 0x8e001620228115300a88114281a104d042)) [(0x91346a658243280393927158764674a279465892a73740115a05210, (packedPaletteRows 5 0x9202a8a054482a21110a0)), (0x948845a61372270947192a5768336469a834a2539646a0115305210, (packedPaletteRows 6 0xb0811280891044809e2415042))] [exclude, exclude, exclude, color 0x379576426138031a47956873468a3954682a95649420117805210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4116 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4116] treecertify2320_4116 (by decide +kernel)

private def treecertify2320_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x312546a09a36894206281057864a746083a928a9473487115975210, (packedPaletteRows 7 0x1e800f080b300590134421a2045082)) [(0x69a59702134634280186705786447a7803a986a5293a82115395210, (packedPaletteRows 5 0xba009a043c5012210f102)), (0x9620848a8a3523974a259506784a7345320971962a3371116406280, (packedPaletteRows 5 0xdc007901244212204b050))] [color 0x5690284a4813a275519a705693a353a4608893249412187706250, exclude, exclude, exclude, color 0x519369a7a3282359816057947643706a884a2653a702119856210, exclude, exclude, exclude, exclude, color 0x8a2963434681a72986955764497307a4894a52837502151103260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4132 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4132] treecertify2320_4132 (by decide +kernel)

private def treecertify2320_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x87437684153906534159706879a5a3607945598a624492112208310, (packedPaletteRows 7 0x46011e810f402a9021c809a2115044)) [(0x57693358491504a632a980678897a8304765287a6946a1212405310, (packedPaletteRows 5 0xfc00990214808e2045042)), (0x367549572839068342a470657a4845a06938798a614891221105320, (packedPaletteRows 4 0x3d003502164053108))] [exclude, exclude, color 0x45693690926184a08a370785a7805384796a57948a32121156320, color 0x685037349258961956068756aa74890359a187541a32121704320, exclude, color 0x4972367391808a348a96065775863094882957646aa1212402310, exclude, color 0x1897871932a5641687046854606394a574a358796a3a221509320, exclude, exclude, color 0xa67983552941739846078658a784690a535167a41642121a05320, color 0x8a4373917972346295086558a05398a4729a58647a41212508310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4144 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4144] treecertify2320_4144 (by decide +kernel)

private def treecertify2320_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x78903a622a34254864589508793973342a9016a9564451165107280, (packedPaletteRows 7 0x47001f400f8048a0454482a21050a0)) [(0xa6417984062337048a25950689373a3290654719354492181571280, (packedPaletteRows 6 0x2b4015880ac0235081a8113108)), (0x2189346059327230678a4056793a9734079628a1264768151481250, (packedPaletteRows 4 0x5c404c8812210b0a0))] [color 0xa12647658a9543757281578349a97832046389648902115046210, exclude, color 0x37a2894a96045a284571506783935583629296544601174189270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4162 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4162] treecertify2320_4162 (by decide +kernel)

private def treecertify2320_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa650889213844230419725067839a42430a923569a43971157a5210, (packedPaletteRows 8 0x6e0056801a900d4206a044448222111102)) [(0x916a457282a9704332685057684683340679798a4634a2151301250, (packedPaletteRows 5 0x118801a0154882a420f082)), (0x21409382a5737340458a250769389732a0989a168247a6151691250, (packedPaletteRows 5 0x922038841c40921415090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4164 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4164] treecertify2320_4164 (by decide +kernel)

private def treecertify2320_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x263a49a8397289641275656845874a053287749251385013110a260, (packedPaletteRows 8 0x6e0035022a501520298904c421220870a0)) [(0x74a145269230597a86297578367a280934563158624a90131841270, (packedPaletteRows 4 0x4a102502162113082)), (0x732138705a465a62962a75784695280943564152983a60141831270, (packedPaletteRows 4 0x3a101d02222411108))] [exclude, exclude, color 0x2187a549375938a893766985546a6280547a14624530121021390, exclude, exclude, exclude, exclude, color 0xa4963678324782a1398758647a520a46767a45139450131105280, color 0xa28387a39422a463585874793570493a646925139460151107280, exclude, color 0xa1426398082a68a6925873498270934566712a947650171341280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4176 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4176] treecertify2320_4176 (by decide +kernel)

private def treecertify2320_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6157aa40374892309a2615089634670236948783574342115985210, (packedPaletteRows 7 0x3e8023080f220590854502a2115104)) [(0xa4672923436059a88a972508973386291043567a564671147501280, (packedPaletteRows 4 0xac022508222413108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4226 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4226] treecertify2320_4226 (by decide +kernel)

private def treecertify2320_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x46a8398583929436524a15673a97371a20681726a54760115048290, (packedPaletteRows 5 0x58404c023502224053120)) [(0xa84569703123724a16a24586379a620439872a95784490115385210, (packedPaletteRows 6 0x23800ba00ac02450226240d104)), (0x5a8943752164629a16a29578373a2943807689267346a0115045210, (packedPaletteRows 3 0x55012a8051202))] [color 0x35169087947a2689a24541572854560798a35648a610231731920, exclude, color 0x916323878a587a942693a7255734950a889175346520141041320, exclude, color 0x36a258941a27914627578383779240a86598a3649740115065210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4240 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4240] treecertify2320_4240 (by decide +kernel)

private def treecertify2320_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x97a3443884a0729617550698465712806a97862a753a62113903240, (packedPaletteRows 4 0x3d002c84122809108)) [(0x3186a2a57648904292605897443872409a86529786396a115705210, (packedPaletteRows 3 0x1e800f0807804)), (0x81924a75a87460926a80569847a363402a975294673973115305210, (packedPaletteRows 4 0x2d0046011a2095102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4256 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4256] treecertify2320_4256 (by decide +kernel)

private def treecertify2320_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x64294a03a607841a259057893796537a80468362514352151176290, (packedPaletteRows 6 0x27400940899804480aa2115102)) [(0x41a92735693586578a1057894648390a472682497a3a72115603210, (packedPaletteRows 4 0x3c024c8802420f108)), (0x81697582a93374745a10568934a3623a08973289654a92115076210, (packedPaletteRows 1 0xd104))] [exclude, exclude, exclude, color 0x34859765382a961a02a96891364530897792a6538a21142043510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4288 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4288] treecertify2320_4288 (by decide +kernel)

private def treecertify2320_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x31645435a307850482a690986a7a876709a352a1763922121781540, (packedPaletteRows 4 0x4d00248812420d204)) [(0x31449877623589348769a0a5964a366758a03261873922121051740, (packedPaletteRows 1 0xb840)), (0x31257946453456a087931032784a8678460359a8976962112082510, (packedPaletteRows 0 0x0))] [exclude, exclude, exclude, color 0x34260373a569169a858a26049861459a837758395802142142360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4354 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4354] treecertify2320_4354 (by decide +kernel)

private def treecertify2320_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x523a49316a2987436172405876386a24608938569244a7115085210, (packedPaletteRows 4 0x9c2054882a4215202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4356 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4356] treecertify2320_4356 (by decide +kernel)

private def treecertify2320_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x612033678a945076395a1a6829458a72936098a4327592114408310, (packedPaletteRows 3 0x3e2013080f280)) [(0x912053683a947056593817682a453a72986068a4739a82114402310, (packedPaletteRows 2 0x13080f210)), (0x403826a7a2917893a437559046853675809a9a73852652141102340, (packedPaletteRows 1 0x11a00))] [color 0x418aa482373798a973510495685730895a26792a6552114204310, exclude, exclude, color 0x9647a573861503279402859658a9067244328967a632141108350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4360 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4360] treecertify2320_4360 (by decide +kernel)

private def treecertify2320_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x315479a62a55806739802694aa487a60495887154a3942121801520, (packedPaletteRows 4 0x3d001e200f0807804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4384 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4384] treecertify2320_4384 (by decide +kernel)

private def treecertify2320_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa184942357820452639057694698246093789a16283877151301250, (packedPaletteRows 4 0xad001e202b0089202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4416 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4416]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4416] treecertify2320_4416 (by decide +kernel)

private def treecertify2320_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa17328a583292a404975a0596837493924068763974648151071250, (packedPaletteRows 2 0x171015804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4610 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4610] treecertify2320_4610 (by decide +kernel)

private def treecertify2320_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x81a2386a7236432046a75059673975340a28291a854755181041260 (packedPaletteRows 1 0xd840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4612 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4612] treecertify2320_4612 (by decide +kernel)

private def treecertify2320_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x718a5a3392423047962755864678423698a7a482693860151901250 (packedPaletteRows 2 0x130083402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4624 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4624] treecertify2320_4624 (by decide +kernel)

private def treecertify2320_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x245636797a2031942a5509864675a490856778546a3891183307210 (packedPaletteRows 3 0x16100b0089408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4640 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4640] treecertify2320_4640 (by decide +kernel)

private def treecertify2320_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x762a8576a493252184950986337a13829067a936784980114437250 (packedPaletteRows 2 0x13080d408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4736 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4736] treecertify2320_4736 (by decide +kernel)

private def treecertify2320_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x617832a53794a08a759509683397438a92679216734a40151681250 (packedPaletteRows 2 0xb100d840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4864 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 4864]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 4864] treecertify2320_4864 (by decide +kernel)

private def treecertify2320_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x58a3745871292630196240586734786a37048996384362115095210 (packedPaletteRows 1 0x13840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5122 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5122] treecertify2320_5122 (by decide +kernel)

private def treecertify2320_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x542795312a8a926331a8906578443a84205968975438a7116047210 (packedPaletteRows 1 0xb840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5124 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5124] treecertify2320_5124 (by decide +kernel)

private def treecertify2320_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x47a57a41362284306192a057863882360a7952367943a9115095210 (packedPaletteRows 2 0x131009804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5128 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5128] treecertify2320_5128 (by decide +kernel)

private def treecertify2320_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x654a7961287392842194a865384a94a52067a723964580113307210 (packedPaletteRows 1 0x7840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5136 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5136] treecertify2320_5136 (by decide +kernel)

private def treecertify2320_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9663438129454093a750856747a6a74052398592763352118708210 (packedPaletteRows 1 0x15804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5152 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5152] treecertify2320_5152 (by decide +kernel)

private def treecertify2320_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x56128792a93760325a8086794753493a0265917265363a181051280 (packedPaletteRows 1 0x9804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5184 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5184] treecertify2320_5184 (by decide +kernel)

private def treecertify2320_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x98a736423857244265705896374a64a2908729576a4561115089210 (packedPaletteRows 1 0x13a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5248 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5248] treecertify2320_5248 (by decide +kernel)

private def treecertify2320_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa45241823430762173a05978493837902a868765423766115805210 (packedPaletteRows 1 0xba00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5376 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 5376] treecertify2320_5376 (by decide +kernel)

private def treecertify2320_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x23a45430567865797a564419803389780a966928a47971212012a50 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6148 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 6148]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 6148] treecertify2320_6148 (by decide +kernel)

private def treecertify2320_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x932665705638398154734987a5a8a4789061721a465471242012630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6208 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 6208] treecertify2320_6208 (by decide +kernel)

private def treecertify2320_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x13360286795430a7594754a8289a64897a305a14376472121051320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6272 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 6272] treecertify2320_6272 (by decide +kernel)

private def treecertify2320_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1396554873520aa748345a0768a4064378927913648672161021350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6656 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 6656] treecertify2320_6656 (by decide +kernel)

private def treecertify2320_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4576a63980683285317a764599a4243789a03495a78571215204310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_7168 : Classical.choose (branch_form_goal 1 3 [140, 584, 2320, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 584, 2320, 7168] treecertify2320_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 1 4 [140, 584, 2320]) := by
  apply from_cover_form_goal 1 3 [140, 584, 2320] [2688, 3076, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4416, 4610, 4612, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6656, 7168] [44, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 584, 2320] [2688, 3076, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4416, 4610, 4612, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 2688])).mp certify2320_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 3076])).mp certify2320_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 3200])).mp certify2320_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4114])).mp certify2320_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4116])).mp certify2320_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4132])).mp certify2320_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4144])).mp certify2320_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4162])).mp certify2320_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4164])).mp certify2320_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4176])).mp certify2320_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4226])).mp certify2320_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4240])).mp certify2320_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4256])).mp certify2320_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4288])).mp certify2320_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4354])).mp certify2320_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4356])).mp certify2320_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4360])).mp certify2320_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4384])).mp certify2320_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4416])).mp certify2320_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4610])).mp certify2320_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4612])).mp certify2320_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4624])).mp certify2320_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4640])).mp certify2320_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4736])).mp certify2320_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 4864])).mp certify2320_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5122])).mp certify2320_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5124])).mp certify2320_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5128])).mp certify2320_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5136])).mp certify2320_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5152])).mp certify2320_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5184])).mp certify2320_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5248])).mp certify2320_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 5376])).mp certify2320_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 6148])).mp certify2320_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 6208])).mp certify2320_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 6272])).mp certify2320_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 6656])).mp certify2320_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 584, 2320, 7168])).mp certify2320_7168 ht

private def tree2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 43,
    reject 43,
    reject 43,
    branch [
    color 0x5347683a380425647672a0989a2074836a59a8676412151051320,
    color 0x38473266508957a6842817399a4649a711679a45a701215502680,
    color 0xa95038943a804a6367231a9835a46875028496157911262052430,
    reject 43,
    reject 43,
    color 0x42696a857a935a1413054289798649587587364a8701213302610,
    reject 43,
    color 0x70437783426a8214216095a365859186074a64789812513305720,
    color 0x7152488456a493569a6832a3735679084684a5919602121031520,
    color 0x6742370947686a380a9512968a45018768a364575a12523103420,
    color 0x389246659a68376415a87973615a783205927a8347021a9051260,
    color 0x3745a785492968a324a56807527063a8751836a96711264901320,
    color 0x37638aa5873463851427609a9456a8475294a7685701212042310,
    color 0x32684786470a5142043a9517a95740a867635a285711253063210,
    color 0x34a393765985678259873a8a524857091179a5246701246041230,
    color 0x365393758904950428a716a7886570a3929478354711262062310,
    color 0x451967638a89342348a95797885a3716072513963701242052140,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    color 0x51893a67095327097a482672646a70985a4936516423141051320,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    reject 43,
    color 0x3a94567101958a64a978237544581a92084762a52701236654130,
    color 0x67399a05417519468420a563a87065a792a164974613232502130,
    color 0x360497748a02a1647a269886945187690a9485135612323013420,
    reject 43],
    shareMany (0x207a386a2781643793144a0257654a935670a83468a461521105320, (packedPaletteRows 5 0x118409c024c81262093044)) [(0x209a3268a7817937431978964025649350768a3685a461521105320, (packedPaletteRows 3 0x16202a440d0a0)), (0x203a376798814637861282745095a99a50873663a49461521105320, (packedPaletteRows 4 0x9c0254a02a4413204))] [color 0x3a9504726a961705738a30842948a408657742588521131294630, exclude, exclude, color 0x20795248694163879a654782758859a6740a79564631321105320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x682973549703596a465891a40733a85640871786a45472121021690, (packedPaletteRows 5 0x11c0059404c882a240f108)) [(0x472a243895530866a754a16327986a6547931896745970121301420, (packedPaletteRows 6 0x17080f408a94054808a2407082)), (0x7928a46489035874a635814506957653a0971659a47362121021a80, (packedPaletteRows 4 0x9e004d02224415140))] [color 0x746989281530766732992743585362a6581543763510124804190, exclude, color 0x518a469a363078978479265a75a728396836574196201214018a0, color 0x728943278357846934a72965a18a6308739561486901124051320, color 0x321437486560828495359761329a7768491739486810215507420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x972858043563597947a4813a905a6474a0861a73842362121021790, (packedPaletteRows 5 0xd14058842c409a180d042)) [(0x8415067a3437890a756962a35486944587602768951a51212012730, (packedPaletteRows 5 0x118803c204e04128053210)), (0x7419083895297503a268260a439a544087655a46781651312214730, (packedPaletteRows 2 0x264045042))] [exclude, color 0x68259a49378956643a316729a4675803417325487402121081560, color 0x586042238635897a569a453708719904671a37423712125901680, exclude, exclude, exclude, exclude, color 0x389735a60a875159a81269434a6408765245179a9501232142730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32178a9a85a86079a349587046450536497a4739652541212012380, (packedPaletteRows 6 0xf1007840994024809a2115042)) [(0x238604a458957a0a359a652785968914367072a8634461712012350, (packedPaletteRows 4 0x3e001d20262813042)), (0x32a8974589a93075346465a08546081634977948362671212012350, (packedPaletteRows 5 0xf202588454302a0895042))] [exclude, exclude, color 0x6a59522847308947659104a6379479a0583653470412126371520, exclude, color 0x309877829651438a34a4095846854a7609234a969621121507380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3678a30519456828754562347094a9924607189486a781123023150, (packedPaletteRows 6 0x27008d4206a042c842a2415104)) [(0x29685338175476a2689730942a54a60784a91673948641125503120, (packedPaletteRows 5 0x13c009a0454880240950a0)), (0xa7259403688569693a5271634084a735870a293457a891121027560, (packedPaletteRows 2 0x2b1013108))] [exclude, exclude, exclude, exclude, color 0x734a925163087683798273655a382796510645899641124504130, exclude, exclude, exclude, exclude, color 0x58732a194a74395608a69357764920a7814976426421135502130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1758325873a467936449260a783676485a3954a381640121091570, (packedPaletteRows 6 0xb100b220990144420a1405082)) [(0x438952254836877a4966793a05215491678487a6941a6012a031820, (packedPaletteRows 7 0x16200e84074083a013c8816240b102)), (0xa97575248731a91634548260a793486a89238342651620121038570, (packedPaletteRows 5 0x13c009a044d009e240f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27845693678a27341409a2583a851869363a91478750127401620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4795a40a263685283792a7081836375890a661457a3169121034520, (packedPaletteRows 6 0x1310098047a042c880a2415108)) [(0x8255480738a4096a4322769457963467a8909137658a91121057320, (packedPaletteRows 6 0xf008550059024c80922109102)), (0xa2959a325753046134837680284707683954784596a481121067520, (packedPaletteRows 6 0x2b10158042a804c48262107082))] [exclude, color 0x6a3798548710374382650939a0465798385347611924121065720, exclude, color 0x4127a296563708435aa96842a8457846335467816805121031720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4280a430635897946225879603517360947517534a981128651420, (packedPaletteRows 5 0x15840ac0244880e4085110)) [(0x893624a7509156a673837a08425756450a781684a79561132204130, (packedPaletteRows 6 0x1300935009a104d02268085120)), (0xa984032a75368972a54264875036193509476176a49871128561a20, (packedPaletteRows 6 0x278015840ac024d080e4085110))] [color 0x792a66346309858347281730593479a672479a468401125521a30, color 0x82349a6976a4894387078a63515541870a976a926131212052430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa17532680035898645350a67974a94a306786379541482121971320, (packedPaletteRows 5 0x158409c02448816408d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x964a218a642073978018937a2356763048a5874a956531512206410, (packedPaletteRows 4 0x9c203e01224045102)) [(0x269343470035984921a240967a87960587a37165348875121a61520, (packedPaletteRows 4 0x6a043c80922109104)), (0x619a4275353098a43027584699673840675a839a641742121801320, (packedPaletteRows 3 0x2e10162809108))] [exclude, exclude, exclude, color 0xa1642536630984a82a89759873890657485937415902121741620, exclude, exclude, color 0x7a461368462578648103a59739757389453794a22901212503610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71a5a36284769542323468a978974567938068359a1390121041520, (packedPaletteRows 5 0x5810991054482a2115104)) [(0x21a58395857692473348627a179a48679350a435619630121048520, (packedPaletteRows 4 0x99105480a22111102)), (0xa235862a841a7934547862931657364759801749685950121036a20, (packedPaletteRows 3 0x56010a8411108))] [exclude, exclude, exclude, color 0x9a2635784698547a84735159837856a9041356891a20121043620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32446967a67093857a4a180754679805a64832382a9581251102370, (packedPaletteRows 4 0x9c4056040a8113280)) [(0x35798894764a952645a0a9841274377815a0362a673a11212038590, (packedPaletteRows 3 0x2f000f0813220)), (0x347096587710538a5692a683197a57593a4810294a5961262102470, (packedPaletteRows 3 0x2700128809420))] [exclude, color 0x82437398310569a5822574a14766584a739635985601921104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x892a66a5453097276a8471830691489a5842387514a740123321560, (packedPaletteRows 5 0xd8805c204d20268113402)) [(0x2a9584509635978246a1647580397443a8723187649780121621a50, (packedPaletteRows 5 0x15c00aa205500964407202)), (0x2483564a55369792683193a6807873597842a1879457a0121021460, (packedPaletteRows 3 0x3620264407202))] [exclude, exclude, exclude, color 0x5a278663097286a596174053756745892138594a3440121921860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a647925a5180192749367082a5067a94354896a71572131036420, (packedPaletteRows 4 0x8c021d009a5009202)) [(0x7165408269480a4a987897a65235a537962039274516a2131031480, (packedPaletteRows 3 0x3e10124411210)), (0x86a4457260219818974763a8952594785a303976a41a92131036420, (packedPaletteRows 3 0x2e201a808b280))] [exclude, color 0x31574723983a07924806a789256a807348493a516452141051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1237147806a739a5386498a51546360948728a49316980521624350, (packedPaletteRows 5 0x5c002a101500aa440f202)) [(0x7a1960324263484589758690289a384a056757186a4641271051320, (packedPaletteRows 5 0x15c00aa4055080e408b202)), (0x71297a863035973964260a4856854530a6795a769418a2121401720, (packedPaletteRows 2 0x13008b202))] [exclude, exclude, exclude, color 0x5a3229276489573661840284a0876934518467596437191051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x321857536a6042a58047a81936979760a8254873a56581214407210, (packedPaletteRows 4 0x3c201e010a8053204)) [(0x30896741a8a4735685120396a4a9693850472938654a61212702810, (packedPaletteRows 3 0x3e2017020b210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x287aa643859a72539086452714569307468a3467589561921104320, (packedPaletteRows 4 0x8a045488024207202)) [(0x2465338274968a47975168032a856a589734973651a130121045920, (packedPaletteRows 4 0x7c082502128053202)), (0x354667a289a52347997152068a794697835a1835674850121041320, (packedPaletteRows 4 0x3c402d021a4413210))] [exclude, exclude, exclude, exclude, color 0x7943973682a5744a162053584a257846912496788630121051730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x37842064757a09a64821935684765a8a9672301958a952131031240 (packedPaletteRows 1 0xf408),
    share 0x73a27a94303697896a2941a68536836248701578642425121051790 (packedPaletteRows 1 0x7402),
    share 0x924133a8575096873292a471645a639478a5a695438560821104320 (packedPaletteRows 2 0x1f0805480),
    share 0x716973a27024595a689a524634965836479068435a1a52131081720 (packedPaletteRows 1 0x7880),
    share 0x72947240358958a931504a7623a5a86537498176543966121301820 (packedPaletteRows 2 0x2b0085500),
    share 0x7a495862a64931365292879a504584094678a176453a51123307620 (packedPaletteRows 2 0x1f1005810),
    share 0x7a432984053697658731289650489563482aa1586472401217a1390 (packedPaletteRows 2 0x27100b840),
    share 0x96472a49703798683452a19835733845a6201385246855121061490 (packedPaletteRows 1 0x5810),
    share 0x426248973036953a584805276a8357046893958764a751121901420 (packedPaletteRows 0 0x0),
    share 0x3507a246aa60387455926871368942985760872694a9a1153302410 (packedPaletteRows 0 0x0),
    share 0xa55920948405263474386729a73a36978a508745631671121038520 (packedPaletteRows 1 0x15880),
    share 0x6547443037988652912a80657a98578936a431a6749982121051320 (packedPaletteRows 0 0x0),
    share 0x627a84397310581a98194765245624793860318976a190521624350 (packedPaletteRows 1 0x15880),
    share 0x536879548a614049a5704236a81763a70369281a657371292012540 (packedPaletteRows 0 0x0),
    share 0x23475a543046a837a969687549848619375a5a76932671212012340 (packedPaletteRows 0 0x0),
    share 0x870533a4108649718291a475675a98a567306287543a51232602810 (packedPaletteRows 0 0x0),
    share 0x8474126265306a39703796485968a5980721531789a371243051240 (packedPaletteRows 0 0x0),
    share 0xa54259604a639278a835014964877609384a3619827671251301250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 1 4 [140, 584, 2816]) :=
  from_hybrid_multiple_tree 1 4 [140, 584, 2816] tree2816 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 584] [2320, 2816])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 2320])).mp certify2320 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584, 2816])).mp certify2816 ht
