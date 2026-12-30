import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [2320, 4640, 5128, 5248, 6208, 7168])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [2068, 4356])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [2564, 4226])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [3328, 4162, 4360])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2068, 2320, 2564, 3328, 4162, 4226, 4356, 4360, 4640, 5128, 5248, 6208, 7168])).mpr
  intro m hm ht
  have hparts : ([2068, 2320, 2564, 3328, 4162, 4226, 4356, 4360, 4640, 5128, 5248, 6208, 7168] : List Nat).all (fun m => ([2320, 4640, 5128, 5248, 6208, 7168] ++ [2068, 4356] ++ [2564, 4226] ++ [3328, 4162, 4360]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2320, 4640, 5128, 5248, 6208, 7168])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2068, 4356])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2564, 4226])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [3328, 4162, 4360])).mp h4 m h4m ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2320_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x16a8775932892b160574984a89638b056b496a715634251104320, (packedPaletteRows 15 0x3e20028217402a9100484122107104888114301e141708228245c108e0497012)) [(0x534746a7b299a762b098a182a3b058746a9813651913201653720, (packedPaletteRows 14 0x1b10074108a0424a012420920849014c481e2051048b8184c092e0297012))] [exclude, exclude, exclude, exclude, exclude, color 0xa73682b35996218107453496375276849561b560249b1104230, exclude, color 0xa1b892649563a5b84024a8260568475b148a698323101631520, exclude, color 0x4568b527a4975188136362a8705649239467a16013201432780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41b6a850537567b32b604a7943a950647a7156b33623121041520, (packedPaletteRows 13 0x11280b90454809a2113104886044282212110829822140c260493014)) [(0x4368674159ab472620ab7595278579486a8543690623101153420, (packedPaletteRows 13 0x7500ba101d040e8115402b91034822e241510278411414060857024)), (0x4586a37157ab92862390b79b62870b4a6a6b38950623101153420, (packedPaletteRows 11 0x2d0816810b40489085480a6210f104b8501414060855012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x69547127358429372a8086545a967048657875a3a913201641320,
    color 0x81a92342863790753692a7685679878a4a4173596405141051320,
    color 0xa7183806344768a69525a917647590756925a7385813402912340,
    color 0x57429a37816a1934850765498170564788257a34a813202642310,
    color 0x34790a261aa90a87498547637329552671a657896418234052130,
    color 0x47356a9524651a4978807a432964a891616a53923702137102540,
    color 0x42337665086935a987a479235a398a76017694a80782101124630,
    color 0x135624489a6859a3562471a697350874671562488902311702530,
    color 0x9768417343a2565279043a98a8637508647975462411202a61530,
    color 0x79a6a458754391235608294697805864727594168932101127530,
    color 0x7864a247509389742a90753467595068451296436513812032170,
    color 0x4231306855694863654987a76427a945081354925702171921360,
    color 0x3044885a926919165756847aa57937345807568967112a22041a0,
    color 0x519a248732349835a23890677549aa5949614a856402171051230,
    color 0x5167a07328294a54394286078a7974a65341785a6423161051320,
    color 0x39478653a26187845067a3865490a5468a5961744711232205130,
    color 0x413a7659826535269a90548786a577a3986867420732101421350,
    color 0x42335560915a397368847a956827896a0698a47207a2101124350,
    color 0xa816928363947178a52a069a37505864756a29817642311042830,
    color 0x38452a6790531a7879854321a98968750657429a4712164032610,
    color 0x493a26535816734a246809568941069837a982658702177132a40,
    color 0x83a386903269a47562528719952a77695a0675430511404413620,
    color 0x9617858a9329087392058674635a80a69a1247534a27161031280,
    color 0x985a7874975a32349565702865440867936a21840413102261350,
    color 0x367539704297862a833a59a4593057648891a5424512401821730,
    color 0x9a25368938367674407a1334185076a5972a4598a714202512630,
    color 0x35726643067a49514259a819a789781608a6925757021451a2640,
    color 0x3567a67143596548493287a4927589a30278596a8702101132540,
    color 0x6594a0337865387924759a79a5207854682597a1a912301621830,
    color 0x259468a37026728909a481a4675785a363a816975614231104320,
    color 0x04473a825899765461a7083596a8647a9a9786435613212203410,
    color 0x573049625479548a3075868a19668a1794786391a613202213450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_2564 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 2564]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 2564] treecertify2320_2564 (by decide +kernel)

private def treecertify2320_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x76248149a385a137304978a76940876458275a16b413202562130, (packedPaletteRows 9 0x138409a2035082a411510848812c28260893042)) [(0x218790256373456948960296748b40987a7138456453121051320, (packedPaletteRows 14 0x2a8057204a9013c482e209510248485420960917044a8211c092e0295012)), (0x5138ab37640ab762056a9447513940a5826a47516421326051230, (packedPaletteRows 14 0x1f081150039104c8122241110898824440ae1817090b8413c141e0893024))] [exclude, exclude, exclude, color 0x8249351768442a657806987a0543863a96724ab173212609310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5276b98602a72531a5b9ba8719ba673a617b964031235501320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24078b2176b35aa68402879453406987595438675635121104320, (packedPaletteRows 12 0xaa084d00aa420d120b86034282e1213082a8280c10aa0293012)) [(0x31a2a084b8469a5b496292b6876954038b31849a6452131051320, (packedPaletteRows 14 0x1f008f40489104c821e408f104b881042412090f04458183c091e028b012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48b75208a365b345167ba528a9b7407528a499a117233042810, exclude, color 0x348a630a176b27b083aa6b58950a26848471656224171104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x9762644a3a988167508754587940429573634a26a713211502380,
    color 0x32496a501576a6593387944873a69a54875429868702101142530,
    color 0x5863496aa234592307591874869407856216a8749811302256a30,
    color 0x9864a13408517a9607865a94774908a3523657946715232204310,
    color 0x23640782759586147a9602a9846951a6874438756411323053120,
    color 0x453628a96251a54670a3429136a56137937951868702174409520,
    color 0x657946733a889a36a81065465390875142138a970514202214360,
    color 0x3154740a698925a38a748692757369a80a7184596422131051320,
    color 0x76a0475a80628534534791398548419a560476289113212207630,
    color 0x463725aa59387639248a985723608475914398670752101164320,
    color 0x4079a955a476577386046873981a0563921684353513212208170,
    color 0x354172a689763443a795a976385639720219a3566702141051240,
    color 0x5843a49261a9218673980aa7423036a4875587941762171034620,
    color 0x108a46595378731439081a7643a3a5094527a3464a22781102580,
    color 0x45394a785a279635614938876260859a7365987a0711204264510,
    color 0x32499460578357517a98a8461865374907a6893467112a2052310,
    color 0x4239650158337859a576948a574769432a0428730762101146250,
    color 0x4632a8715095947a945086758966847323268547a702131162390,
    color 0x32498a91567457285a80297388609741373451a60762105163420,
    color 0x912073a4a5878542609a89a625349a068a3184656426131051320,
    color 0x3168a432a59768728a0994a26059638a4a8196356452141051320,
    color 0x56347899a8723185625019a582471069548756340812303416720,
    color 0x347a945958a1694383a6056a82765748227458195702131102430,
    color 0xa378748986324a3765802956437019584593217a0416102251360,
    color 0x391879305a7453289087587a27a480395a1534966422141051320,
    color 0x9642aa465935678025147391404869a37328567a5a11302782610,
    color 0x357879468a8963268a35693a714a6297042a57195702145102430,
    color 0x597453a252498a0689736a478a406397517523649782101361280,
    color 0x5719838a0853a4049a7279a824a370598a1873956422141051320,
    color 0x6928a473548a56310349787854108764552796a19813202152630,
    color 0x289496705837520a6871a627837508a6474813655614231104320,
    color 0x95760254876a813967148a419a4879650438657a0613202243510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_2688 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 2688]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 2688] treecertify2320_2688 (by decide +kernel)

private def treecertify2320_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa68970374224809138a5067452a4904657896a834813211796320,
    color 0x34a6781408957689465519375371894a326397480761202231450,
    color 0x39758a64595648824743602aa6471857927a31980712103123540,
    color 0x82a1413a840642a285076557698705948958a7146413231907320,
    color 0x39580a273167946a188460a375984a74859826456411236052130,
    color 0x309479458267364a218360975a834549a26789a4a712107168230,
    color 0x357597649368586a474360a1496a489572a158790711202213560,
    color 0x9873a9643865a2a639410517a8905684756941284a31202251630,
    color 0xa582246733905637584209a178964058746947689811312602530,
    color 0x93234aa751469859630437a913706754852794a17661202812530,
    color 0x57670330994a853884073a364754560792984675a911212256130,
    color 0x3a24745866365a949651a85936849853012859438701212032460,
    color 0x3476a05842451a618763897489546537890793a59711202263140,
    color 0x816394a37358026a595a0893a7834574695182647902121461230,
    color 0x37956840626456549a19a7383175748304a3719507a1202231460,
    color 0x96865347948a53a8194027a45130786455814a767a21302261830,
    share 0x62898a2b439677923880b921b1a2849a1b5476530517403314720 (packedPaletteRows 6 0x2b10078405a802d2016840b408),
    color 0x3168a645a95734675258370aa9574689473849622702121401650,
    color 0x37698649585472547a4038a1a4957a289a3852170711203213540,
    color 0x5184969757a349a253402685a29076548a84726524321016a1730,
    color 0x826a39504734856369571446a79035678372865a5711202812340,
    color 0x375686914032a398437a8596835567940a4952768702121146230,
    color 0x8594aa6722469357280483a668475768045a64879a12131051230,
    color 0x34907a862865458761248093a4765804793627a57412133052610,
    color 0x71a693609238aa6235385993857058647516a7928542101721630,
    color 0x396a92541048aa698540634a38158094a76548396712126035210,
    color 0x5238aa487731593637a0984382506784574569a29a62101152630,
    color 0x374876a1543635a42569a8a98275349709a237844702101152360,
    color 0x457387a8a34a1895142906253790685479a426757562311902830,
    color 0x4843a285a37167537039486824a0578465768412a792101162530,
    color 0x50479699507a1568683a47347a8865a902a835694613212203510,
    color 0x897a50634576a75424a918462a875861051862970612303312540]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3076 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 3076]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 3076] treecertify2320_3076 (by decide +kernel)

private def treecertify2320_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x40a5863892279731557684524a967493580865a47913201146320,
    color 0x361483750994475a34a678a57686835a12a678315701202216340,
    color 0xa8025246716a374894830a3a48140578621a65477815132902530,
    color 0x3625974738a587290a2685967084659377a416855612431104320,
    color 0x298a6745839329a70642a875698a9403567a78695613121104320,
    color 0x391476453a15128685706a6489a6894322763894a702157024350,
    color 0x10374878296672158a0419647a4563087948a3755623251104320,
    color 0x18256437682729a554914a69594705a36a9314875603271104320,
    color 0x472a037a435a48599570a36834959168074257468516212062130,
    color 0x907438a4915873a6608542576685a40975986374a623121104320,
    color 0x956440578096a828704934576819057367192385a812312365140,
    color 0x19a4375896279304678145267870346a5768149a5623251104320,
    color 0x2351a7693088476291407a47683a78204952a4686415391051230,
    color 0x8a16323473075a684659a358397974628912a6576402181051230,
    color 0x368aa07345978632912805456465308a71978536a822411064320,
    color 0x407a668549723a2809a6a4892357680948a943155613751104320,
    color 0xa022a67937a9871216940337a488940726a298175643861104230,
    color 0x728469a870617a533a9478a4385957820895a2165663121104230,
    color 0x3a6560415466842979280338a9543087a258a7368712172035410,
    color 0x92a78324986658270a79a67920576493819368a55643151104320,
    color 0x927850578634767694a3a8469340a97585923a814a11202312560,
    color 0x802a2977815836290a6768a723567809494365a85643151104320,
    color 0x3855804a3a7749a825490646a79967203587365a6712161021340,
    color 0x2893495a218a65277204914975243758668413755603861104320,
    color 0x3467a8465136724994a073394059736a223967a5a752101125640,
    color 0x47a289832168965a4572a68456549703a3a594865602131104320,
    color 0x12897694a077188602a9a8926430689a77a463815632431104320,
    color 0x3a47668816592a235948947a515968740583946a4702103153620,
    color 0x12597240aa63987a05616985284063579379a6145643271104320,
    color 0x92a31460163765a8839a525a398568740a8729410812402451630,
    color 0x62a9a49a0498350376423546783760519715239a5812512076140,
    color 0x0968a427363915a8091225a86497830a6194a6855632451104320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 3136] treecertify2320_3136 (by decide +kernel)

private def treecertify2320_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x876a0140398695362658042984554023a8729874a713271451360,
    color 0xa525196a3947861a984567436758a941572854a99401202782160,
    color 0xa478519163846a378390a43a4794068752759a160715202265130,
    color 0x50276141a4956a4776808a4717940a63532956749613232502310,
    color 0x348709925a07541353987aa85792671a8902a8746411234052130,
    color 0x3814466969a95a745a308673895547832a7538492702121051460,
    color 0x3545a38764578a499683a2a976473895019654870722101163420,
    color 0x342a8956487a5874a789675a31704396572953a19501212302480,
    color 0x750627735968156446950aa42576108a492849a79412313302150,
    color 0x519374a273845296749a8a52436970a85a8134566402161051320,
    color 0x5209687786546a492605874199108543a35a2418a413732102360,
    color 0x38542496765783403729a6239059873167369a859712104164820,
    color 0x657a9850743a81393184974367528794a506478a94125210a6230,
    color 0x327566354899387a1a9706a569369a753872a4654701212052810,
    color 0x37a63574598241a9609a1885784639a759a874230711202263410,
    color 0x432689485764371978067a86303657a94629a543a751212032510,
    color 0x574823a6859a8217498026235979a036157476350711304654120,
    color 0x3267a84540663849147095a695759837697265834701212532810,
    color 0xa63395928374a876704a69465975a1438875a3910511202241360,
    color 0x7238957450617853683a6a9473a8579649326487a801212402510,
    color 0xa08433783655762a60945928a698a21377136a489712504412350,
    color 0x3168545789637420879aa894364970a837319a655702121431620,
    color 0x364867905945417a43508998a472657038a896a7a712121056240,
    color 0x3842443a57896a37692038739a667894a1869a475702101162430,
    color 0x3652887a491972a6563028a781608974a7395a640742105145920,
    color 0x60845563947a84639802235a87a038694861945a9512321a01620,
    color 0x375468a0681359a9475864179247983a0958a4735712125034210,
    color 0x354768367a9786289a3415a386578a91093645174702124105620,
    color 0x51a743690962a80492a54869289a50436a1349586423181051320,
    color 0x73568a19456417950469a226851947065539a7818612323043720,
    color 0x2843a97625731a405879a92657546938a65974a10613201154320,
    color 0x18906352a9a52458a206459687a630984a4138696423141051320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3200 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 3200] treecertify2320_3200 (by decide +kernel)

private def treecertify2320_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x65824833a9743a8769a108574a7591094315862a569951202142370, (packedPaletteRows 7 0x36801b080b420789044420e1409048)) [(0x7a92141348a6532827a9056745497a06743958538749a1201651320, (packedPaletteRows 6 0xf1015404891014820e140d048)), (0x897240635105347a5379056846a7594936801729386761212842350, (packedPaletteRows 5 0x13500a91054482a1415024))] [exclude, color 0xa650389364273a715680658428476829537a84955441211702360, exclude, exclude, color 0x34991a1463536287a057847526407843956a64878621201751320, color 0x5417879623a237259a48509739a487a2486642a56401361051230, exclude, exclude, exclude, exclude, exclude, color 0x41378768329475932087549a45609432786614386852101291350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4114 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4114] treecertify2320_4114 (by decide +kernel)

private def treecertify2320_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x612972538725a807a48998a26846a746a793a319567450131061320, (packedPaletteRows 6 0x274007880990414480a210b048)) [(0x612933a248a587075683675a28457679843aa315748450121061320, (packedPaletteRows 5 0x13a0099404c88264113202)), (0x2189363896545705987356784347897245367a19263a60121041280, (packedPaletteRows 3 0x26101a2109042))] [exclude, exclude, exclude, color 0x312849359a468079a56874543899675327a16253a860121071240, color 0xa12745630a7367539567848a37964295a98125633520101941270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4116 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4116] treecertify2320_4116 (by decide +kernel)

private def treecertify2320_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x359a77a48792163834a6340899183440685784596a1061202217530, (packedPaletteRows 10 0x178015a005a802d202a421520878843c40a60905042)) [(0x2a136520734458a987586291a74963405867651a874981302712530, (packedPaletteRows 4 0xae00550202120d082)), (0xa59683a95642173354a74308981a6440785648957a1071202216530, (packedPaletteRows 5 0xda0069011c42261805042))] [exclude, exclude, color 0x91624a95a43729793856744a87323704878142638306151061250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x345798a18674a573608954761a392a3072965713a401125369280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4132 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4132] treecertify2320_4132 (by decide +kernel)

private def treecertify2320_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x52108683692a3643647058747952745390869a73584871211405320, (packedPaletteRows 8 0xac2034421e208d102a86054122a0893042)) [(0x4098734257a91382983a560764a2a38095646531478561261104320, (packedPaletteRows 9 0x11a00ac0214a022410f10898604c122a0893042)), (0x408933629a4612395a856708729aa7304869748569a561271104320, (packedPaletteRows 5 0x15804a90244420e204d048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x40576828348127923570697a84693467085619a45631251104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4144 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4144] treecertify2320_4144 (by decide +kernel)

private def treecertify2320_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2049a6243688593925787652a7a546a9348760879a4561131104320, (packedPaletteRows 5 0x588099084c821e2115104)) [(0x41a3957a296520284970578939356487420a5661254687181041290, (packedPaletteRows 5 0x7a0039401c812a1415090)), (0x92706394a833567a4625087936475a823a401669854a41129108270, (packedPaletteRows 4 0x8c022c841e2407108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4162 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4162] treecertify2320_4162 (by decide +kernel)

private def treecertify2320_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9821a74a5794035a298057683394a63608796183274482151301250, (packedPaletteRows 6 0x22810d20278843440aa1215082)) [(0x9266a7342834098795a057684548977a042919467a3a33121106280, (packedPaletteRows 3 0x1500964111120)), (0x316a4895a32584925780567947485a7094686a12973482101761250, (packedPaletteRows 5 0x7a00a9105484222041090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4164 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4164] treecertify2320_4164 (by decide +kernel)

private def treecertify2320_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2a31882364948a7624550679393a0574329891a5834476171501260, (packedPaletteRows 8 0xae0016202a8415410aa020481222413102)) [(0x73659946a93375187a2058793a46280a3456a267814458121106290, (packedPaletteRows 5 0x58043a010484164053120)), (0x3672498024aa5371859506893a94a92538478976524451106376210, (packedPaletteRows 3 0x37000a4415104))] [color 0x89604342a851325a6450698381a43259017395646a17126709280, color 0x937a2526933a11698257841672804397684597237a04105845210, color 0x84263367154a39185079843a40a549276a72549376211088a5210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4168] treecertify2320_4168 (by decide +kernel)

private def treecertify2320_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x24a8467385a706a32972096795a2036749589861457561531104320, (packedPaletteRows 7 0x162012811122089044c809a2107082)) [(0x138657a294872a972866a51497688a094537a541368560231104320, (packedPaletteRows 4 0x3e00348126240f102)), (0x134687a2384295a62192a78457268a0967349754a16560931104320, (packedPaletteRows 4 0x3a0134a01e2411104))] [exclude, color 0x34215a6a707a49835684589462804935771a82938460121351260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4176 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4176] treecertify2320_4176 (by decide +kernel)

private def treecertify2320_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7984a3a24865132675a5069738714a0325941859684a61126309270, (packedPaletteRows 6 0x278009a009a042488024087108)) [(0x584263987493a04637a058369739a86917058425647a71212052130, (packedPaletteRows 2 0x22a009120)), (0x743240886989a567a53a56034398a75617409825647951212072130, (packedPaletteRows 3 0x25020e4107108))] [color 0x5134a66a7395082974605873793542468a971a649402121831250, exclude, exclude, exclude, exclude, color 0x1329794786a03853196517985a7074a5928a78595642321104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4226 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4226] treecertify2320_4226 (by decide +kernel)

private def treecertify2320_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x894455671a16342817657837a849a2798046623a8743a0125095210, (packedPaletteRows 5 0x13c009a104d009a404b102)) [(0x518962a7684a297349a758685a473947805aa917354640131051320, (packedPaletteRows 4 0x3c024c820a2405108)), (0x4137a806a3a89758962586437694296540376217453970121451280, (packedPaletteRows 3 0x16011e4407108))] [exclude, color 0x82741496a96825327856797196a3970683a587416410234051320, exclude, exclude, exclude, color 0x21a78097678344956858635893a56402762173549630121451280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4240 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4240] treecertify2320_4240 (by decide +kernel)

private def treecertify2320_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9a31887762462396205798464937748390a621468933a5151041250, (packedPaletteRows 6 0x2aa015440aa0855022a8051108)) [(0x6a14809756748a296962057345768973a054237589a521312043160, (packedPaletteRows 5 0x15c00aa042480a22085102)), (0x4612709574a3803848a5947346757853a6905298a73961212032140, (packedPaletteRows 5 0x158406a8035041a804b102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4256 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4256] treecertify2320_4256 (by decide +kernel)

private def treecertify2320_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x31449692766326a580579838a574a80347967218394975121801250, (packedPaletteRows 6 0x2b0089220090834422a208d102)) [(0x94a1772534366528a5069833789426804a97813a794a80151961250, (packedPaletteRows 5 0x9c002c0225081e2407108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4288 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4288] treecertify2320_4288 (by decide +kernel)

private def treecertify2320_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x517a924a372850863927829a49a587034879a691865643141051320, (packedPaletteRows 2 0xb080b804)) [(0x23178706a3458995a425614a7a49678725a06994768641321051230, (packedPaletteRows 3 0x1d100e8407408)), (0x519a777362362085364438a599a6370a458927819a6642141051230, (packedPaletteRows 2 0x2a4413208))] [color 0x5818747239230364280916757a984650874479586421361051230, exclude, color 0x3718a862925309423794764678a075394a88439a6451261051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4354 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4354] treecertify2320_4354 (by decide +kernel)

private def treecertify2320_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8426a979a89304189320576843648a630759a724513542151106280, (packedPaletteRows 3 0x3e200e410d202)) [(0x47216a0892935726a54507683a8374a352893192564856101431270, (packedPaletteRows 3 0x3f0027080f420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4356 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4356] treecertify2320_4356 (by decide +kernel)

private def treecertify2320_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x51296348a33a70857620627598a9734506a8a917684642141051320, (packedPaletteRows 5 0x13a007c024ca0224413204)) [(0x4028a9358218349735665497a46553a97680a6537927921011a2340, (packedPaletteRows 3 0x520224211202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4360 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4360] treecertify2320_4360 (by decide +kernel)

private def treecertify2320_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x516983897237a056a08a427425a67a930845a417359642141051320, (packedPaletteRows 3 0x1e1026410f204)) [(0x2097a647a618397958542a662547948375a0a485369563121104320, (packedPaletteRows 3 0x5101e420f202)), (0x2056a64798197329a8472a5785a694a38570a347586563121104320, (packedPaletteRows 3 0x5101a500d204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4384 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4384] treecertify2320_4384 (by decide +kernel)

private def treecertify2320_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2034694a2618a3a6789950872789a5894570367456a563121104320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4610 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4610] treecertify2320_4610 (by decide +kernel)

private def treecertify2320_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9158648432728a264a5509763a96746293783a126944a0151701250, (packedPaletteRows 2 0x27100f840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4612 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4612] treecertify2320_4612 (by decide +kernel)

private def treecertify2320_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x472838896403921536a509764a97253074989472513a76151108260 (packedPaletteRows 1 0xf420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4616 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4616] treecertify2320_4616 (by decide +kernel)

private def treecertify2320_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5168a29274079a3a698405778a624a3708568517349642131051320 (packedPaletteRows 1 0x13880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4624 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4624] treecertify2320_4624 (by decide +kernel)

private def treecertify2320_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa048736924378a91317980645a928360497a9a38714562261104320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4640 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4640] treecertify2320_4640 (by decide +kernel)

private def treecertify2320_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3165a7290a258579650986394a67293048a77a28394644131801250 (packedPaletteRows 1 0x3402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4736 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 4736] treecertify2320_4736 (by decide +kernel)

private def treecertify2320_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x988a6242972148754815690723a249047513a867354a71306356120 (packedPaletteRows 1 0x13804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5122 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5122] treecertify2320_5122 (by decide +kernel)

private def treecertify2320_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x691843527a7509985a30578643a498708369a197643832121601250 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5124 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5124] treecertify2320_5124 (by decide +kernel)

private def treecertify2320_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x576385790a2863a97259a58164653149a7804317692061402214350 (packedPaletteRows 1 0x5840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5128 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5128] treecertify2320_5128 (by decide +kernel)

private def treecertify2320_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x12259538a76a85a3916421889a6743768059768a495560731104320 (packedPaletteRows 1 0x9804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5136] treecertify2320_5136 (by decide +kernel)

private def treecertify2320_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4aa3635279895a574284016942870198243a3214869781506612350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5152 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5152] treecertify2320_5152 (by decide +kernel)

private def treecertify2320_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa9784a6324572798a94082685a290465983718379a5563161104320 (packedPaletteRows 2 0x1f4015804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5184 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5184] treecertify2320_5184 (by decide +kernel)

private def treecertify2320_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7938932a2648a25740569735a4694502a3981892754846101751260 (packedPaletteRows 2 0xf400f804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5248 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5248] treecertify2320_5248 (by decide +kernel)

private def treecertify2320_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5913874a32a0976a2052968468797639054aa159374642141051320 (packedPaletteRows 1 0x11880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5376 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 5376] treecertify2320_5376 (by decide +kernel)

private def treecertify2320_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2374a90583564736a844059a167941a638979527136871202162340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6148 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 6148]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 6148] treecertify2320_6148 (by decide +kernel)

private def treecertify2320_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5374360682494a6878734012914a9518072aa297586671253013540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6208 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 6208] treecertify2320_6208 (by decide +kernel)

private def treecertify2320_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9376848224675a816379054a2579650498714536918071203153620 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6272 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 6272] treecertify2320_6272 (by decide +kernel)

private def treecertify2320_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x633194078541a854275a861596a746a892702748a93071203263410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6656 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 6656] treecertify2320_6656 (by decide +kernel)

private def treecertify2320_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa557749123686578a3a80194361986049537943a576071202264510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_7168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2320, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2320, 7168] treecertify2320_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 1 4 [140, 832, 2320]) := by
  apply from_cover_form_goal 1 3 [140, 832, 2320] [2564, 2688, 3076, 3136, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 832, 2320] [2564, 2688, 3076, 3136, 3200, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 2564])).mp certify2320_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 2688])).mp certify2320_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 3076])).mp certify2320_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 3136])).mp certify2320_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 3200])).mp certify2320_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4114])).mp certify2320_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4116])).mp certify2320_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4132])).mp certify2320_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4144])).mp certify2320_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4162])).mp certify2320_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4164])).mp certify2320_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4168])).mp certify2320_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4176])).mp certify2320_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4226])).mp certify2320_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4240])).mp certify2320_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4256])).mp certify2320_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4288])).mp certify2320_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4354])).mp certify2320_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4356])).mp certify2320_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4360])).mp certify2320_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4384])).mp certify2320_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4610])).mp certify2320_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4612])).mp certify2320_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4616])).mp certify2320_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4624])).mp certify2320_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4640])).mp certify2320_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 4736])).mp certify2320_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5122])).mp certify2320_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5124])).mp certify2320_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5128])).mp certify2320_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5136])).mp certify2320_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5152])).mp certify2320_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5184])).mp certify2320_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5248])).mp certify2320_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 5376])).mp certify2320_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 6148])).mp certify2320_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 6208])).mp certify2320_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 6272])).mp certify2320_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 6656])).mp certify2320_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2320, 7168])).mp certify2320_7168 ht

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x72819823648a975780139456a6a753947a60286a917564321104230 (packedPaletteRows 1 0x15840),
    share 0x429a358a64158338961a395073784985276494a1728560261104230 (packedPaletteRows 1 0xf900),
    share 0x4272696805893a6a951a2746864593518470a785319051302412360 (packedPaletteRows 0 0x0),
    share 0x82319a674575389731a492846729347980a69843a17560261104320 (packedPaletteRows 1 0x15840),
    share 0xa284588439127a593576a0139a75094527681a69784566231104230 (packedPaletteRows 1 0x15804),
    share 0x1586734a83a66870a945371475a9928740a67461958562321104230 (packedPaletteRows 3 0xe102b0213804),
    share 0x897163a9725889515748206425a9046873a9943571a563261104320 (packedPaletteRows 1 0x15840),
    share 0x745a856794926317806314a8258a340867458a725194a1302215730 (packedPaletteRows 0 0x0),
    share 0x06487a58766523591492a07418377a80596339764a8921212308610 (packedPaletteRows 0 0x0),
    share 0x0a9379634a823578475193a76845952487604572896561261104230 (packedPaletteRows 0 0x0),
    share 0xa544629a0a8369869703421716a483097645347869a921212307810 (packedPaletteRows 0 0x0),
    share 0x63744a9832058979870531a7a938092587648547296561261104230 (packedPaletteRows 0 0x0),
    share 0x472a586965035970947812a48537867059433986a45971212308610 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [140, 832, 4640]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4640] tree4640 (by decide +kernel)

private def tree5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x502384a6979a857a951590628735647a9084618723a871213302150 (packedPaletteRows 0 0x0),
    share 0x658748954309373195857906246583960274472368a671211024350 (packedPaletteRows 0 0x0),
    share 0x5845787a3945361920215a697a366903475849618a3961221708420 (packedPaletteRows 0 0x0),
    share 0x5798a34597805967a427309684650862541a3189625a61213023170 (packedPaletteRows 0 0x0),
    share 0x395a86926475346570287431a468475a90867682495581231102930 (packedPaletteRows 0 0x0),
    share 0x3786649a85473a9450a17923635a590436784761395971221501420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5128 : Classical.choose (branch_form_goal 1 4 [140, 832, 5128]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 5128] tree5128 (by decide +kernel)

private def tree5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6386395aa24775923293471564a613758640917568a071802241830 (packedPaletteRows 0 0x0),
    share 0x8a6391244523795286859746a7488472a63024187a3071501361250 (packedPaletteRows 0 0x0),
    share 0x59a72837393764856a49271423a629486a508921453641001152870 (packedPaletteRows 0 0x0),
    share 0x3a5a73268546238524786a172864847653a03547a19681001147320 (packedPaletteRows 0 0x0),
    share 0x446279659183514a21395873825a2358a4909a48236581006632410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5248 : Classical.choose (branch_form_goal 1 4 [140, 832, 5248]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 5248] tree5248 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [140, 832, 6208]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 6208] tree6208 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 1 4 [140, 832, 7168]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 7168] tree7168 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2320, 4640, 5128, 5248, 6208, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 2320])).mp certify2320 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 5128])).mp certify5128 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 5248])).mp certify5248 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 7168])).mp certify7168 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2068_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x48a572576739b581b9308ab3429908b5754189270613201241530, (packedPaletteRows 15 0x56801a8811408a9401c882a4115204a9013c422620850a0682834121a088d042)) [(0x4725b9a656a831534980768376965478919857a20623102142530, (packedPaletteRows 11 0x3d082a441512038885c422e209710218410c10aa0615024)), (0x47152ba7a995382349a087638928045ba58ab9410613201241530, (packedPaletteRows 16 0xba403d101a810f4047a015ca01a410711068841440ae141709058413412160853024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x52883943a923447615547069769a5607583a52390917201162340,
    color 0xa684339a216054957970453a79a82056753728968514213206140,
    color 0x64a753812690398230658785172970685583a794a411244206310,
    color 0x24937943068781427659842a7a15650678385697a813102215340,
    color 0x8374215465a62a9815076984a859798a692678a37a04133105240,
    color 0xa2937943405a7541856927837a8846a59682519a0513102162430,
    color 0x87a322734102965a79a8636591a5076841469857a903142851430,
    color 0x967032a357a98125430546875a986428679867497612113403250,
    color 0x728839a3791946125567a8a12576450873a786595602143013420,
    color 0x637058a956562a64035789a89749a240821834a67812113403250,
    color 0x709256a6834597624327809154978a68375347658a12401153620,
    color 0x39a8752a426028137056798447562607a71986a35811243309140,
    color 0x9031745546a64726832870598576a4985813a7467822103913420,
    color 0xa491261578037a35667051689a78560a432574689521342032410,
    color 0x92a7275064843575069834683a93784a649a6172a415102132750,
    color 0x504963778435218a5a2380698a5214975a6346759812103614720,
    color 0x34867a3a62921752850769846a857516921a97538701243903140,
    color 0x30485939564a872642678059278684a75a1547637612103913420,
    color 0xa37478951a2048926568739a736648597165a7828603112205430,
    color 0x8494736a893134627680a56a72950894792a54730715103512460,
    color 0x7865142a9743987057698221695a0836559178346832104451320,
    color 0x59789a860385a214526a793843261376549537640312108417520,
    color 0x4537239642a08a9150756984528a708567815a639a11243603140,
    color 0x785139607824936a440729184566a9781a9385768a13502215340,
    color 0x940582a47121a5396675081693870869468719525633142207430,
    color 0x8375274a0395437672a8454896109853632184a95916102612370,
    color 0x3a78261a3968a94056789319586874a0596157825745132201430,
    color 0x872593213aa1685067598265a197896041987a635642143307420,
    color 0x534747461035918065798497864a9087268251938922133106240,
    color 0x943530568a428575179806764a5a8906367182942613221041350,
    color 0x8475365a29379a29134068a68275076814a689170613204214530,
    color 0x348577a59526a385064981a8162698a17437926a0613204214350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_2240 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 2240]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 2240] treecertify2068_2240 (by decide +kernel)

private def treecertify2068_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x45215a96b5729686953b84ab892307861836419a0613204423150, (packedPaletteRows 11 0x2d08168111402a90414809e240f0a0a8245c112e084f030)) [(0x478659b5092b931a0286343174658074696524871623112407530, (packedPaletteRows 15 0x3d202a820740889105484224115110b86054242e10550505822540c160493012)), (0x40ba5975586b9719a6240531546860374237694b1623112403750, (packedPaletteRows 13 0x159007a4045012e4111204290154482a2111104a8813428260a11024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x372a431b2886a120587963b89279046a76978a415746231109430, (packedPaletteRows 12 0x1c203d202e8101210b9041480aa221510898822428020a11024)) [(0x496875257956491389506bb35a8108347ab762140613206243150, (packedPaletteRows 14 0x2681134049a015c8206409520288905c4222204f090a84114122a0847012)), (0x19504aa6b87632b21ab748b569237860484b13596432571051320, (packedPaletteRows 13 0x158409a404d102684054109a024500964401110888154120e0895042))] [exclude, exclude, color 0x930a5247b1874656780b718a7085392a5b7848a113224405310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x8360a587993422167a0768544589a67a305a52675114211208340,
    color 0xa39023a819746637267845094859a076575689235614213208140,
    color 0x64902835773165392076858a612385706a6853949711244208310,
    color 0x85992a102674a85633460897437957a4809684756411236052130,
    color 0xa734154259143692750869746879a96a18a576239701233205140,
    color 0x3785062494168614a9a73052589a46805134758665221a3013420,
    color 0x89743a2a66487a591537066871550867413647a90922103153420,
    color 0x4237976508a7513243085647a7685890426853696512113409270,
    color 0x9433a82716a858219073567659205867469a71488a24103153420,
    color 0x48302769a6054a89563a27528917a958637514986512143103420,
    color 0x36417520812a9380586974a8649597a2697a85638642103315240,
    color 0x6029788a396227349798201a45a98546a7837645a815301135620,
    color 0x9142354237a0865a75087964687299a51a7695137a01243362140,
    color 0x60a89578273656729914708a465a7139839581a248135022a1360,
    color 0x94a21876381a571393780aa269505876489524711663241052430,
    color 0xa485269265783767a68094294a33089458597a130713107142560,
    color 0x35486a6745187943592a5036a8596206478624970712103312450,
    color 0xa9336a54275068127406798516a89256a71896a38902143713240,
    color 0x84a03857942a71928236508a6a5a9860535a96176512173013420,
    color 0x129561934a0778a45a8429a4725379a868647a916402531501320,
    color 0xa73684312905a28058796386157495a8718a97425794132201430,
    color 0x63a38706492825764798251a985a7809561647535a12403413620,
    color 0x5771268229354a839390a786a8157a96594281a56403144501230,
    color 0x5a7985a9673827135845702664530469846827190613102214350,
    color 0x6437398a5930a6215506a9256a107856448769239a11243027410,
    color 0xa623928a673464549570839548104865778156a25413102712630,
    color 0xa2494778845a93106859741476a6508978961a522733122106340,
    color 0x8373a1250112a6807859646a1875802a7a6975839742143503240,
    color 0x8aa2542701371980687954459686308a5785a6329513142206340,
    color 0x84525309a767982907643531492758491461758aa613206214830,
    color 0x54682a7539879a5301978646a32a9856491568a40613201241530,
    color 0x52539264a54689787a4095a57813067817896a310613204412350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_2688 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 2688]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 2688] treecertify2068_2688 (by decide +kernel)

private def treecertify2068_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x9471651349520572465608738397606485928974a618231021430,
    color 0xa72546209a694438585497a6537a8097536158726711302832140,
    color 0x7491391562a81952306587657a2073658a6287942a13244806310,
    color 0x73981548a540a218948a079669274075683679315921231027340,
    color 0x39a615654018287a647839a175489a9458429a350761203324610,
    color 0x236a981739464812a0576893657a0958657841a28914132207430,
    color 0x82a396379046165838715a678a20567844a258165a34201127430,
    color 0xa427561579047349890a8356391a6860475a67926912132501430,
    color 0x347425365398a956268a736a18310a95858947218701204214530,
    color 0x7624983359808355780a423456701a43749728a3a612912079150,
    color 0x302475a6455893a86340974968a95a6326371952a712107126540,
    color 0x365693280943a78240528719794a8987563435768712401165320,
    color 0x3a546725836989756731908494a85594112634754701227013680,
    color 0x98a7374851237632a504a9714563a945863897a20511602264310,
    color 0x327468456850a4597739811a6499517a8839527a6701223013540,
    color 0xa9259a53873953673680146293840856787462a90614201142530,
    color 0x87a4763509542158a08692379482169458353674a412107316520,
    color 0x3568531467a8971a240a95766957481647236a982701223403150,
    color 0x3762464597a86128a8093274a7494856718496350752103315620,
    color 0x3765436581841476291765a289790485a4637a982701223503410,
    color 0x42832956097a56464a879397341084567a1578428913102612530,
    color 0x356643567a298a7a850294912768a350647a91861702114485320,
    color 0x36475a468309978318594072a429523508a7853a5712117024390,
    color 0x6541344a63a9751a809657848a962085927a95319531271806340,
    color 0xa589724653377316887240594566093852a789160514102612340,
    color 0x51338a469723a29156587373a986407588756a919a01241806430,
    color 0x6358a3247a7042505748694687554908a9825143a812113093270,
    color 0x54982167211987507659836819770569496a4852a834132206430,
    color 0xa872564a21386a709578644695a70368965183729813142205340,
    color 0xa543598647678149517062719a30426a9267439a8612305325410,
    color 0xa8a23749126571a0659874492a697680328376517653241109340,
    color 0x4541257a368362960298a5a93789a7654768a4910612301531420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_3136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 3136] treecertify2068_3136 (by decide +kernel)

private def treecertify2068_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa5916410249872689476085332a76845a07948627613231051430,
    color 0x3a95893644a2748a90964a87782690a5626178535611203723140,
    color 0x90a3643274593a596705868267a759a0336285745711214402310,
    color 0x392a084a456778613537608a8a524471905297846411236052130,
    color 0x84a9235986943624a50486a96a792856112675837a01213305140,
    color 0x3957a624257086a130518a698977a809523698a76411236052310,
    color 0x972708256658439179860538159a4570686394726511342032410,
    color 0x8a4a94163705295340485796561a475086a796a36512123301240,
    color 0x3719243a6549894a7679a2a12674857069a654135602183013420,
    color 0x93766a8554076470483692279484509688935417a812123103520,
    color 0x9786134150317580856974564982907a66598713a742123309240,
    color 0x507497362a3885369489a0129683469a85445763a612701147520,
    color 0xa685847447023a1260867954597a650a727968139611233208140,
    color 0x5a08369a349767548107856989584690a452a6837921213302410,
    color 0x253787460648861499207593851a840577256a386511392032410,
    color 0x45767895396843780946152946507824663a9472a812301132750,
    color 0x96723554849641279379802678691a05478467350812103315420,
    color 0x657a942a3496879344a5870698475658112865737a01213302140,
    color 0x3884719aa23565793204879a6547953685a321860514102261340,
    color 0x3540794729468721563079a25617895049364a5865112a3023410,
    color 0x35596263781a3472068135a9816084356462789a8a14702752410,
    color 0x853358049a6a718208756917695a40675465a7137a92123103420,
    color 0x324754950697458a157360898372aa89047694326712116032450,
    color 0x137863589364296a778016a3a4975a9784715a896402521501230,
    color 0x32a0794798758a129583a02765aa658047483a166512143013420,
    color 0x53a4397919482651416578926756578098745263a601223803410,
    color 0x32496475058a674593806aa78598a704346a28376712116032450,
    color 0x32907a486a57a96893507296582a5760474135966512143013420,
    color 0x23a7460618869a572580a397163a4809718297566553142012430,
    color 0x895245a79237684041367961a9370468a568794a4613205215830,
    color 0x574768a519946a28053a413a92809387528a47694613204253710,
    color 0x6a457525749462a31980655a37940738189462170613206213450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_3200 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 3200] treecertify2068_3200 (by decide +kernel)

private def treecertify2068_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x60783453aa1892931765780492654570638598278914221105340,
    color 0x30745264585975a69186a0379a872739a6312849a741201231450,
    color 0x5a0748621749a36a5058762897136850795263846811234402310,
    color 0x3457281725909814303689a7754a8a19045289456416236052130,
    color 0x356520491678837a540397567a4528a79968423aa711206234150,
    color 0x70685a485a4321387879a02454639145a46a29719513602216380,
    color 0x485936347702293a5709a8738590567849a21856a516241106430,
    color 0x2456959809247326aa072389319a6860475745a66718132a01430,
    color 0x32a556a48467742357185a958a240793819648a36701201321450,
    color 0x6424a7a9859387506345a93567497a30671598625a12812062140,
    color 0x3764a548684396289106a7267839a374812549735701221031460,
    color 0xa361739a472097564514069a2597a067853a25678914231021340,
    color 0x134823475290a2538863a9747a94382a995a26416407561051230,
    color 0x345675948436687512586093795a0387496248a70712102132450,
    color 0x325698526934789a39a075a73280678544a897168714201162430,
    color 0x73485a7162098960679853196789508478156472a624132201430,
    color 0x90748a16a34757482358902a29a16785396673546412104351720,
    color 0x3968a45345396a842581a6097659a768312938642701221401350,
    color 0x20a761795718943a548590215643945a7a6823978513602246310,
    color 0x9453687923a07926a30578a865905786452874168a11241025430,
    color 0x64479a6787943655028364378410863572195837a812102512940,
    color 0x34576a640586a521580793594a89763a4a2768342701221341650,
    color 0x35480546469aa7941238a90678a939a3085268576712112032540,
    color 0x394a7658258449673841307a52749a9381728a690761201321640,
    color 0x3749059656846a8412638a099638450a3a3258944712112032560,
    color 0x86339564a9502a953a0836538620857644928a757614211028430,
    color 0x3645865205a9587a7940232936876803993a71464712114036520,
    color 0x5861384a159835207586944a768659a07a6297317a23241106340,
    color 0x539a6812032516708679546758a79056396715828a43142209340,
    color 0x49a2642783793150567894a658730895687259615913241102340,
    color 0x525067947862a543149a08748a6a864578a375264613213023510,
    color 0x3a937215844961a059786372a596078a52a495715984231102430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_3328 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 3328] treecertify2068_3328 (by decide +kernel)

private def treecertify2068_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3958764256434139a691885306727a58706854a4927081201172430, (packedPaletteRows 8 0x9e004d02268085208a8903442161415024)) [(0x79a218314537362a65a790658745492807365865a29a91241801340, (packedPaletteRows 8 0x8c80262026a013404291004811a1401044)), (0x32954a549a624173783155730866389a806754a9276071201182430, (packedPaletteRows 7 0x1502164115120688454411218130a0))] [exclude, exclude, color 0x58371261394242597846065783a5946087554789a861231901430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69a3a419332484872664807985a96708653763a90812102271340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4114 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4114] treecertify2068_4114 (by decide +kernel)

private def treecertify2068_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x698347a302464519a185a5847065796a65071275863872123013240, (packedPaletteRows 8 0x9e001e8026a0134109a0154842a1209048)) [(0x9487125a84253a1968475743069a598406756921a78071203362140, (packedPaletteRows 6 0x27200784079041442221807042)), (0x89a3569301745489287646705a97428659a02165873a61213023140, (packedPaletteRows 6 0xf40134089a012444160905042))] [exclude, exclude, color 0x257397148431816a42986905697850567968372a0641302253140, exclude, exclude, exclude, color 0x9843636529807513596a7043987a9830756247856812124104230, exclude, exclude, color 0x284953997a468136a287568049a784907653752a0513102217340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4132 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4132] treecertify2068_4132 (by decide +kernel)

private def treecertify2068_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8a953462713924765a92067856178a068537382a594971214408310, (packedPaletteRows 10 0x2b800ba00aa40550116410120438813c208a0901044)) [(0xa750349226153489693707685896576387055a28364971214402310, (packedPaletteRows 5 0x15a00ac8056202b080f402)), (0x5394a934a1592867a372076857162a078536685a394871214204310, (packedPaletteRows 7 0x268002409310898823420820885042))] [exclude, exclude, exclude, exclude, color 0x346049a7923835a86056877a815897503a8935646512124104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4144 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4144] treecertify2068_4144 (by decide +kernel)

private def treecertify2068_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x78204153436a641253a950768946a947a75906968729a3122108340, (packedPaletteRows 7 0x47001f20114088a020c4806210b090)) [(0x342a62899538764519a77854a068a17505768372569691132012340, (packedPaletteRows 7 0x27002b40094204a0454810a2201104)), (0x32657784013258941698a7904638a4279581079a678641236052130, (packedPaletteRows 5 0xb22059082c822a2215090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4162 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4162] treecertify2068_4162 (by decide +kernel)

private def treecertify2068_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x278398a1465176a69528506798414a59379a9a86752a50142201340, (packedPaletteRows 8 0x3d0026201e840f40839401c880e4051108)) [(0x26a489641375704723180567984587a99056a398612893122105340, (packedPaletteRows 6 0x13400d40849045480a62415082)), (0x624438a317955a4a1953057689497148087678a9612583122607340, (packedPaletteRows 5 0x5c002a1004842224150a0))] [exclude, color 0x214957836733a96842a5768336897065759148628a04102215430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4164 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4164] treecertify2068_4164 (by decide +kernel)

private def treecertify2068_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6a4982713a84207571a6057698336546095879a8162851132209430, (packedPaletteRows 8 0x9d001e202a82154045910144812208b0a0)) [(0x463852613794206789410567893a75570946a4185729a1132205430, (packedPaletteRows 7 0x46801a8051204a90114482a2055082)), (0x26a0498373487511257650769838a589640a4791562a53122109430, (packedPaletteRows 2 0x1b8013900))] [exclude, exclude, exclude, exclude, exclude, color 0x6941753a860a17879238352a5865067842a584677903142215430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4168] treecertify2068_4168 (by decide +kernel)

private def treecertify2068_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x46853921794859a2a93107658a318605678487a56121a3142207430, (packedPaletteRows 9 0xdc007c40350816440b20809024c42262093102)) [(0x87315274391429aa8695576839681740a5876a987525a0132201430, (packedPaletteRows 3 0xc808a240d082)), (0x4396873197455032815aa0863a7326057684569a827811241207430, (packedPaletteRows 4 0x6d0034882a41050a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94561a98a37628a35385967158a507684861745a6730142201430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4176 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4176] treecertify2068_4176 (by decide +kernel)

private def treecertify2068_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x485139738142a46a962767580947a94550768368a72063102251340, (packedPaletteRows 7 0x4e400b08114208a045488064113104)) [(0x478068a975992345a42320a365931576a47608684a7651112207430, (packedPaletteRows 5 0x1384039042c48222211108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4226 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4226] treecertify2068_4226 (by decide +kernel)

private def treecertify2068_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x845942a3986a314671839372a36a575076841a59768760102215430, (packedPaletteRows 9 0x11a002c80254012805322099044c810a2405102)) [(0xa2735563489634a91847567838679149a0761a48692780122015430, (packedPaletteRows 8 0x2e0056400a840720819012c4216208b102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4240 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4240] treecertify2068_4240 (by decide +kernel)

private def treecertify2068_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6a32792785335219a150869737153a089a658415792194142608430, (packedPaletteRows 6 0x2b8015410aa010481262111102)) [(0x48396a21a672903935058796474a813a098667138a2581142207340, (packedPaletteRows 4 0x99044c80aa220d102)), (0x473951248a1260584a0568973397688605a75187492a76132201430, (packedPaletteRows 4 0x9d002610264083108))] [exclude, color 0xa98254274849603a960789545a461762585916733601133158240, exclude, exclude, exclude, exclude, exclude, color 0x21a993647a8549218875365361a708564497a812a803122507430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4256 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4256] treecertify2068_4256 (by decide +kernel)

private def treecertify2068_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a689751a742024a96057698393687590467481a592671132205430, (packedPaletteRows 8 0x8d0055042a811540489102c810a240f102)) [(0x2a80435476a63729185067984158a787590a69385129a4122105340, (packedPaletteRows 7 0x1e402a821540279101c480e208d102)), (0x94a78259435203816a056798487a16560379613a892a61142205340, (packedPaletteRows 6 0x1f400940879103c808a2411108))] [exclude, exclude, exclude, color 0x294179168335a3879a9026765a850687487421950834102251430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4288 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4288] treecertify2068_4288 (by decide +kernel)

private def treecertify2068_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa389327746129a345869645908781a455078639687a071102251340, (packedPaletteRows 4 0xac402488264113204)) [(0x27685a9a823945154a763068972489326a458937564071107143520, (packedPaletteRows 3 0x1680270811220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4354 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4354] treecertify2068_4354 (by decide +kernel)

private def treecertify2068_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8a63a37974042532865150798647194a958a638a572150112269340, (packedPaletteRows 5 0x138804c2055202a8207220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4356 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4356] treecertify2068_4356 (by decide +kernel)

private def treecertify2068_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x28445863619a9077962405798633856a074897145825a1132201430, (packedPaletteRows 2 0xf1005840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4360 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4360] treecertify2068_4360 (by decide +kernel)

private def treecertify2068_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x418a3a4563997a47983105836376580578648649a27692102275430, (packedPaletteRows 7 0x2e200688034081a0154882a4115204)) [(0x93a276945706183a2819538a686972506874145a697780241125430, (packedPaletteRows 6 0xf80098803a101d022a4405202)), (0x91784a456074398a8163a59277395605687426a7418683102215430, (packedPaletteRows 3 0x2e20068111208))] [exclude, exclude, exclude, exclude, color 0x7135498729409a826865733596150786486159a2a640132215430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4368 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4368] treecertify2068_4368 (by decide +kernel)

private def treecertify2068_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x71489a3436a2805a790569874985163907a5a738192566142201340, (packedPaletteRows 3 0x3e200b0811204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4384 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4384] treecertify2068_4384 (by decide +kernel)

private def treecertify2068_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x92a86248372361a75a394978052584a2a0379835476051106614320 (packedPaletteRows 1 0x13900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4610 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4610] treecertify2068_4610 (by decide +kernel)

private def treecertify2068_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x512743a6a4594372768305978647941a068586a9152a63122801340 (packedPaletteRows 2 0x172013840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4612 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4612] treecertify2068_4612 (by decide +kernel)

private def treecertify2068_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x782664393450a972681a50978637514a09871578642a93122105430 (packedPaletteRows 1 0x11c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4616 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4616] treecertify2068_4616 (by decide +kernel)

private def treecertify2068_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9356a284a6713988a915253766759a50876424a6158780142102430 (packedPaletteRows 4 0x4c401d400e8407408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4624 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4624] treecertify2068_4624 (by decide +kernel)

private def treecertify2068_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x25a59727408691335636a8974a793408645749765a2861102412530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4640 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4640] treecertify2068_4640 (by decide +kernel)

private def treecertify2068_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3764a24732904985760586973596186a085441795628a1132201430 (packedPaletteRows 2 0x1e810f404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_4736 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 4736] treecertify2068_4736 (by decide +kernel)

private def treecertify2068_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x62793789a5654982a1674359028862a107a46935476a51103413720 (packedPaletteRows 1 0x7900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5122 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5122] treecertify2068_5122 (by decide +kernel)

private def treecertify2068_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7265284467a1408951630685974814950768a8715925a3132902340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5124 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5124] treecertify2068_5124 (by decide +kernel)

private def treecertify2068_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a9743875943976a482365a90275645037862365a18061102215340 (packedPaletteRows 2 0x132011880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5128 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5128] treecertify2068_5128 (by decide +kernel)

private def treecertify2068_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x29749646351470951a270a8291695a086754a751486853132206430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5136] treecertify2068_5136 (by decide +kernel)

private def treecertify2068_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa426793085493a7356508296448961365a876218357851102712340 (packedPaletteRows 3 0x16801f2015880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5152 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5152] treecertify2068_5152 (by decide +kernel)

private def treecertify2068_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a482785439276519a06758937951694a607876a152a91132208430 (packedPaletteRows 1 0xb880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5184 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5184] treecertify2068_5184 (by decide +kernel)

private def treecertify2068_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7559123632307a978507659848a195980a6336a71926a4142201340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5248 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5248] treecertify2068_5248 (by decide +kernel)

private def treecertify2068_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x386497561a2042495a057896393a658a0496495a8125a1132208430 (packedPaletteRows 2 0x1b4007880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_5376 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 5376] treecertify2068_5376 (by decide +kernel)

private def treecertify2068_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0354a658546727684941780939a12468a9512937a8637120721a540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_6208 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 6208] treecertify2068_6208 (by decide +kernel)

private def treecertify2068_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4a34593798604765280186579956726908542874693a51213203410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_6272 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 6272] treecertify2068_6272 (by decide +kernel)

private def treecertify2068_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x53a689465654a37842417908a89352709a362a16893071201231640 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_6400 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 6400] treecertify2068_6400 (by decide +kernel)

private def treecertify2068_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4385a560474239826a31798a525376698457a751986071201621430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_6656 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 6656] treecertify2068_6656 (by decide +kernel)

private def treecertify2068_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa463825434639368275a970818715a705a149574826071206215430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068_7168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2068, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2068, 7168] treecertify2068_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068 : Classical.choose (branch_form_goal 1 4 [140, 832, 2068]) := by
  apply from_cover_form_goal 1 3 [140, 832, 2068] [2240, 2688, 3136, 3200, 3328, 4114, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 832, 2068] [2240, 2688, 3136, 3200, 3328, 4114, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 2240])).mp certify2068_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 2688])).mp certify2068_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 3136])).mp certify2068_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 3200])).mp certify2068_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 3328])).mp certify2068_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4114])).mp certify2068_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4132])).mp certify2068_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4144])).mp certify2068_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4162])).mp certify2068_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4164])).mp certify2068_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4168])).mp certify2068_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4176])).mp certify2068_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4226])).mp certify2068_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4240])).mp certify2068_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4256])).mp certify2068_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4288])).mp certify2068_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4354])).mp certify2068_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4356])).mp certify2068_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4360])).mp certify2068_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4368])).mp certify2068_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4384])).mp certify2068_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4610])).mp certify2068_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4612])).mp certify2068_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4616])).mp certify2068_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4624])).mp certify2068_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4640])).mp certify2068_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 4736])).mp certify2068_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5122])).mp certify2068_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5124])).mp certify2068_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5128])).mp certify2068_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5136])).mp certify2068_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5152])).mp certify2068_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5184])).mp certify2068_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5248])).mp certify2068_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 5376])).mp certify2068_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 6208])).mp certify2068_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 6272])).mp certify2068_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 6400])).mp certify2068_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 6656])).mp certify2068_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2068, 7168])).mp certify2068_7168 ht

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x53a6357820841349785610a497227369765a1847653a91024816520 (packedPaletteRows 1 0x7420),
    share 0x231894769443689738215276a048a97a956885a1379645021051320 (packedPaletteRows 1 0x15840),
    share 0x14528776a35324394687345916853a407658a1952868a0211607230 (packedPaletteRows 4 0x9c404d08128109402),
    share 0x31617845720859263a93056485a69740865769548a19a7231401230 (packedPaletteRows 1 0x11840),
    share 0x14a73926a95827a6456197038934a758649a8251764643021051230 (packedPaletteRows 1 0xf420),
    share 0x59216483094a626278472865a919a32747a19047653a71305513420 (packedPaletteRows 1 0x11880),
    share 0x2553a4097647637985a86a195244651879606392187941302281350 (packedPaletteRows 1 0x11810),
    share 0x2531767642538943a28a98026a2897896a549a51367641041051320 (packedPaletteRows 0 0x0),
    share 0x42385489a27185564975410a359a74a09376a318792061201732850 (packedPaletteRows 1 0x7a00),
    share 0x6195764837293829a13a08546a9845406857851a2695a7231401230 (packedPaletteRows 2 0x27400d880),
    share 0x18a63a28879a2756975149603569739275a8951876a643021051230 (packedPaletteRows 1 0x15a00),
    share 0x76575aa8320a498294506975395a834902a82137684631311807250 (packedPaletteRows 0 0x0),
    share 0x5a485603927434675820947316879a93568a7231a86961201182540 (packedPaletteRows 0 0x0),
    share 0x98062757a508514837945a6323a957a384708639421471612206850 (packedPaletteRows 0 0x0),
    share 0x8275a4676572935684316809a24a98698a757a91532581041031740 (packedPaletteRows 0 0x0),
    share 0x54678309456195816624795a372a597a18202964738a81304327150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [140, 832, 4356]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4356] tree4356 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2068, 4356])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 2068])).mp certify2068 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4356])).mp certify4356 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2564_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x734581a46989a3275387650495a4704756896a746a12321801320,
    color 0x38a65754091642964287a6937a598547149187352701203315460,
    color 0x6834a29842a9533a860857647a69806491647a235321711907280,
    color 0x4823a9091458a343287056a68549540a863987247512612069310,
    color 0x38964a2504637578394593a6a4325758940975820711206612830,
    color 0x95a32863a4460126480865734375a4079793a2848a21511075260,
    color 0x308549956a6746548727683929a4875107413285a711203312460,
    color 0x3287481569654975637984a462350398a69452834701217302510,
    color 0x740a51a69530829a843475969a7348746508697a6412122501830,
    color 0x3a845267394522317869357693110689769785a45701204416230,
    color 0x3892456071578a830564a9721a4a4891749a72636751203312850,
    color 0x35974658767a265928364714a9889a5406a384294701213023510,
    color 0x2988a350969275732a7a321946298a54380374560314601164520,
    color 0x34148687aa72475362087564967a330895a419838a21651031270,
    color 0x30462a458154989a46263785876968a107a192346751203312950,
    color 0x3696914a82540827456379a837647a86573a86925701219023410,
    color 0xa4337796258935742a80636349a80a76492648150611501852730,
    color 0x37a9642a89847625490975635978a203578856348711621301290,
    color 0x38963257354967684a49703525a60879aa5728160711204412830,
    color 0x963415a87450673a827096279a805674889653a4a612321491320,
    color 0x6a3a79836792468a0957645836a40237815742838721511405260,
    color 0x4513a69897a93682096754685932640a8a2178437a31721401290,
    color 0x3725a640846738643a936715536890495782758aa712102512430,
    color 0x3965a54677658a7129468023824794157145923a2701203314560,
    color 0x7496869a3035753948a804276543678a987a35961521211026340,
    color 0x3824a6537567959a0638a4493689054877528439a712102412560,
    color 0x492a989256a658737a045136784075846a8417925813231062930,
    color 0x31458687423943a5576492674988936702391758a701201521340,
    color 0x3461530946a726a4289705a837554379a67948238701216523410,
    color 0x52a5834a598739164690588746290462764839a10612301124350,
    color 0x94253056473a598686195758a7974681036298140612302142350,
    color 0x56904878546462a5358a1793a577a62802784396a612301123450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3088 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 3088]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 3088] treecertify2564_3088 (by decide +kernel)

private def treecertify2564_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x50a61734292898637743850a7a896895746572694613241105230,
    color 0x3257651508a987614497a32596a34a4694319a766701207423150,
    color 0x3a58646594285923147a3058431790569928a746077120a61a230,
    color 0x2407833a8194746236859a89716a248905a396746411625503210,
    color 0x1340829348078a6265a91743a9746567840159688427231051230,
    color 0xa379276581916983270a3485498635176846a7295601452204130,
    color 0x5091854938664a757321a0599563a9728a8237468621401723450,
    color 0x726a454893686135908127935870768455872a941531201472630,
    color 0x64809378a90257867314296a3961756784072a45a512152041830,
    color 0x37a154658896259746732a4897a9a07452348a595701263023160,
    color 0x745953a6880826267309543564701837a6972348a812912079150,
    color 0x4231586488719a536907a2a364979a4689a561246701275025130,
    color 0x739878967534a5322594a01868a29a09876564730412301156720,
    color 0xa846a596a076317837458269726955840279514a9511233042160,
    color 0x83798659843a76212751a094456905a8656437280611302245310,
    color 0x52364a70896786a5a9742387a3506874561479a84813201521630,
    color 0x23998689743564a12560835a236802974768a2190617a01152730,
    color 0xa243886079a378597936145259a676578406952a0711201426830,
    color 0x4a3525697987458123791a068960567a886a72356711243302410,
    color 0xa8945793a061762516847a498a56478303a968155622531104320,
    color 0x3065746979848254802a39825a7a530677a693212711241305640,
    color 0x37259644892645146a0253a548650a9188a16927670127781a940,
    color 0x32465859463a3986547830a1943717029465a289071210aa15230,
    color 0x81658a32825934763a97140857694475641927857406231501230,
    color 0x2363257897aa48934692501754680746a974a6380415102612350,
    color 0x4789226055a9586754389a3497607584668a1927a813201641230,
    color 0x482390859672745a348209963453408567865341a512711063720,
    color 0x493566157157a323764589a95727a9360624189a8701204324150,
    color 0x43a857a9252793670934a1a96840876452a149787913201468230,
    color 0x492433507687165998625a862975a7980a7186340612304514320,
    color 0x96456a573a3798041827a685a7450a84937284952612312405310,
    color 0x8569548014192a643270a879653a7096535186792612342035140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 3136] treecertify2564_3136 (by decide +kernel)

private def treecertify2564_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa2941a7865895738290574363479a0567489a2648713201651230,
    color 0xa243286a87309567894763511654a7564598a7427401312092810,
    color 0x429084758530579a6a8279435986a756036a2895a711312032140,
    color 0x324083928670a574a6397454869a8256079648256411713053210,
    color 0x3248799a574541680952a6837354aa61097892746411832052130,
    color 0x629873a835778352380a4961165a4764549625875a01213409210,
    color 0x39a27647540581a302581697759830794724896a6411632052310,
    color 0x7498256783056a13a26047391a50867452753869a611342092810,
    color 0x6743547a936563740419a58298a14206587a68738312123501640,
    color 0x84713a636799546a71a953a397426087459147a66402521051230,
    color 0x430961725469846a097582862a97850645768413a312133507120,
    color 0xa174709853685785a43192295a658674097a15466902123381720,
    color 0x685574a2938364957a024918948250986a556743a812301137620,
    color 0x9452330a49768a597a2468011a9757645257a6398701312642310,
    color 0x98a34753526264a946079a8556409678167852935a11203381240,
    color 0x64743a99a648219595230757461087546395a8242711382a03810,
    color 0x56245053894467470a9813734869a2756a8976528912301132540,
    color 0x60971794825365a8295a3417a8743578640956a88113201429630,
    color 0x60983792a533481aa4872519654497850574a8968911302247310,
    color 0x63a87968497257689023a1149350856477a895264551312203810,
    color 0x3a2797558345460a69587381a6960817248239619612403712450,
    color 0x2519a48308713903246a957968aa8016796a27586431572052130,
    color 0x3a9538626577692a6487a9154a589597a80245830712103413260,
    color 0x3957aa87502476230134698a84a19468728794a56416235501230,
    color 0x973a904a6894596725367a188578645a05a386496712123013420,
    color 0x48782655648956a39247011746308574626734a8a731312092510,
    color 0x3525886467a9430438679a6a791907582792a581a712104412560,
    color 0xa62457964867353574a8911287558674094586324701213302610,
    color 0x83a4994507958aa63758122164758764017a35846502123413920,
    color 0x792538734166a24358702948a69a09876561847a0612305415320,
    color 0x96451713626a98847529a358762a578103a985460612304435120,
    color 0xa538925477928534587a1698a5667a94046723890612301143250]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3200 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 3200] treecertify2564_3200 (by decide +kernel)

private def treecertify2564_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x593a7824290a8a743780693543a9706749a792656411281501230,
    color 0x3459140a76852546959186a38a9526498a2638476701203321450,
    color 0x43a56597867126a8236940a57853207989a183470711204423160,
    color 0x5298324a0671a89770658a73169a97864487a9536411325503210,
    color 0x3594091759673a1826847305a4587860a497264a6412132052130,
    color 0x3576159a678a89362463a0978a692385192174a84701257021560,
    color 0x4958a56868772163634a902576a105a8725431980731204324160,
    color 0x321a78935825369a6793088a47306874594856a16741201541230,
    color 0xa0378a94783836a7635a14929183a578640674282912102461730,
    color 0x36a86742495437585219a6759a39407a81a549875701261021460,
    color 0x5490478a683643893a40253567479a0866128a972a12312067140,
    color 0x34565a368a763924680795721a515938a93a58218701246021340,
    color 0x380259796044627874a681235186a67489039675a712133401920,
    color 0x78a463828593246713a6407597584468956972a86401231051230,
    color 0x204537aa739963a468157042465384679897312a7415102261350,
    color 0x57893066a4823a579a1428a936506874512475964631201521730,
    color 0x364a8298a967535731940898645058746148672a7621231051230,
    color 0x721a3683a929a3278537a90165937078654895165644251104230,
    color 0x357963525788679a14a9806284aa03947428a7350761201421360,
    color 0x3a42693140595a645831a7625a38459367349a625701277602410,
    color 0x783456a1a935a991034867a3867078265647128a5622451104230,
    color 0x4636425937864913a49805a29545068a797185628701271321640,
    color 0x37a856456422964a6439701848a5907985a239a59712103513240,
    color 0xa179384284783726376095a45a846695847682516401231501230,
    color 0x3a656327508245790458913a7569a328789317a64712144601250,
    color 0x4197863854a52a89694027a7459087645298a4716a31201521830,
    color 0x3a82685459764a94625308739a607985a5a869176712134402130,
    color 0x314a936687a9629a8527438975a56874062a74912701231401630,
    color 0x149828a702574a09816453596a4a40987768192a6432531051230,
    color 0x769a40925485674292836a8a139416780384a6150612305513420,
    color 0x5a485497a738929487a0316a5742089a639217850612301135240,
    color 0x3787445986489324067a159654a5816a9a5236780612302152340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3328 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 3328] treecertify2564_3328 (by decide +kernel)

private def treecertify2564_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8943271a9354382729a667430955a8966057485768a051201641230, (packedPaletteRows 8 0x8c80562026809528039101c821e1409048)) [(0x76802a1963845203978a3740596a4956506748a6928891231571230, (packedPaletteRows 6 0x130815208289024302a090b024)), (0x20495836953816a3a71237a480979863a2978686a79461521105230, (packedPaletteRows 3 0x50116210d0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4114 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4114] treecertify2564_4114 (by decide +kernel)

private def treecertify2564_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x62991283807451a73a91748a936a753656748a476925a0102642130, (packedPaletteRows 7 0x1e2013080728099040c40920911042)) [(0x239a531947645037a86568341921658a5764629a8758a0122401730, (packedPaletteRows 7 0x1d080e811528079104c28120909042)), (0x518273682a3370949a279378456a761829a8948512a640145501230, (packedPaletteRows 4 0x990154421e2047048))] [exclude, exclude, color 0x5394a753787804286496a915239178646576a2986a10132201430, exclude, color 0x62991285034331579342a7565743656744a7561978a0102642130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4116 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4116] treecertify2564_4116 (by decide +kernel)

private def treecertify2564_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa62054791364805879427948a15345a956708a91763791322103640, (packedPaletteRows 7 0x370017201584089011c42162051082)) [(0x26779a254084186a947a84219363948a567083a7195061302132740, (packedPaletteRows 7 0x4e4017100d4086a012ca0161815090)), (0x2649892a5065a34a5784672a98379841567038a5791071302132540, (packedPaletteRows 6 0x23200d4406a04350092420f208))] [color 0x46238307836754a4195179406894768890a987230612521153240, color 0x34905a76417805854a86231947a485670738926aa212123603540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4132 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4132] treecertify2564_4132 (by decide +kernel)

private def treecertify2564_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x23748199a810614a54752a6085467aa50764762a359641832052310, (packedPaletteRows 9 0x7c002c804e200e8093280490144422220530c0)) [(0x329481a9a710614497853840a58697a5092676a3259641723053210, (packedPaletteRows 6 0xb801190049042480a22091102)), (0x50197a9293482a7862a74856037a49a26479467385a641315503210, (packedPaletteRows 7 0x461002808528099011420a20911044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4144 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4144] treecertify2564_4144 (by decide +kernel)

private def treecertify2564_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x346a78127845708956192a80364532980524a7274a5641136052130, (packedPaletteRows 7 0x4e04128113210a9043c481e2113090)) [(0x3a6798287125465741a029a53784396a20789686a94641135502130, (packedPaletteRows 7 0x5700272015404894004841e4109108)), (0x3862781974a570a986142a703655349805247826489641136052130, (packedPaletteRows 5 0x13880294014822a240f108))] [exclude, color 0x40597386a8a47165382a9564694a556487035697a921123703120, color 0x2574623a1954883716a3687204795868795a64796401134052130, exclude, color 0x196a4773a494883765719052423965087468619a0a32201521830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4162 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4162] treecertify2564_4162 (by decide +kernel)

private def treecertify2564_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x37a691824936288592a490a6731a38596745147a658580241107230, (packedPaletteRows 7 0x3f000f200f40869103482262045082)) [(0x9287845a6795a4135286a049317346a9674559a6278470231106230, (packedPaletteRows 5 0xf208189044422a140b082)), (0x76a9251317698a15789420a7863835979a65a486529560432204130, (packedPaletteRows 6 0xf100d40819101448122209090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3472915627569a345881a603797856a586497a856810231041230, exclude, exclude, exclude, color 0x187496543a623951620a3798956a898a5a1829545630412204130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4164 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4164] treecertify2564_4164 (by decide +kernel)

private def treecertify2564_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x62a4a3998077458125314396a277a45678407562418093102816530, (packedPaletteRows 7 0x17001b1011120a8825440a61413082)) [(0x71228364839476a86979a582013a54507846697a524063102415730, (packedPaletteRows 7 0x4e0406840340229102c412220550a0)), (0x481a7833a95958569279507642a4656a478127196a8061302214350, (packedPaletteRows 3 0x3e400e1407082))] [exclude, color 0xa23369a5946579753a24873189470584651726494701102612530, exclude, exclude, exclude, color 0x24369a746967082a63853149158507846a9418529a03122851730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4168] treecertify2564_4168 (by decide +kernel)

private def treecertify2564_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x18372a948235a797a36604195549760568476154a28a93201651230, (packedPaletteRows 6 0x1310115008a1045021e4045120)) [(0x93a65812764509781933204858456a05784647a2569a61231902730, (packedPaletteRows 3 0x1d021a4411208)), (0x63912849a687a58275338a146a74965068474167295740231501230, (packedPaletteRows 4 0x3a044ca02a21130a0))] [color 0x62534384a576359a76814973a3614705846486a28210122701530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4176 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4176] treecertify2564_4176 (by decide +kernel)

private def treecertify2564_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa32053a7644513987152473980684a796087459248a761162502130, (packedPaletteRows 7 0x56100e8407408991044820a220b108)) [(0xa95534a967863a27965032a14984137560874586947721122401630, (packedPaletteRows 5 0x118409a044d01024207120)), (0x7855a8337006492a79542190a3639a15607845246789a1122641730, (packedPaletteRows 5 0x98108a1045020e4115104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4226 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4226] treecertify2564_4226 (by decide +kernel)

private def treecertify2564_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4168257936634a3a795a24391a9385506748982a415077102512630, (packedPaletteRows 5 0x59001a0444882a4113202)) [(0x729a6236a39314586a95049a1345780586471684752488102712630, (packedPaletteRows 4 0x7c2054822a404b120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4240 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4240] treecertify2564_4240 (by decide +kernel)

private def treecertify2564_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x46aa9829847290524253906473475607a568815673a56131203a140, (packedPaletteRows 6 0x1f081520889014c42262093102)) [(0x768a4629a852035692370869a34756013875892a5749a1412304160, (packedPaletteRows 3 0x3e40170815208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4256 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4256] treecertify2564_4256 (by decide +kernel)

private def treecertify2564_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3196420578a5a8759864a1392734965678402a58147970132261530, (packedPaletteRows 6 0x1320118101a0434881a4055120)) [(0xa732952897411a685098534a78634550784645961726731024a2130, (packedPaletteRows 5 0xf40889040c48262113104)), (0x82709a46155613658429a8307359645078466a72415a47132802130, (packedPaletteRows 5 0x1390049080c48262093102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4288 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4288] treecertify2564_4288 (by decide +kernel)

private def treecertify2564_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x90257a85734a82254393162809a64897a9538737654781601146520, (packedPaletteRows 3 0x26100f0201404)) [(0x60552a3a727869926542984701a43892894a7647653a71301183520, (packedPaletteRows 3 0x501165013220)), (0x57227338968952465a7648a90129a427a0549747563061301143520, (packedPaletteRows 1 0x13208))] [exclude, color 0x2546079639370486927258136a478893476375643801521145920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4354 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4354] treecertify2564_4354 (by decide +kernel)

private def treecertify2564_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x25391486a74793a8364197830a536a7826747149256640521051230, (packedPaletteRows 6 0x23100b40899404c88064213208)) [(0x719a84462335872a9389a3870468549a7945567a921640261051230, (packedPaletteRows 4 0x1e001e102a500b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4356 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4356] treecertify2564_4356 (by decide +kernel)

private def treecertify2564_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x309a7564739238468355817204a4658a4679289a1767a1102291350, (packedPaletteRows 6 0x1b100b8100a0254a012440b210)) [(0x2658a9587a793648523a40751294659a34683147986061102241350, (packedPaletteRows 2 0x1f0807202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4360 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4360] treecertify2564_4360 (by decide +kernel)

private def treecertify2564_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7a29343476658913765814039863945087464927815092102512730, (packedPaletteRows 9 0x15c006c2055202a8815420aa0455012a8051208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4368 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4368] treecertify2564_4368 (by decide +kernel)

private def treecertify2564_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x652979083775a94654905218386a5338617a2783a46a31402142750, (packedPaletteRows 4 0x6c403610264105202)) [(0x83a7799403a6574650925461328469563478478523a631201182790, (packedPaletteRows 3 0x46100e8113280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4384 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4384] treecertify2564_4384 (by decide +kernel)

private def treecertify2564_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x731a59497868a32598606231a4796a45806745875295a1201421830 (packedPaletteRows 5 0x7c004c401d400e8407408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4610 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4610] treecertify2564_4610 (by decide +kernel)

private def treecertify2564_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x96278a870a1395a18363a54697245658427047591a8052103324160 (packedPaletteRows 1 0xdc00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4616 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4616] treecertify2564_4616 (by decide +kernel)

private def treecertify2564_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x94a3195864253a62a87407369a7948056748815a942761201821530 (packedPaletteRows 2 0xf2013840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4624 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4624] treecertify2564_4624 (by decide +kernel)

private def treecertify2564_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x79384a3549061775628501a93a25645078466879254411231602730 (packedPaletteRows 3 0x4f00268113404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4640 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4640] treecertify2564_4640 (by decide +kernel)

private def treecertify2564_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5312866a4708987a303784956a249689514a74615a2641237502130 (packedPaletteRows 1 0x7408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4736 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 4736] treecertify2564_4736 (by decide +kernel)

private def treecertify2564_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x83626aa7257283579484a589012962853079a675643051104416720 (packedPaletteRows 1 0x9810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5122 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5122] treecertify2564_5122 (by decide +kernel)

private def treecertify2564_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3289a35416a9737a5691693480246a157645259874a650122401730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5124 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5124] treecertify2564_5124 (by decide +kernel)

private def treecertify2564_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8392796947a68336a8545726019654703948523487a041102512360 (packedPaletteRows 2 0xb2015840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5128 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5128] treecertify2564_5128 (by decide +kernel)

private def treecertify2564_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x256a928a031694985364a59814a97306854771865a2583102712630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5136] treecertify2564_5136 (by decide +kernel)

private def treecertify2564_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x94a2567a046398645582796133a987483570832794a071102512460 (packedPaletteRows 2 0xb200d840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5152 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5152] treecertify2564_5152 (by decide +kernel)

private def treecertify2564_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8934532375a9159686128a4379a684567840a172659760211402530 (packedPaletteRows 1 0x9900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5184 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5184] treecertify2564_5184 (by decide +kernel)

private def treecertify2564_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x870354a4430629673623a18959638558674072895a4a41122501730 (packedPaletteRows 2 0x23080d810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5248 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5248] treecertify2564_5248 (by decide +kernel)

private def treecertify2564_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x67345a3993511a897798a34064957a068745a175642852162402130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5376 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 5376] treecertify2564_5376 (by decide +kernel)

private def treecertify2564_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x43a349960575248a317746a8258679658390267a319071201126340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6160 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 6160]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 6160] treecertify2564_6160 (by decide +kernel)

private def treecertify2564_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64a45336798a723989356a0218a7635079a82981547071201126430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6208 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 6208] treecertify2564_6208 (by decide +kernel)

private def treecertify2564_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x436589600952275a836180a797896a807645a273584951213a43210 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6272 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 6272] treecertify2564_6272 (by decide +kernel)

private def treecertify2564_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa439950746282384a537a84197645968a37085972a6071201135240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6400 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 6400] treecertify2564_6400 (by decide +kernel)

private def treecertify2564_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3243459a96276a97853746081a6895708a49847521a071203513260 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_7168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2564, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2564, 7168] treecertify2564_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564 : Classical.choose (branch_form_goal 1 4 [140, 832, 2564]) := by
  apply from_cover_form_goal 1 3 [140, 832, 2564] [3088, 3136, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6160, 6208, 6272, 6400, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 832, 2564] [3088, 3136, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6160, 6208, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 3088])).mp certify2564_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 3136])).mp certify2564_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 3200])).mp certify2564_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 3328])).mp certify2564_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4114])).mp certify2564_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4116])).mp certify2564_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4132])).mp certify2564_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4144])).mp certify2564_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4162])).mp certify2564_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4164])).mp certify2564_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4168])).mp certify2564_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4176])).mp certify2564_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4226])).mp certify2564_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4240])).mp certify2564_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4256])).mp certify2564_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4288])).mp certify2564_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4354])).mp certify2564_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4356])).mp certify2564_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4360])).mp certify2564_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4368])).mp certify2564_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4384])).mp certify2564_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4610])).mp certify2564_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4616])).mp certify2564_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4624])).mp certify2564_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4640])).mp certify2564_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 4736])).mp certify2564_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5122])).mp certify2564_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5124])).mp certify2564_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5128])).mp certify2564_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5136])).mp certify2564_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5152])).mp certify2564_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5184])).mp certify2564_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5248])).mp certify2564_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 5376])).mp certify2564_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 6160])).mp certify2564_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 6208])).mp certify2564_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 6272])).mp certify2564_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 6400])).mp certify2564_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2564, 7168])).mp certify2564_7168 ht

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x28197976355368a53673426a0797943aa48915a2548650112042130, (packedPaletteRows 6 0x2380098108a1045022a4409208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5099646a73a7592a785823476094564310586a8a925683112203170, (packedPaletteRows 4 0x7c203c88224213204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x10473a683a89573291678091a5789392a45086968a5654221104230, (packedPaletteRows 4 0xaa023c8816410f204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79683144395a8024a197a08354a7560256897415746a83221061230, (packedPaletteRows 6 0x1b800b8409a040c8422410d204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x957428a53773686453a820369a738649617584289454a0112902130 (packedPaletteRows 2 0x16a00b408),
    share 0x5616a7295a9a744a768283406594567395401a82937843112032160 (packedPaletteRows 1 0x5810),
    share 0x4537369a842865a15239a76388735991084765498a2650112204130 (packedPaletteRows 2 0xb080f408),
    share 0x30a7648698821352458341709479a6752094364379a911251607280 (packedPaletteRows 2 0x2b8007900),
    share 0x514923648a9243a31463870a5696a397765184957a2860182205130 (packedPaletteRows 0 0x0),
    share 0x318659479572a44573695637a02465a472061839a84682113029150 (packedPaletteRows 2 0xf0815804),
    share 0x815739563423099732820876576948048675199867a654112204130 (packedPaletteRows 4 0xad0056402b0815804),
    share 0x348a5735967804598095423a6429656280a347a3891911211702850 (packedPaletteRows 2 0x2b400d804),
    share 0x16387a9354968753954a7683193a8747295860864a9650221104230 (packedPaletteRows 1 0x3900),
    share 0x5a961853a9606285414870a3987a45029487a515746473221061230 (packedPaletteRows 0 0x0),
    share 0x923459385905464a8718670a419a85490687256a1837a1223103240 (packedPaletteRows 0 0x0),
    share 0x087967167483953589a2058464658a52463079a1473941221301780 (packedPaletteRows 0 0x0),
    share 0x52877485a93834697069214a846a376903245774a639a1251102580 (packedPaletteRows 0 0x0),
    share 0x567a7548843a386570315a9644a985682340a794678971221031250 (packedPaletteRows 0 0x0),
    share 0x5a75468989743986707651a3443786632490a816a59941221031270 (packedPaletteRows 0 0x0),
    share 0x7867567a85633a9840381a5924963259032a74459769a1241201780 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 4 [140, 832, 4226]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4226] tree4226 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2564, 4226])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 2564])).mp certify2564 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4226])).mp certify4226 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x50a47384761729321635049878965427859046a8659461231105230, (packedPaletteRows 7 0x56801a8815280991054822a408f108)) [(0x598a379a5013228413802569a65984a370986463487461261105320, (packedPaletteRows 7 0x3e20170093420794054411e1415044)), (0x509336928817329a178305a467859aa254708947859461a21105230, (packedPaletteRows 5 0xd48069401c480e210d0c0))] [color 0x4396753018567725929568432583a723890874620861104421750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2946a830934615a1645473a297584a72a9531728596680106327140, (packedPaletteRows 10 0x22901340859102c481e2115102886044280e0907042)) [(0x2a769130835648456947256936943875981a421a578580102372160, (packedPaletteRows 9 0x15480aa2045082a810f22079042440861407042)), (0x278696302546a3a5295213487a9782759a3618a6579480101371620, (packedPaletteRows 3 0x44a022440b048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x873656905423189672598a37496438457860a417896071102245130, (packedPaletteRows 9 0x7a007a045500aa404511058842c40aa1055042)) [(0x58a8269014293349a9a4735683a958456870765a812061102245130, (packedPaletteRows 6 0x1e804720878813c20920909042)), (0x2915864a24623865953786094a643770925a74a9581083101371260, (packedPaletteRows 5 0xb4109a043c80a22115048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4377158362097a3634a2899216369824185294762805157601530, color 0x4977502346642882a5671963958678450586a4930813102237410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24369a9140a6775485287095a7648759036479a2356641312052310, (packedPaletteRows 7 0x16802300914044a014c42222091044)) [(0x34258a819072478a69a340559678925a06487843296641613053210, (packedPaletteRows 6 0x2b100940879014c412a180f082)), (0x2345a984709a1987aa7280558197875a04397294386641132052310, (packedPaletteRows 3 0x24822a2115102))] [color 0x543a9071286a97266a5749786458259674078a936421313053210, exclude, color 0x487292596721598a36840aa16a6052837673a8450831104436210, exclude, exclude, exclude, exclude, exclude, exclude, color 0x936728710549278a3650485986128965785346796441123053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30855762478a65a7312a0659494285a436209761a98482131701350, (packedPaletteRows 7 0x560126811128089104c82224093108)) [(0x2604a354a73692678130962857583a86a540378157a584121701420, (packedPaletteRows 6 0x26840d40839404c482220930a0)), (0x24566147a79675139a329804686295950821a7a4725083103352160, (packedPaletteRows 7 0x56042700894204a0425011e4415110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25943157a738a279363a120947634a642758896a427480159061530, (packedPaletteRows 6 0x2740058805a014480a22043082)) [(0x39655845762a273891269a085732957482634816297a80141031450, (packedPaletteRows 3 0x34a01a410f108)), (0x32156a4906359473272039846459a7782415874519a58018667a130, (packedPaletteRows 6 0xf10154802a041500aa500d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x348672573739a598612a5308484a940a52765672849086101241730, (packedPaletteRows 6 0x270093404190844812620850a0)) [(0x27569846978aa38214301a569438059743683a46792681102234710, (packedPaletteRows 4 0x7a102c88164051082)), (0x3216a850776267839729586a45295489712094a5183084103345160, (packedPaletteRows 4 0x2a010c881a2415104))] [exclude, color 0x3574279364a971682a68938a7456930a7a3295746801152042510, exclude, color 0x386576297a0451630247815a987586203797a8939421144052610, exclude, color 0x487357a983691432a52897456397a5084a9873416102211045320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2594615a672886374397425a3189368a0491748293a480157031650, (packedPaletteRows 7 0x16800b008b4087a0154421a2043082)) [(0x2614936957a2572383467a1829614580a392a572498780187306510, (packedPaletteRows 7 0x35011a8043280a9012c48122087082)), (0x12094a3847027a219245976697253476895093875a1568531104320, (packedPaletteRows 5 0x158806a0454a0122109102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x862a46435930398670374a985a893697150a4656742741212052130, (packedPaletteRows 5 0xb8408c025502122113104)) [(0x3564770a1569475a1a29834768475296a18420839a5082103263170, (packedPaletteRows 6 0x2b02138045a023482264089120)), (0xa802994735086594a2468a073473895714068926745781312a62130, (packedPaletteRows 5 0x15840ac022c810a220b104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273647841396958615a1784a67848439a07664a927358015503a910, (packedPaletteRows 5 0x5a002c2016010e4407208)) [(0x2896672173465372859a724a7839140298634638951380105541670, (packedPaletteRows 6 0x27401540899102480962415108)), (0x247357689532a846569a3478a6971405a6926592a81380103241570, (packedPaletteRows 5 0x138404a042500864091108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x295487084652a62a34976157319a358267906234a98081104753210, (packedPaletteRows 8 0xac083500aa420b20859015444222107104)) [(0x267687a83529946a349701597258540a962848536a2081103327610, (packedPaletteRows 6 0x2b020b40479023c80aa2209102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32749761698354252a80947a896515738a9664a3871480124051320, (packedPaletteRows 6 0x16820540879043480aa2113102)) [(0x38254657726917312460938934515479362a76394a5a80188025710, (packedPaletteRows 4 0x8a0114820a4049120)), (0x38245743657a19512306a7897a414507a23962579a4a80188924510, (packedPaletteRows 4 0x6a0114880a410d202))] [exclude, color 0x4673534683a952527108a4296457453691583a76a880121071320, exclude, color 0x35657806092a732974387329484a92716461a2952801185465130, exclude, exclude, color 0x3a74692536845352617409876a44237a8943286a7801185502310, exclude, color 0x25647a853769a5425683a857683016927643827a3801124704150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3458a67225908a463013784697894a9756042a6a985641231051230, (packedPaletteRows 4 0xac404e0116440b208)) [(0x35789682a54026a730139a7858946747a5029676a94641231051230, (packedPaletteRows 3 0x4e202b080b408)), (0x35784692257a9a5480146839783a96a78960256478a641231051230, (packedPaletteRows 3 0x560116810f208))] [color 0x302596a6781743a84a298305856738a9467387a69412152702150, exclude, exclude, exclude, color 0x38673649294561520976a81a395756430215a413a802188253490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2356a581945646a796347a0287a36870935119827a5088102231960, (packedPaletteRows 7 0x56202708074207a041d0092440b208)) [(0x26344652754987961a38690159352a72a6345a14732180188032790, (packedPaletteRows 3 0x56041a810d402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379a074248298654a1257a86998759846a30a318654642131051320, (packedPaletteRows 6 0xf100b8047a103d011e8053202)) [(0x305449a36237978a6159742838a978469a20861754aa72101281630, (packedPaletteRows 4 0x6c20052016440b204)), (0x37970862462a89547158a64024655a340769a518397642131051320, (packedPaletteRows 4 0x9d005500a65011220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8491328a79562a5747280a65768205679384a136785641341051320, (packedPaletteRows 6 0x12810940299401488264113202)) [(0x295106243879483a79678a2a4975875a94607184365641321051320, (packedPaletteRows 5 0xba009a10550226804b220)), (0x8759a63293a0367a4a9182528a75054397861543987644161051320, (packedPaletteRows 3 0x46801e9005408))] [exclude, color 0x1429a2786702a3789613a535a8989a24771924586450341051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298aa38971265271705248a467a505367a893741596566431104320, (packedPaletteRows 7 0x46800b10154809a044482024091202)) [(0x17439632254757807891a365967889a56024a1894656432a1051230, (packedPaletteRows 5 0x3a008c023d011e8049208)), (0x26899874710356a1a9052674a59805836a94a371698563421104320, (packedPaletteRows 3 0x3e101a8115202))] [exclude, exclude, exclude, exclude, color 0x5473909a82561a39076878a63965827a486174256423141051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x20468a9531a794783468a2091a7942591834a767453781506316520 (packedPaletteRows 3 0x16200f0801404),
    share 0x256a759a942364782130876a58a4677896a43712489480151301250 (packedPaletteRows 3 0x4e101a840b408),
    share 0x257a950a1647431866389712a65984a5639079624a5083102235410 (packedPaletteRows 2 0x27100f402),
    share 0x2478a3585427965425726937925836049a78189743a680161301450 (packedPaletteRows 3 0x56200b0095480),
    share 0x538289a293074760a1954634268572903a58a731582611641502740 (packedPaletteRows 3 0x3e010e9007408),
    share 0x237469a501176835389746a965a884a167907589a42680132452130 (packedPaletteRows 2 0x2b0807408),
    share 0x17a6957303523627a493516a8a983787a426906a417562491104230 (packedPaletteRows 1 0x11804),
    share 0x2a4985034681759466397245a546377859101756928083102273140 (packedPaletteRows 1 0x15a00),
    share 0x38996542765a2374901a478253a45a01698347a5136a71207631920 (packedPaletteRows 1 0x11a00),
    share 0x342a962727938357a91480274a250573849616934a7645161051320 (packedPaletteRows 0 0x0),
    share 0x923865481807a5907954a314873a7450a286a641258563261104230 (packedPaletteRows 3 0x4e80070813804),
    share 0xa937453a788a2170158a6393758a628790541642957562461104230 (packedPaletteRows 2 0x274015804),
    share 0x127468a8509758203a19746549a6759602a881a6975643231051230 (packedPaletteRows 1 0x15840),
    share 0x735656048497a6759238a91649a681497a804521837071202132560 (packedPaletteRows 0 0x0),
    share 0x63658475758aa39164260374a8762307845995a4218071201132560 (packedPaletteRows 0 0x0),
    share 0x476935a872582696354a081a6374240935a783517a9071201143260 (packedPaletteRows 0 0x0),
    share 0x697456a930798540a72398634576861407a528a6754541212082190 (packedPaletteRows 0 0x0),
    share 0x2786340849a65371579403895786528a9746498625a643121051230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3328 : Classical.choose (branch_form_goal 1 4 [140, 832, 3328]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 3328] tree3328 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x65904a84387105173967681954256775a93680365949a2821104320, (packedPaletteRows 4 0x391054482a2107104)) [(0xa038751849a95816397579408425679840365aa4751762321104320, (packedPaletteRows 4 0xac80350822410d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4798731538a569156982607a46a97406419873348655a2125043120, (packedPaletteRows 4 0xaa0444820e2115104)) [(0xa47938135688a0156392a0754796540451967884796562123043120, (packedPaletteRows 4 0xac8056011a4111108)), (0x782053973676489464139a50895347540683a7a85466a2121105290, (packedPaletteRows 4 0x8e0045022a4115110))] [exclude, exclude, exclude, color 0x38174239688739a55403a7627548aa47968a56496501212204130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27991723a16548435898367420a5a89668271554679640134052130, (packedPaletteRows 4 0xac4046041e840f408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3596213782440a487650a6549717a5854096a2a9563962181102870, (packedPaletteRows 4 0x3d001e202b0207804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30782544859932623a71946087a5869460385786935562171104320, (packedPaletteRows 6 0x2b4015880ac0255022a5015204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x365841747328259a80a8356917a94392078a6445a97562161104230, (packedPaletteRows 5 0x158109c023502024211208)) [(0x304a597489228759381374a56768a997245a80a6859562131104230, (packedPaletteRows 2 0x2b400d408)), (0x305847648a2a297937936158a69a879247a68085974562131104230, (packedPaletteRows 2 0x2a9015208))] [color 0x394795a568279a67610483a9839658246578a7255602131104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3219786a6815a0834170256937a948a67904687a294645132052130 (packedPaletteRows 2 0x2b1009408),
    share 0x435987653878a97953aa20814564566a73428924967062101124350 (packedPaletteRows 1 0x13420),
    share 0x203549237548697a218145a73a9785948a725076a29568131104230 (packedPaletteRows 0 0x0),
    share 0x18346727a428039180576391a457a692604a78a8564563291104230 (packedPaletteRows 4 0xac404e0122a011408),
    share 0x5731391a68a994871472a0853859260286a75995876642144052130 (packedPaletteRows 1 0xf408),
    share 0x29934a3652487a38a27874013697689347895aa2795560151104230 (packedPaletteRows 1 0x15900),
    share 0x347659a82348094583a0593164756367804a926975a9a2121106830 (packedPaletteRows 0 0x0),
    share 0x3295694473887aa671914265875a898490563786759560131104320 (packedPaletteRows 0 0x0),
    share 0x3a520839670504625875361944679a692a58704978a7412138a3210 (packedPaletteRows 0 0x0),
    share 0x2a4903481589a751257269048958a68193706a6a873643124053120 (packedPaletteRows 1 0xf810),
    share 0x25739972483539a16810643a54893604685927456a956a121104230 (packedPaletteRows 0 0x0),
    share 0x64a338a4719576956730931284a89543076845841a77a1202251630 (packedPaletteRows 0 0x0),
    share 0x0765721864298a368959067544a7565429307851893981241301260 (packedPaletteRows 0 0x0),
    share 0x59847283aa483174508a96752465a767035984769439512122061a0 (packedPaletteRows 0 0x0),
    share 0x0983a4827a53382957534198667a49946582704956a562161104230 (packedPaletteRows 0 0x0),
    share 0x93482658a7028751331a75496a68757456982049678562131104230 (packedPaletteRows 0 0x0),
    share 0x76839586270a359270a4579814786362a045838a536951211306270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [140, 832, 4162]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4162] tree4162 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3056796835728a41a375469a21843989a7532076953911241206740 (packedPaletteRows 2 0x28815404),
    share 0x172896359797064a918645a8017465387452a3452898a0231142360 (packedPaletteRows 4 0x5c40360416820f402),
    share 0x1a7958546363073189aa568274658237a95449a7281780211204360 (packedPaletteRows 3 0x36102a8813402),
    share 0x357859794261a52a802691a83873843a605741386959a1241037420 (packedPaletteRows 2 0x1b0815440),
    share 0x142768a703a285934596a108298678350964916a857643241051320 (packedPaletteRows 3 0x2e042a8809402),
    share 0x3961788607725a4386504a512977a35a6498233a968951201231670 (packedPaletteRows 2 0x231015804),
    share 0x23a49851a748533795695187024456713986693287a760102241350 (packedPaletteRows 2 0x2b4011840),
    share 0x792385346712759a62814a2652a86a48703983519a7560491104320 (packedPaletteRows 1 0x15804),
    share 0x3a698775828209a530127645965a5690a783458963a971211306820 (packedPaletteRows 0 0x0),
    share 0x152a9a734582978366287590129a0764895a8937a14563461104320 (packedPaletteRows 1 0x15a00),
    share 0x1485a78797345961a462a9518645325986706a25987790201162340 (packedPaletteRows 1 0x7804),
    share 0x6823920a1447395a8679657a3844657a869089576a2741312052130 (packedPaletteRows 0 0x0),
    share 0x59436784696a309a843820a45465052a3869315a296a81211052340 (packedPaletteRows 0 0x0),
    share 0x5479806a7820382940396a2513a887a0695446319a8951241136720 (packedPaletteRows 0 0x0),
    share 0x06897585937a79a46352469084654210865a5a23487641213302190 (packedPaletteRows 0 0x0),
    share 0x048a758969234623a5210964856887946053378145a961271301720 (packedPaletteRows 0 0x0),
    share 0x85a56703743242a39098265a749553a798643947861981201641320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [140, 832, 4360]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4360] tree4360 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [3328, 4162, 4360])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 3328])).mp certify3328 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4360])).mp certify4360 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H4 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H4 := E19OutsideMaskedGroups0.checked
