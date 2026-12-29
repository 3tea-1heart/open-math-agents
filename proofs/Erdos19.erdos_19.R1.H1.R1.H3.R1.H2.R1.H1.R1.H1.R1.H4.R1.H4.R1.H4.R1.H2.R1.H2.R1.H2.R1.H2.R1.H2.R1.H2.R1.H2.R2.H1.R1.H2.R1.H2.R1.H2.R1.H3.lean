import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [2128, 5124, 5184, 6656])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [2192, 4610, 4624])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [3088, 4164, 4256])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 832] [3136, 4144, 4616, 6160])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2128, 2192, 3088, 3136, 4144, 4164, 4256, 4610, 4616, 4624, 5124, 5184, 6160, 6656])).mpr
  intro m hm ht
  have hparts : ([2128, 2192, 3088, 3136, 4144, 4164, 4256, 4610, 4616, 4624, 5124, 5184, 6160, 6656] : List Nat).all (fun m => ([2128, 5124, 5184, 6656] ++ [2192, 4610, 4624] ++ [3088, 4164, 4256] ++ [3136, 4144, 4616, 6160]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2128, 5124, 5184, 6656])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2192, 4610, 4624])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [3088, 4164, 4256])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [3136, 4144, 4616, 6160])).mp h4 m h4m ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2128_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a5012587033698789756494a6527685a63579a2b623141102340, (packedPaletteRows 13 0x15c00aa8055202a84072200908048106241310818813c121a0851012)) [(0x94818a295b7b1793058764a294837508973b18926b42131052340, (packedPaletteRows 10 0x128815208b89004442e140109058242c10ae0617024)), (0xb64312209765a16841a8377b2a40578468345719a653201843520, (packedPaletteRows 10 0x26880d4086a011c821e21130c028504c12260881014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42a8353076b1a48602a75a8b655908646724b7b157312402130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x287a5625083b81406a9724968a9a0358365747a134121406320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4725143658ba21799046a8b6823897ab565987130613204354120, (packedPaletteRows 13 0xf440aa103d041e8105280a9105c822a2413110b8841c2816090d042)) [(0x48a514627582678939470a9a823b0915657163980613204354120, (packedPaletteRows 15 0x56800a8411404694054812a4043120988434301e090f04438185c092e028b012)), (0x4535b69729373621a829b4879166b479014876b50623105145320, (packedPaletteRows 13 0xb500aa0854840e4057120a88844422a121308228243c0c1a0295012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x74a81610634389523a8068549527a29546769475a513201721380,
    color 0x9a31849264a56068753568747296a749131579428402135012360,
    color 0x93a86250473548694542a8976841a0576a9271357513102162340,
    color 0x637a8840963584a76806757529629574842957139513201123460,
    color 0xa2875513962479316a40398587a35056847a47521762101942630,
    color 0x45395790642a918a63627584861a27690a1387692732145015340,
    color 0xa71495a6893803287495607145606175a2379a588513422016340,
    color 0x9a4476558329a538a9019247371467058466a9588a11302271530,
    color 0x45325366a7729149a886956987381a0379718253a702145016240,
    color 0x2794a02568630834a52896345675178908a953279813412075140,
    color 0x48a193473497538621068a965a75068476287145a801322751430,
    color 0x47335506819428a7395640a269278a18049293a82712165045360,
    color 0x81427a96254683718a05697498a734098a8963726952131042350,
    color 0x84772a352a5971857904866398405684796854a3a923101163520,
    color 0x1244793902a766958a35416852405684793817565a73201183920,
    color 0x249661842305aa74863095725a748760458375649713121803620,
    color 0x6984a43a285708165705786443a986a292a579637513125013280,
    color 0x38469605175732a8197045265a269387a43576a8a712104284310,
    color 0x92a76853624387193a074587a49056748198a762a532151402630,
    color 0xa08272397a596364269815417386584709a548178711302452a30,
    color 0x4635186790a517a2259083a91723a8764743598a8702165234610,
    color 0x9a8745582929a38a21642809a763506587a473657511304364120,
    color 0x34657846a2a28137a997063826849976489417625702131104a30,
    color 0x79564585092379738aa6894546568741034176820413102216350,
    color 0x7695a0398a5248329745066a349056748291756a4a12381761230,
    color 0x7621355906648563a238744987a08a1798a924719314502712650,
    color 0x488939a6537731522a410996a85075846647a9255112301246730,
    color 0x3574946a63716954286a578a2654739a0a2519435702101132460,
    color 0xa264873947a79182248905365a905784698a75635813121063720,
    color 0x54752734809a196706a9843864a9a0657698a5434613212203510,
    color 0x69732a48a739261705a493485a65078461a985278732101165230,
    color 0x34658507a49795244397a198a465718a02a893160613202213540]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2308 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 2308]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 2308] treecertify2128_2308 (by decide +kernel)

private def treecertify2128_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4761549b3a423987a87206b65928b67495947a630623101135420, (packedPaletteRows 16 0x7a042d009a5005220a9080c482a221710818814c301610470488822540c2a028b012)) [(0x430157a79a521684605389b586758407a84a93677623121903420, (packedPaletteRows 14 0x1a8207408b9045c420620530c0a85034242609130448821140c16048d014)), (0x48715496374239686082b7b5296ab784956487930623101135420, (packedPaletteRows 14 0x22811540479042c80862417108a8820c40961047048a82254091a028b012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4738598083647869042245766794855341b7ab7123121065320, color 0x32157675ab6834a038576b4385629b9452a86560241a1104230, exclude, exclude],
    shareMany (0x967857464b31739a309482b95620578462841975a832101125730, (packedPaletteRows 8 0x5c4035101a8405402b9044448222109048)) [(0x73192a07645a832949a861576a9067845b2958178612301547230, (packedPaletteRows 14 0xe90154203a045d0092421720298825c408a181708268215409020289012)), (0xb287490aa4b6879239147553926058746175683a9a13201631820, (packedPaletteRows 10 0x13101544049402c421a1409082582454110e0601014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42185a436b7ba96596397b2569045ba35479156013271031420, exclude, exclude, exclude, exclude, exclude, color 0xa7659873468ab1304a54236505874616ab2879b232101142830, exclude, exclude, exclude, exclude, color 0xba4826960381592064a2958b0378651463b9856354121104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x546294108347853267908564a5984896a57a53766913201721340,
    color 0x47363548604925193878963225793a784a6819475702101126430,
    color 0x84759a27654a833a892984076a975057631768950513102612340,
    color 0x45938a32784675459a08569a76806248771649a3a611203213450,
    color 0xa698514438a56726959736013a274203748378940715201123560,
    color 0x83942175789421269390584a6a74856477685a91a502631107230,
    color 0x947a65338a485253a750976165909436871629a48a11202214350,
    color 0xa65529768339a9a68501439743a15706845495688711202241630,
    color 0x4739158617a252a8934a75851a636097869548725702134024310,
    color 0x521a8966a949072a6830743465705789a73825a99814212045160,
    color 0x7328195495627a384870196a3475078469168752a801322461530,
    color 0x62a846987678a593a2342908a5932408367374650315101154620,
    color 0x47386235802a6961325094a81948549a6a1654876702177514230,
    color 0x3548622579480691549370686a501867a1a64872a772133012450,
    color 0x7489978a35620213675a983a859508746197a682a102311625730,
    color 0x425838a79454337507a2846a54730786576352a99a12191102340,
    color 0x6218a338767a59536a084192a4896507846654274712301921530,
    color 0x304462a5965787598426437aa74985a1081a92356712103312840,
    color 0x7a63a449368206938a195227a54506748154786a9102311825630,
    color 0xa05249683472a8121a089546a398450a6972a5145639361104230,
    color 0x4732566550791683389a24a21788a095619548676702134412530,
    color 0x8257964a72a83953a86395022a184304518635740317106416720,
    color 0x7624285a04346831790586746a795576997538a2a513102912340,
    color 0x97a5268409236798a36849756454587103417a820513102214360,
    color 0x793918483525a6a9376402a786406584752a76988a12301421530,
    color 0x973826a854749653239a046953a08437542897515311602a12860,
    color 0x5674a2a43699783260198a39a8705684728915a48112301476230,
    color 0x34915367a247146a290a586a19548079656a48938702183523410,
    color 0x3516542984a6945378520a218959a3084476a839a702177312650,
    color 0x54025369604417987a5436a94789867503768a598613212203140,
    color 0x3a892907145a658372a149689370578465742a689742301162530,
    color 0x9254a406578854a769835136a797a849048193a70613202213450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2564 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 2564]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 2564] treecertify2128_2564 (by decide +kernel)

private def treecertify2128_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x492b5a6ba891396450748284a9b3586b97581a260623101125340, (packedPaletteRows 11 0x5e401a900f40229045c440e208f10258483c208e088f042)) [(0x4a125478b343b78a806391658795b9a47974ab850613202215430, (packedPaletteRows 12 0xaa08350226804320859020c808a240d10828813c301a0911014)), (0x4932b367142ab2135049a7ba679085746857a9617925301145230, (packedPaletteRows 12 0x6a404d08228055220390414409a1411082b8244410aa0491012))] [exclude, exclude, exclude, color 0x8639b3024784627075679b855246982896513a6114203513470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9672338456593670b91871490857461269487a6215302412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59a3b24708372916508b28475064983577b1968a6413261051320, (packedPaletteRows 10 0x2688134109a0444880a4115204388124301e1049042)) [(0x35a70b2494a72812b8799754a86340b5ab98a3746412531051320, (packedPaletteRows 14 0x2300914045a010c8426411310878825c408218090a008481412220883012)), (0x236186905b9872027546459a875a08639a7469385643121104320, (packedPaletteRows 15 0x3e01229017420b91034822a404312018815c282a104f044a8215c0c2e0495012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x5974a417463a35286075842897408253976a89578913201621340,
    color 0x3548953706a8196737329aa6983627a9828a15764702101162530,
    color 0x652a873799a4486a384209415a340758627148650513102612730,
    color 0x53a9a37027654286076828a9186914a7541657836814203513420,
    color 0x387978556081972364037a4239709a8634236149a422141106870,
    color 0xa25617856083a52404837647a9661058989263519871242301540,
    color 0x413a9548673587297240a6a58065139486987543372216701a920,
    color 0x5a2323847389651a058794674598409a536964a24817102162370,
    color 0x81327164328a9523a7945798a4753098698a37616406541051320,
    color 0x86957a1540778402a8693a196973068a42863457a613122403510,
    color 0x371a275a983197406185968a5058946a764583a95614232204310,
    color 0x70645495897375246239082a9745486a39737654a812101136520,
    color 0x374a62456392a14689530751684568a941845a269702177015230,
    color 0x6297434a9503187607968245687640a955869734a213122054310,
    color 0xa5829a4974036928782a9278a063548798147a366413561051320,
    color 0x3875822995037606893464137a91203577a351824a14168072560,
    color 0x354763a66274189509328a2748995a70864849a78712153013520,
    color 0x493157742055a79885a693a654862871468921473702133106250,
    color 0x4922a3a668485a9350968475a091843673a689727815102412350,
    color 0x9381722970aa5796a6826798205684937846a7355643151104320,
    color 0x8369a2097a415650978468749174832a64768253a423105513290,
    color 0xa8465250293352487638298419794357810637540319106716520,
    color 0x354849a7284537167a0584948a76a752916925a36702161109280,
    color 0x73369a862795918aa852076454a08513994735a10514602214360,
    color 0x83474956248187a33279378699756804a6a91475a502151106430,
    color 0x358692a854665720a1934a9810693784576245a89a11702732610,
    color 0xa4198256865a14439578895a72580769a71863523902141702640,
    color 0xa945426a59751805869474a89280934a718796238632101173250,
    color 0x3596a92877431857026a6278314a87093435a1698702145135420,
    color 0x0464539576a29871a791865a79882693532586148613204124370,
    color 0x2397a48905639708126a7a56236580a4741683796412541051320,
    color 0x454a89a7525736368709631987509268198562140613204214530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2688 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 2688]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 2688] treecertify2128_2688 (by decide +kernel)

private def treecertify2128_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x83517a1a65446327938065746a2890367582749595142018213a0,
    color 0x35962560493147a813505487734857a8947896318761202216950,
    color 0x37641640593857879650238a2698aa567a3574269742101123480,
    color 0x875437449839a5268767506589702645829a1683a613201123470,
    color 0xa5653780893654a716849a75972542467802a9437413201123650,
    color 0x9838734657468235191509385a96365474978256a602421107230,
    color 0x3865469940338247365718a9a82a47680759a2460711205215430,
    color 0xa38724739640a9628704198358419705846296756811232a01730,
    color 0x895416354976a673280845481930658472a78651a931202271630,
    color 0x67a308395682092526893a3456747a9805892a479211512076130,
    color 0x579482374192856310849735a940678454671852a961302251630,
    color 0x9478a9042525a5824360a289a76838954a7346753516101176420,
    color 0x3075695483a768a65193870265248934626a39454712107129a80,
    color 0x45a3986897235974a3806512456397a647613a490611702241350,
    color 0x93873a560a458276534398a614705864778921a66811202271530,
    color 0x84945a2673a8436559260465749053678368295a7a12101182340,
    color 0x3946a7782646a5a29420839184951a78964345760611503513720,
    color 0x3068434593a789475a2a470858294a53971862356712107512340,
    color 0x3662430593487a7954957683a8374958054876918711202216430,
    color 0x83521774934a5658320967a87690657489124a655912301481230,
    color 0x6293a7a58673965489a2035a84104687594287614811402512630,
    color 0x3167495a58425738608a9494a87890317a7162934702126316250,
    color 0x648234046993535768592a31a7396765840582468112711072430,
    color 0x94234a81790456572a26a8318565678407839425a813712063410,
    color 0x6715a339a6a9425397240698a7605674846915278712301421530,
    color 0x36504986a9540764268a75981767483a045a3279a712125018460,
    color 0xa542638563a951a740a128348760658477a289566112301742530,
    color 0x32514a64948a865765879286395793640497652a5702101123480,
    color 0x12a984a3765589a64071926784a057846a5167489732301421530,
    color 0x605241568a77296450a931481a99870a43725846a613232405710,
    color 0xa78926831543658a67210993a6706784554927688742301152430,
    color 0x7956341658983a17642709a983249a1682a748650612305524130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3076 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 3076]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 3076] treecertify2128_3076 (by decide +kernel)

private def treecertify2128_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa3614819454328937056847a259052398679875a8916201721340,
    color 0x37a41539884a59623a39486897365187426547914701202261530,
    color 0x379a892645a34358482309a371940568729841760615102172530,
    color 0x60233725685a45897058a679194a8107648167937a11243903420,
    color 0x673a948565729574407186829640542368968593a913201123570,
    color 0x374a6595648237a49a0476a5986483715865237117012122053a0,
    color 0xa37963956082638402417a78597a0431584173594211622507360,
    color 0x3a8554349672891365a20774298067384a9967a44712105165320,
    color 0x3815543395a679826815a47962694a7307a625890741208264310,
    color 0x8649958504757321076479625560248a93786425a712313306810,
    color 0x368415a75a42792958637362a560a4387983657a0742101136420,
    color 0x6587580326447a95a064827392a39a46587456739412101173520,
    color 0x318465597606857a246a79a3198593a1897a84534702126013520,
    color 0x3096954a735a84235984174568167349021379866417202281350,
    color 0x78289756057325840786a693864a0537949123659611242301480,
    color 0x432a56068a4457594783a79859758a36068395727812101132640,
    color 0x49a682a3238587398794523529a73a81960456730511604674120,
    color 0x395a48644031395856a3978a3696598427461a582702121106430,
    color 0x84aa235479a9a7686059725463789541a21879340416102215360,
    color 0x5661749a370a3187a0522539a0387594671538694882121065720,
    color 0x75aa49399a6367286704613870967285147258198512304412a30,
    color 0x356658a984a219935406873a42408963776924380712105435210,
    color 0x356045477a0298a16839a5a691595418670435978712123063420,
    color 0x3651435a7a686497280a43978546379a54576389a702121105620,
    color 0x2a5968410788591a5264974567948a53039725486413132072310,
    color 0x3488a55603817394947229567798034659471368a662121105320,
    color 0x3560487183095a497a8695a1725789a306a47593a712124064210,
    color 0x918675568415a32403787a4833a87456987a1465a502121307620,
    color 0x379856038a841360a3728a3972a607498178a4699742121105430,
    color 0x0a534797498812966a02572546a8650a95698a717612313305820,
    color 0x67552834a82a36a749519a27654936870489a7160613201145320,
    color 0x2751495686a795903618a85410498372535287948613206423710]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3200 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 3200] treecertify2128_3200 (by decide +kernel)

private def treecertify2128_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x5201948327a53972a05674a597669743058835698714281601320,
    color 0x36751874220695683a879249a57489657a3495865602131104320,
    color 0x7461a065837a972351984a8a36446578028a97569513202216730,
    color 0x584336905961795856877281521379a60a9273840614204124350,
    color 0x3205797a268a7965857a4169825480657398a9365614231104320,
    color 0x3525764396848735a730161a68962a5989416a75870124702a430,
    color 0x403a7987645528136872a95468692a34016982a4a923101146350,
    color 0x638a980407654387257096486357510689462748a412312952130,
    color 0x3425765968a578a39a869376514a307258215497a701248021460,
    color 0x67879560a078a6245a87354765a1684304923a860812312342170,
    color 0x3724564a66a8911950879516845893a26826459aa701277025410,
    color 0x253147299a078a930184a6864a3a6950827768496413521051230,
    color 0x392475614306587387694a149686837155173962a702152082340,
    color 0x7136452a84069273a7509154609675a4858947369123211065320,
    color 0x83930a42a2875a3691784a58756874390168739a6421561051320,
    color 0x236a78239068750a489247968839057a6a6894375614121104320,
    color 0x26a1742807aa87938904629a4864809a3674698a5633121104320,
    color 0x7221658a8a3a6957075a4335847a9702894782565643161104230,
    color 0x3269a4011588695749835a4a775a4862068249370751203324610,
    color 0x23716358862a257992764a25779846035976843a5604191104320,
    color 0xa0986428385719154976495277563498094753185623261104320,
    color 0x34576910a253a16a105793a67a467589357624398701242236410,
    color 0x43a179a6853a9762680943945a60264795a945a75623121104230,
    color 0x37442586674192a39305a85a879698247a4517868702131105230,
    color 0xa621789534a479839584064565907382a8a374920426101125360,
    color 0x23a1746290368795028a8796205964837a5489765643151104320,
    color 0xa679297515827606a541829a74398605778413a95634231104320,
    color 0x738683947a36120728599872645a0938615976a45624151104320,
    color 0x203a758596981270298a4295a958a30741748a355634171104320,
    color 0x74568a673945a82308319791a450678452598164a713202251630,
    color 0x719a589605348a4a30963456704263a9868a93418321521041250,
    color 0x083825769a52161a06472475865784039936a7155649231104320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3328 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 3328] treecertify2128_3328 (by decide +kernel)

private def treecertify2128_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x503942183827a947426960a586a8578756403975968461231105320, (packedPaletteRows 7 0x4e8026410f120288454301a0915044)) [(0x72801a4189a254339726056744597a637490a83a5469a1281601320, (packedPaletteRows 7 0x36010a810722038902c3022140b044)), (0x87421361053496858397087644a985639a472527594a91201521380, (packedPaletteRows 5 0xfc007a0414821a408d024))] [exclude, exclude, exclude, exclude, exclude, color 0x4912893026384538a59056745a68752496859286a671301741230, exclude, exclude, exclude, exclude, exclude, color 0x526147194a3669a35076847a6590379a425849759431201521360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4114 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4114] treecertify2128_4114 (by decide +kernel)

private def treecertify2128_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x83a432689207795a68535678412598472a395493a62650106142380, (packedPaletteRows 6 0x27101522049040c421e090f042)) [(0x5326a236980374aa897157864475a64981351a49782870102142360, (packedPaletteRows 7 0x368017200b8803a101d009a44130c0)), (0x347681a57562203a8329248a78a5764973a593a6475560191104320, (packedPaletteRows 6 0x12a00940869100c48062045048))] [exclude, exclude, exclude, color 0x8475916320665794a6a2872a87432748578294359430101152360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4116 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4116] treecertify2128_4116 (by decide +kernel)

private def treecertify2128_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x289675343604972a9250586744351a423769a628143781108193250, (packedPaletteRows 8 0x5c8045101a4115202a8815420a60913042)) [(0x927527433604a92a75805867446a17843269689a153851105193270, (packedPaletteRows 5 0x78802a013480aa1809048)), (0x9822a3854673765356a014298548a14067856a19827a51302914630, (packedPaletteRows 4 0x3884042412104f048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x932434a6809764758156748416971095859a12831a02123853240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4132 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4132] treecertify2128_4132 (by decide +kernel)

private def treecertify2128_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x394a5418283707528a906746a92887605a39754961a561231104320, (packedPaletteRows 7 0x4f002b40134402940244212208d048)) [(0x541943a82935a785a6708567a695086123976937a14861204214350, (packedPaletteRows 6 0xf200950079041420aa088d042)), (0x78a389632594546578a06576157804712968469a813a91203213450, (packedPaletteRows 4 0x3d004c42122045082))] [exclude, exclude, exclude, exclude, color 0x703892155249623747896a54894807a5647396155631261104320, exclude, exclude, exclude, color 0x324781a6532708962a80749685a087a46355671a5641231104320, color 0x32476154532807768984967a825894637965781a5601231104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4144 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4144] treecertify2128_4144 (by decide +kernel)

private def treecertify2128_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a48541228370575269089741694a79760583a7a965561231104320, (packedPaletteRows 7 0x5700270095480aa1044881a4109104)) [(0x3088445a69526827a93a90145726899a453086396a8561271104320, (packedPaletteRows 4 0x3d00144812210d0a0)), (0x205671494a83a5a753994086272a698934a0656957a563121104320, (packedPaletteRows 5 0x58808c02448106240f108))] [color 0x739839a54670517639a07542567058943a64a1395626121104320, exclude, exclude, exclude, color 0x384a5126832672587907517a96807948536765485641231104320, exclude, exclude, exclude, color 0x265319748370992865a827784568a96473545a695603121104320, exclude, color 0x54747a68a576152430786918694893156a49845a0692102213570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4162 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4162] treecertify2128_4162 (by decide +kernel)

private def treecertify2128_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7398a12464236a289a5056784a75896043799a25743455101193280, (packedPaletteRows 8 0x3e003e800e81031201881342802120d082)) [(0x39548a977a32a56271820946584a274635981853497560161104320, (packedPaletteRows 7 0x3e20269013408a8905444222115102)), (0x42a39839a2706471856507684184a77364296417953960125513280, (packedPaletteRows 7 0x46400a8047280390454282a1215082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4164 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4164] treecertify2128_4164 (by decide +kernel)

private def treecertify2128_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4326a19673840aa927507529859a87a04936947568a562131104320, (packedPaletteRows 7 0x46010e804d22089020c48222083102)) [(0x7a4428971359363965890867285a06231a755673a84652104124390, (packedPaletteRows 7 0x5700232015420aa084441061403082)), (0x68a490835392703689472568a4659753a820a172639122411075340, (packedPaletteRows 5 0xb8806c024500aa404b082))] [exclude, color 0x597833618a509127868a745690a69483573154a6a924121405320, exclude, exclude, exclude, color 0x3027a856592731837aa58248a84603a5793417865642161104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4168] treecertify2128_4168 (by decide +kernel)

private def treecertify2128_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2a3563a7842925869570578946984775041a268a243471103163290, (packedPaletteRows 4 0xaa1055042a810b208)) [(0x46836123a02a455987605769482a56257493a8a5482977101182360, (packedPaletteRows 3 0x1e800e4403120)), (0x3097448a73aa892639895036a678538a19607446278561212204130, (packedPaletteRows 2 0x1e4209108))] [exclude, exclude, color 0x405787698a9361298370466a3488246907a941a85632121104230, exclude, color 0x793238256445a61759509674a4576674928a69730412103813250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4226 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4226] treecertify2128_4226 (by decide +kernel)

private def treecertify2128_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x276831724a9945a369757846954739045a1658a3162450102162370, (packedPaletteRows 6 0xb4011220890444812a2403108)) [(0x8a776354359096163980475425679430a57858a17366a2121104320, (packedPaletteRows 6 0x2340119009c0255102a8415408)), (0x64aa43729729838695a57642961a120394785384172750105182360, (packedPaletteRows 5 0x79004a045481164047120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4240 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4240] treecertify2128_4240 (by decide +kernel)

private def treecertify2128_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2a853962a627457850567946394839041628897a423471107183250, (packedPaletteRows 7 0x2e802a8815410aa045501164107104)) [(0x7933514aa46a8767850869467a95025439178297543482128103260, (packedPaletteRows 6 0x27800720809022c44062103102)), (0x528639477a906832aa94567345674a5783907182453891212034160, (packedPaletteRows 4 0x6d005484262113102))] [exclude, exclude, exclude, exclude, color 0xa8530932a096797260978454a18782640a5785a34721153163290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4256 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4256] treecertify2128_4256 (by decide +kernel)

private def treecertify2128_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7a639843375462718508794456a702849a561925a63982101163270, (packedPaletteRows 7 0x57002a841541039041c81222111102)) [(0x836954317a1719a52506794a87692a5306786289543790124483210, (packedPaletteRows 5 0x99002c021d02264095108)), (0x8764a32850396a751058794546a814329a86a291863972107163250, (packedPaletteRows 5 0x79007a012c82124047108))] [exclude, exclude, exclude, color 0x205837347a99261880276479a7864a0391a589765643121104320, color 0x46875372a99367a5201491a6839218a5654326188110744052370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4288 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4288] treecertify2128_4288 (by decide +kernel)

private def treecertify2128_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x32887464a7905661a589a5723794a35643987036574a51121034620, (packedPaletteRows 5 0x5c002a101502224211208)) [(0x367a58929430589173a486a025286486a9035734675741121056320, (packedPaletteRows 3 0x56800b1015208)), (0x4a8092363248972685a5079847534a3542a09675923961161103280, (packedPaletteRows 2 0x2b8015410))] [exclude, exclude, exclude, color 0x309474423595a6a78a0395789536a2790847a8265621181104230, color 0x5a38942805a21a59609874875a9962037859748347311216032a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4354 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4354] treecertify2128_4354 (by decide +kernel)

private def treecertify2128_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x312859778424696915a0578649a64743a08958963a2a62135012370 (packedPaletteRows 4 0x7c400d02068051208)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4356 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4356] treecertify2128_4356 (by decide +kernel)

private def treecertify2128_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6240376953289a15736508974a973274a096a8614327a4151102350, (packedPaletteRows 2 0x271015202)) [(0x418797a5a24a90978530569844188632051736587426521390123a0, (packedPaletteRows 2 0x130083402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4360 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4360] treecertify2128_4360 (by decide +kernel)

private def treecertify2128_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4027a97384298a158a660596a9828796503aa341968562131104320 (packedPaletteRows 6 0xf100980479403c881e410f202)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4368 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4368] treecertify2128_4368 (by decide +kernel)

private def treecertify2128_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3762574a9239853760592748a457620a935859834a6481161102370, (packedPaletteRows 4 0xac4004840a4105202)) [(0x20379593854a766529264a848a7987a36590648a937561121104320, (packedPaletteRows 2 0x2880f280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4384 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4384] treecertify2128_4384 (by decide +kernel)

private def treecertify2128_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa3821792504943768390596748a62763274a587a682465101182390 (packedPaletteRows 1 0x15880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4610 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4610] treecertify2128_4610 (by decide +kernel)

private def treecertify2128_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x623298479044831a63505876487156516789567a892a73102912340 (packedPaletteRows 1 0x5500)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4612 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4612] treecertify2128_4612 (by decide +kernel)

private def treecertify2128_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2364a94950257369a17059764a297a23645818734a2478101182390 (packedPaletteRows 2 0xf8007420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4616 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4616] treecertify2128_4616 (by decide +kernel)

private def treecertify2128_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x239513467a3875a59288a274279a7a04593696a7435560161104320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4624 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4624] treecertify2128_4624 (by decide +kernel)

private def treecertify2128_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3047186428392753a7a6298694788a394670a7896345621a1104320 (packedPaletteRows 1 0x1440)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4640 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4640] treecertify2128_4640 (by decide +kernel)

private def treecertify2128_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9728453395a46831505978484597370428961678a92a42101162350 (packedPaletteRows 1 0xf420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4736 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 4736] treecertify2128_4736 (by decide +kernel)

private def treecertify2128_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x69237829a37a8447a988016233495257a8431963574041506516720 (packedPaletteRows 1 0x5a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5122 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5122] treecertify2128_5122 (by decide +kernel)

private def treecertify2128_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x94251a54307a785298608675476a358462796a84293873101193250 (packedPaletteRows 1 0x5a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5124 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5124] treecertify2128_5124 (by decide +kernel)

private def treecertify2128_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x36a9273640778a5a6894986514569a754130841935a051202214360 (packedPaletteRows 1 0x7a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5128 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5128] treecertify2128_5128 (by decide +kernel)

private def treecertify2128_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x24371a373a5862a26592467498256954703a97a6835560191104320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5136] treecertify2128_5136 (by decide +kernel)

private def treecertify2128_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9875325a7966a8475502946841a50a786931269831a461302312750 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5152 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5152] treecertify2128_5152 (by decide +kernel)

private def treecertify2128_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2867194342a69a378874a524685a7a958360a593786560121104320 (packedPaletteRows 1 0x7880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5184 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5184] treecertify2128_5184 (by decide +kernel)

private def treecertify2128_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x69a57238387435681087694948151402937556947a2472106152380 (packedPaletteRows 1 0x15a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5248 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5248] treecertify2128_5248 (by decide +kernel)

private def treecertify2128_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x270946523987a68198076424958678465039154783a563121104320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5376 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 5376] treecertify2128_5376 (by decide +kernel)

private def treecertify2128_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x033476595875a4472818961a5a65912846a02493687671203123450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6148 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 6148]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 6148] treecertify2128_6148 (by decide +kernel)

private def treecertify2128_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x75a7042639858a269639805346575318907a29538a74a1212073160 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6272 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 6272] treecertify2128_6272 (by decide +kernel)

private def treecertify2128_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5376484019872a369015a674697aa57496836982a54371202254810 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6400 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 6400] treecertify2128_6400 (by decide +kernel)

private def treecertify2128_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa324135680416978a7035919753a8650793a58a9736471262205810 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6656 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 6656] treecertify2128_6656 (by decide +kernel)

private def treecertify2128_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64a3556394682734a7459089816a3508796189a2716071202215340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_7168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2128, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2128, 7168] treecertify2128_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128 : Classical.choose (branch_form_goal 1 4 [140, 832, 2128]) := by
  apply from_cover_form_goal 1 3 [140, 832, 2128] [2308, 2564, 2688, 3076, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 832, 2128] [2308, 2564, 2688, 3076, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 2308])).mp certify2128_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 2564])).mp certify2128_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 2688])).mp certify2128_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 3076])).mp certify2128_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 3200])).mp certify2128_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 3328])).mp certify2128_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4114])).mp certify2128_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4116])).mp certify2128_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4132])).mp certify2128_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4144])).mp certify2128_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4162])).mp certify2128_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4164])).mp certify2128_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4168])).mp certify2128_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4226])).mp certify2128_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4240])).mp certify2128_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4256])).mp certify2128_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4288])).mp certify2128_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4354])).mp certify2128_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4356])).mp certify2128_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4360])).mp certify2128_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4368])).mp certify2128_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4384])).mp certify2128_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4610])).mp certify2128_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4612])).mp certify2128_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4616])).mp certify2128_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4624])).mp certify2128_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4640])).mp certify2128_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 4736])).mp certify2128_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5122])).mp certify2128_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5124])).mp certify2128_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5128])).mp certify2128_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5136])).mp certify2128_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5152])).mp certify2128_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5184])).mp certify2128_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5248])).mp certify2128_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 5376])).mp certify2128_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 6148])).mp certify2128_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 6272])).mp certify2128_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 6400])).mp certify2128_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 6656])).mp certify2128_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2128, 7168])).mp certify2128_7168 ht

private def tree5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x35a92a458278432935a6087543596a6842798147693a41011706250 (packedPaletteRows 0 0x0),
    share 0xa9682354236934567685a90412914834a5824125837a51006812390 (packedPaletteRows 0 0x0),
    share 0x66a5489823a74197a7930a4823756474958684726959810122061a0 (packedPaletteRows 0 0x0),
    share 0x67473509839468a37924658a1a5247738640438a217081201162350 (packedPaletteRows 0 0x0),
    share 0x336265a48492452787213905a26957754a16546a718a81003713420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5124 : Classical.choose (branch_form_goal 1 4 [140, 832, 5124]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 5124] tree5124 (by decide +kernel)

private def tree5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x36a75248a345817393682a7955984775684025981a4a71012402130 (packedPaletteRows 0 0x0),
    share 0x857021346a316a2487850934913aa9348076753a2849a1265075210 (packedPaletteRows 0 0x0),
    share 0x8498a46054a752862a8397151a96935768402967a35761012259410 (packedPaletteRows 0 0x0),
    share 0x4232468075a54739236471836a9485a96320675392a7810811a6540 (packedPaletteRows 0 0x0),
    share 0x654a8327762549a3240619798a7375193a68675194a481024301520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5184 : Classical.choose (branch_form_goal 1 4 [140, 832, 5184]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 5184] tree5184 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 4 [140, 832, 6656]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 6656] tree6656 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2128, 5124, 5184, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 2128])).mp certify2128 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 5124])).mp certify5124 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 5184])).mp certify5184 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 6656])).mp certify6656 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2192_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x574164a8b94b25371678042a9b6093865318a6798a37221091320, (packedPaletteRows 13 0x9a00ba103d022a5009208490224808622150c0a8501c20ae0617024)) [(0x473505b366952178a681b42846784b5609b785431613221043520, (packedPaletteRows 16 0x7a403d041e8093402a9081c8226405511098815c282a0a110446821540c2a0293012))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0xb85a039b7a3a874721849546a139b0249538a49174522015370, exclude, exclude, exclude, exclude, exclude, color 0x47955b6a39a3b21501769b742967486a3b72406113205245310, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa65452833a3750923849268b80b56a5a86b41b8112604412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x5a73141698968783925068542456a0542676a54379132012a1380,
    color 0x5368a4a72429809732859874a9214175a14593a66403166051320,
    color 0x3288a53a95790256a40439a846915a08697286156512143103240,
    color 0x476a7256935137a49505769426a0294783861a948913201142350,
    color 0xa3726729a156441a87854a0659847047852856296411336052130,
    color 0x92a87a76895423128550a3961945a56477659a384802113307210,
    color 0x20778438933863147a5a6279456a6198065987219615402215340,
    color 0x48a579176862437189095223a490567486927584a112331405630,
    color 0x5260887569347795343014a64a965a14085875696a19223301720,
    color 0xa3807795669a74869743054692880a29121384565115213203a70,
    color 0x6258737159476189430965a894750684719357a89401223a63120,
    color 0x6293189624a355a938014a8684a6970864576a29a812301541230,
    color 0x649373954851a2619807652aa8770564858a7243a812103263410,
    color 0x153871a8435709264791482a97674395a46a39876406221051320,
    color 0x4278a93a995481266342051856a057648563a429a873112053710,
    color 0x46865a3087a26a594227389189271915860367540713504413620,
    share 0x9148a94a682b337a69564802685b9564723b45a9ba03112205310 (packedPaletteRows 3 0x3e10068403408),
    color 0x936a75609829a4a628a7486546551847028513790513102241360,
    color 0x173791a840563428394a962a67889375035186476456221051320,
    color 0x52a285a0894733753196a479a28085162463a2586813704412570,
    color 0x4878630a9172a986943507725a805764839a78565a11223693120,
    color 0x8229a34a85a9134a127034299652768145a467350317603756120,
    color 0x69143a5462a37a197285340698a61564776258494802183705210,
    color 0x543825a076273739854957864658a194096a18420613102241350,
    color 0x8764564957908a28960a452498a05764818347599531223103620,
    color 0x8a7565a38467937520a9145293a081563392a6859312704412870,
    color 0x5a4269a838991a75347206179a405674873586a98723112043510,
    color 0x29359240a87732a98617454a839a4758057a48296411366051230,
    color 0x753493869a4819575429061864506574849a6537a623112702310,
    color 0x546521308374798179164aa8496967a288a376250613205245310,
    color 0x04598a72561a75197138463847945982063825799613206243510,
    color 0x754638a24569485150398a6798a094726836a497a613205273410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2308 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 2308]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 2308] treecertify2192_2308 (by decide +kernel)

private def treecertify2192_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a62547018556a1813986737892957a20b856a340613204234510, (packedPaletteRows 15 0x55402a82154089a025d009a500d208b90114409e180f08288225c10a60497012)) [(0x492a5685973b213707a4896a5921076853478a515613204814320, (packedPaletteRows 12 0xac805d08268087402b91034822a2415104b8503c122e0617024)), (0x4061527a15623789879436a927895671a36498a5b613204834120, (packedPaletteRows 11 0x5200282014046904544206204b0c078412c12260891014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25a3027863b9a4781b90754789a76b028b81695a6415321051230, (packedPaletteRows 9 0x118409a1025022a501720238901c42120913024)) [(0x2984ba7035837ab978b365ab18712098a51672a96465126051230, (packedPaletteRows 14 0xe84134083910448092240911048840c411220410c038505c20820a0f014)), (0x43579b865a22476a8723b9b5a18108456a8b43750623107153420, (packedPaletteRows 14 0x26900d4403a044ca02e211510268604c209a09030446821440c060495012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3871349602476580ab482b17a48537518b74664221536501320, color 0x528a4303574a238874979a26936a50376498a64118291051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x67a4239916372858973085648671903846743675a811205541320,
    color 0x7933a418051689251966a7246a45746575263a484502103723910,
    color 0x52a0864a594793859676820393658076561237593913412702140,
    color 0x583076a964274127430856472196980a73169a54a911235508320,
    color 0x73282690175689541a4a5706a4287570489864926411336052130,
    color 0x9870689254546325187085a6467a9a7945364729a612133107280,
    color 0x51739a286a49578659647302a9705674843582a9a922113043510,
    color 0x81a63979404587258634a12674a5067484935716a601223813520,
    color 0x78a0639573546925a440817321679564079745a6a411223301520,
    color 0x5390a61578a4686460485a968524a205927594137311233209160,
    color 0x967154254a13a817a097364879504a79879a36858522163304210,
    color 0x294a955087182673243298618a26346a980376450615701135420,
    color 0x4670895348946a25372074a6916a550983a158797213122801340,
    color 0x6133a254825979a76276430585a0576488765a49a742113093210,
    color 0x8322464871970958a1a54669a58507648a1986577501332492130,
    color 0x9687a530254a735627981489423a4697042a79630713501142650,
    color 0x62831a96749355736a01a4827485a80764559427a512301921630,
    color 0xa3629a05a851478519629473469507648496573a9413102732510,
    color 0x5164a2987274a73856a859a72683079a689a13676401235501320,
    color 0x32475689656133a7a04298679189834674a392750712105542310,
    color 0x3170a6a892053a7895786279125a41390486397a6425146051320,
    color 0x659a8708521a37213440768a3982454978164753891a206316520,
    color 0x840658264732539627a07495178a6901891578434752113308260,
    color 0x3a94765082936a7423895a7165475389068397120611402215340,
    color 0x578014486763a2a5634789a279595a08636a87456413221051320,
    color 0x5724956939837735309864a687108256772568418611204412530,
    color 0x58249a678a99173a7245061457605674886a2359a633112902310,
    color 0xa98983753a4189a564320741a7907564835648797422113062510,
    color 0x284497669a31975874520651a98067548a52647986331120a2310,
    color 0x54465390873a87947a68412614989762031927850613205215340,
    color 0x0489579256191a78381a464a7397528406348a79a613206243510,
    color 0xa2587a4943184719501a63376984972a865948a70613205235410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2564 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 2564]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 2564] treecertify2192_2564 (by decide +kernel)

private def treecertify2192_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x7a943a9581830623579506746281a0359686a8354511227701320,
    color 0xa187386472239053a2829756945183a7478193646405146051320,
    color 0x754a93a28968743576098634a478565078631795361212310a240,
    color 0x6045316a479a53a975765059a4620976872386148713221104350,
    color 0x38a997203156749618548603257487204597584a6411236052130,
    color 0xa167836245506582a705a9834a957016439128a67492143301250,
    color 0x207359339487a95128489a27654a8763064a87918a11502214350,
    color 0x726245984a950539a77406367840567489817562a611332012530,
    color 0x708994675a3562365438a107691a8502986a38294811273201570,
    color 0x52473a47604859a78096139681a608947751943aa811223306420,
    color 0x7a346825a97862794093512451a065847591a6489511203843620,
    color 0x895437a0876252a356082a3446921678a19367453a15103148720,
    color 0x893a43245150646258089a477541908155a89726a962173103240,
    color 0x7386a7289451a95167643508a78058647a6435795812123043210,
    color 0x6a125059479403691870659378a06754842a671987213325a2130,
    color 0x642a780787965536a09214395a8849a759a752485812301142730,
    color 0x52a837604a7953a928087415758a2456879457639811203314620,
    color 0x7094582468a9535768978304a6517749551497366412123301280,
    color 0x759836a989a37286736052194564398573a745280511402214360,
    color 0x675973150490aa291840562a867075648594a6178a31223643120,
    color 0xa2546a804394753657691469a78032678769835a9711205812340,
    color 0x7943547890426715530968426870865476837914a611223503120,
    color 0x6598134a63a09273a809154696a787065484926aa512321801230,
    color 0xa46840052693798a36349207874706548263548a58121137a2610,
    color 0x42893869059048162a7065159a8056748a6348297a32113453210,
    color 0x3457690438469987278056a36525a304998246736712118023410,
    color 0x698348297a65719a45370676a19056748a3658498712123403210,
    color 0x879a294078a542382657499a18218437047319586435166051320,
    color 0x73a98a4648919567562403a195306854745836799523112702810,
    color 0x53425948a4787916908463a678361782a716a9250613205235140,
    color 0x56463087581249a50a139641a82952a84a9357488613206243510,
    color 0xa74184925714678a6053893589a96245a584a3970613207253410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3076 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 3076]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 3076] treecertify2192_3076 (by decide +kernel)

private def treecertify2192_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x398428aa6547781695608467a95064259372973a5a11231042380,
    color 0x34a56458079417493867a5769826312782a836515701205216340,
    color 0x2a739560853a49a343129869a34456780578492a8611702217530,
    color 0x524886990a0646a36078689577a3204953a12754a911231742360,
    color 0x4285714659a973a80a6571a8765370a8654643785613221104320,
    color 0x387554694a7176832580a961294639724a9436874702115025310,
    color 0x39642588527a3769468a327a9560319877a546890712104134520,
    color 0x1247684a83737215a856795268460359795674815603291104320,
    color 0x36469589aa5231471076487a9125473289a45a390781206236510,
    color 0xa508469658736734956867429248715909a184277311233204160,
    color 0x710a49a4993627807625a9876687350a92653a745635112204310,
    color 0x4938a320a64a65878a29545492805864197546737912103153620,
    color 0x315465986a7897a52683047a29657982a6437a594702113023510,
    color 0x38546779196a6958457a31a856503287923645a80711204234610,
    color 0x32846374160975a65984a679515964a8758379464701223053120,
    color 0x32a86a4657a567809534934256592783a57398610714201132640,
    color 0x365597823297a4860962834396a9807431a43765a611405815720,
    color 0x315946a328575a89489a065a379675a2329736456702114403210,
    color 0x366758a09852a7919341a87a25498273045a68370711206236510,
    color 0x3267536898a46a175a489a54714986057a7184635701223403120,
    color 0x9854873a4795676085342169a0167283aa2936515614205312740,
    color 0x3265404977a468197365a31954583701a679a5488701226513420,
    color 0x32665aa79055983486574a75489943a0812348a94712116026350,
    color 0x385a4160719791649547a22a9866237805739a460742105625310,
    color 0x3950696a47584a57a7836224924578a9053679844712113023510,
    color 0x1876a5973052a5166718a24973590467a76a34855643221104320,
    color 0x4986a37520875624506886a2556a387493867a41a512311043720,
    color 0xa560724489185728760415a8783794a65742a5696539112092310,
    color 0x4532058743875927680494175879403656324789a816192062310,
    color 0x535749064812463a9a85716398a0764824721896a612305125430,
    color 0x484895a613a978507941a61520593284a275a3987613207245310,
    color 0x2319046a96572a1687045a948768a0395813a5499a47251081320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 3136] treecertify2192_3136 (by decide +kernel)

private def treecertify2192_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x6989234a436957238078547a4920583479636a58a811201571320,
    color 0x36a484052539743988147697624697a8215837695701201261340,
    color 0xa93727068931a498468a526497a4758605816a470611302247130,
    color 0x52099436315775690786698548a6470357831594a614221108320,
    color 0x84269721568a357959a6083842702598417784a26411336052130,
    color 0x3174829364a96578586074a52685783a963a47524702114052310,
    color 0x3675510a645871a9498316897a456972093426a70721203243510,
    color 0x4218890a5436a3581674754a839804675a6915785a03221761320,
    color 0x6834956520721754490286748690165349739465a517312203180,
    color 0x63098652597a45a48902956a44a01689558a24167811332206130,
    color 0x3564805682a846471a3973a9205692a38a4368959711204235610,
    color 0x894a08557a36135a26780414968a4360985526497532112042310,
    color 0x35a4475659a8364920857a9678168347974298360712102162350,
    color 0x3684402765a2854957392697895468170a3967480712103153420,
    color 0x7431538a85782a5676042a589038496756173a489516221041320,
    color 0xa29405a35988671678044a5678673049574813a96753221041320,
    color 0x677a508238734a620125688954a45a68179576439812403315720,
    color 0x3168978249aa57424059765a968537698782a6536702114403210,
    color 0x3a674636542874595073925480435916819865749722107183620,
    color 0x8564394a9269872a670427a6803489765639a7487411231081320,
    color 0x467580935a4476078465214877a862139a2367819613205512340,
    color 0x3268a4593a3569568a047514814037a8998a34616701226451320,
    color 0x374a9a605636893524389745a988695041a268a55712112042630,
    color 0x3a51473748563479249a688964a67831596238175702102162340,
    color 0xa7629034968345866985724655481937087915240513102241360,
    color 0x53198a706732548694a7a2574479a083574819566413221051320,
    color 0x326707564a984aa4968359a839583a26083496754712114035210,
    color 0x45208546a713562768041a867376948a56872359a593112072310,
    color 0x5277918a0471a698a045815460a486537a9684726432132052310,
    color 0x524630a95a7829a6745861a8721987350476198a0613204154320,
    color 0x54572086794631891a47a1968647293803a786250612305345210,
    color 0x705a884396235716780425a96389647a5a8173594a91221061320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3328 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 3328] treecertify2192_3328 (by decide +kernel)

private def treecertify2192_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x573a1291849462335286056846a479086345979637a971201851320, (packedPaletteRows 8 0xad0026101e880f420a94054882a4085108)) [(0xa459138158a7936298a3076848762a03649275a3794671201241380, (packedPaletteRows 7 0x27002b008940859404c8216180b0a0)), (0x97a0358246837498163507684689a52634907592736a11211502380, (packedPaletteRows 3 0x2e401e900f408))] [color 0x6a80a1474359217912a076547469a76450859a848932132206310, exclude, color 0x526033848344a99167a076847894a89203592a75a161211502360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4114 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4114] treecertify2192_4114 (by decide +kernel)

private def treecertify2192_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x814372a896a650879635584a24a957974638a359426560112204310, (packedPaletteRows 9 0x7a002c800d0806810728078904c301e140d048)) [(0x98534631478720329176468951a596769458a3759825601a2204310, (packedPaletteRows 7 0x470022810722028903440921043048)), (0x7853a691478a205291364629a1a548469a379348a67560172204310, (packedPaletteRows 7 0x47000f401142039403442261043048))] [color 0x73991a260165474a5192408725a76a72906874266415334052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21787453956a0883167a6925987a134987a62a585640132204310, color 0x279a53186736099248aa6985465538a4668345a24810122501390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4116 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4116] treecertify2192_4116 (by decide +kernel)

private def treecertify2192_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x203871586a4981765a8a462077916a47096545a7328563132204310, (packedPaletteRows 7 0x4e1022410910298603420a60a13042)) [(0x2783147a698953764850192a75463140758682a9465a61302512830, (packedPaletteRows 6 0xb40138407a043d00922213048)), (0x29836a140a96734685775291a5743840765882a7194491302182630, (packedPaletteRows 6 0xb2013408590454421a180d042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4132 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4132] treecertify2192_4132 (by decide +kernel)

private def treecertify2192_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9a105249379632a6a3408657825446538097836a5945a1211408320, (packedPaletteRows 7 0x55022a808f2087884343022104d048)) [(0x46a37a8953a2584423706578294a037469589187634711211506320, (packedPaletteRows 7 0x37001a8101204a8825440961041044)), (0x629a40a44303167563a07858756453a870467831694971221158320, (packedPaletteRows 4 0x5c0215022a4115202))] [color 0x536427820179a27a185940a48959183045a953466412366053120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9387a59a512952370876245677463809587915344661241108320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4144 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4144] treecertify2192_4144 (by decide +kernel)

private def treecertify2192_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3140762a7855369738a896402a54984809376568537562112204310, (packedPaletteRows 5 0x34201a0454821a21130a0)) [(0x396780714315798a567589a63a5428214a809726984641236052130, (packedPaletteRows 6 0x278013408790414810222090a0)), (0x413688567a4a0998123079a65a4798395047689a784562132204310, (packedPaletteRows 5 0x35001a0434a01a410f0a0))] [exclude, color 0x50489284563a7135a897a60271458a90568639a46832112204310, exclude, exclude, color 0x238a79446941aa58726804658a90a947865726399615132052310, exclude, exclude, color 0x98a14290265477381a608435786261a705974a826451334052130, color 0x314542973670a5a908476297a6868a039756784a5682112204310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4162 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4162] treecertify2192_4162 (by decide +kernel)

private def treecertify2192_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9a5843a967383571a28209465167893456984865927560112204310, (packedPaletteRows 8 0xaa4055042a811540238901c409a1409082)) [(0x935841876a721576a28209465a81977456984965387560132204310, (packedPaletteRows 5 0x7c003a100c482a2109082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4164 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4164] treecertify2192_4164 (by decide +kernel)

private def treecertify2192_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4570296a89490578543a698724656a3874103271a8428113210a350, (packedPaletteRows 7 0x2f0016821521098904c4126204f0a0)) [(0x90a3857376459827a95a5046845664891a374278a39821122104350, (packedPaletteRows 6 0xf400d8040a021ca01a4095110)), (0xa869357337490875a962a045845604961a374278a39621122104350, (packedPaletteRows 4 0x8e002e40228093280))] [color 0x6320857456497a6584904287a9685721096879537921133102540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4168] treecertify2192_4168 (by decide +kernel)

private def treecertify2192_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa893114a94067325a3717644287a730498656395a48570221681320, (packedPaletteRows 6 0x2380158048a100c40a6140d082)) [(0xa34731986a915882637784a29576480a6359964a371560221104320, (packedPaletteRows 3 0x3e801e4083120)), (0xa34732896782a381659694215a78470569389843567560112204310, (packedPaletteRows 4 0xac8056011e4405102))] [exclude, exclude, exclude, color 0x716232450aa56a391826744a159980765695a4388530182792310, color 0x9833867469a13521a7a498456a457893629a38576210122054310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4176 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4176] treecertify2192_4176 (by decide +kernel)

private def treecertify2192_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x48308572566a073751494265a1a9487294816067943a92133102750, (packedPaletteRows 5 0xb9006c20450822820b108)) [(0x97208438563597a65745042631a9546742901817689842113302750, (packedPaletteRows 3 0x36012a4415120)), (0x4620857a5693473956470236aa79251a849075174a9852113302460, (packedPaletteRows 4 0x6e004e101a8115208))] [color 0x9374839578406185640638925a6716207954915762a2123103480, exclude, color 0x5a738935601478251404a92974664805971698534671223103520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4226 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4226] treecertify2192_4226 (by decide +kernel)

private def treecertify2192_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x98614a74565307a9562034847819051768493958467782123301520, (packedPaletteRows 6 0x272003202a88854422a2095102)) [(0xa960487456210775973865a587a9481956203a12489631233204170, (packedPaletteRows 4 0x9e0056802b0815804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4256 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4256] treecertify2192_4256 (by decide +kernel)

private def treecertify2192_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x598720324a9517563268704a145767394a853a687494a8112092310, (packedPaletteRows 6 0x1b00934209a041c80aa2101104)) [(0x3a9549a238587165926780414a69067943858523a79486112072310, (packedPaletteRows 6 0xf4015420aa085501164101104)), (0x39756254a483a139762785415976798a3460462a3798a0112062310, (packedPaletteRows 4 0x2c802c8816408b202))] [color 0x843125709495a896627854715a89a546730837690923102642310, exclude, exclude, exclude, color 0x25309747481a56627804891563608947548265797519132602310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4288 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4288] treecertify2192_4288 (by decide +kernel)

private def treecertify2192_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x387a65a063214549268507891928376a54987335764791201143620, (packedPaletteRows 5 0x11c00a94054882a4213208)) [(0x5784920940a65361357267804195a70a36798528a49843112a62310, (packedPaletteRows 4 0x7e001484124109204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4354 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4354] treecertify2192_4354 (by decide +kernel)

private def treecertify2192_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x509942845786391a673a70429715a476a04824398a56a3112205310, (packedPaletteRows 2 0x230813208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4356 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4356] treecertify2192_4356 (by decide +kernel)

private def treecertify2192_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa69962a70a54384837625867a456837451903278594051102142360 (packedPaletteRows 4 0xac204601265005210)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4360 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4360] treecertify2192_4360 (by decide +kernel)

private def treecertify2192_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x932654985443877185367041a9750743869557239a8a82112062310, (packedPaletteRows 5 0xda009c2034881a410d202)) [(0x47aa1758399325682376704298a40643879531496a8591261041320, (packedPaletteRows 5 0xf4087a0154a02a4415204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4368 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4368] treecertify2192_4368 (by decide +kernel)

private def treecertify2192_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x81295340943675a3726780468a747a38096545628a9a45112062310, (packedPaletteRows 6 0x2740118407c020d020a4213208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4384 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4384] treecertify2192_4384 (by decide +kernel)

private def treecertify2192_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x20941a748a85396182596042a7a951a8473095596a8563162204310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4610 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4610] treecertify2192_4610 (by decide +kernel)

private def treecertify2192_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x21a7837498695393a57045a28a694740986778425a9563112204310 (packedPaletteRows 3 0x4640068403408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4612 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4612] treecertify2192_4612 (by decide +kernel)

private def treecertify2192_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6284391a73039896a7540856246585a0473953984a77a1122504310, (packedPaletteRows 3 0x17001b0085402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4616 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4616] treecertify2192_4616 (by decide +kernel)

private def treecertify2192_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa347791695230a87123849515a8745a93867963a852560162204310 (packedPaletteRows 1 0x5840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4624 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4624] treecertify2192_4624 (by decide +kernel)

private def treecertify2192_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x20733956a58a1787394a20546719a5904367739a426561162204310 (packedPaletteRows 1 0x11840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4640 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4640] treecertify2192_4640 (by decide +kernel)

private def treecertify2192_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x83534a2959a7619352687041756406849375746538994a112082310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4736 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 4736] treecertify2192_4736 (by decide +kernel)

private def treecertify2192_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x477239490823846592aa217585a68181956a4045763051603317420 (packedPaletteRows 1 0x11804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5122 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5122] treecertify2192_5122 (by decide +kernel)

private def treecertify2192_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x271479a4988a1696513056297a49575a6084687452a563132204310 (packedPaletteRows 1 0x11840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5124 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5124] treecertify2192_5124 (by decide +kernel)

private def treecertify2192_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7683385a064297635799a7264465547913a02419385051102241360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5128 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5128] treecertify2192_5128 (by decide +kernel)

private def treecertify2192_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6841843075536a259a86704a2758394807657a31948971221061320 (packedPaletteRows 1 0xb840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5136 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5136] treecertify2192_5136 (by decide +kernel)

private def treecertify2192_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x466992a5483856547702593a81670593746823489a68a1102732410 (packedPaletteRows 1 0x7840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5152 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5152] treecertify2192_5152 (by decide +kernel)

private def treecertify2192_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8749025948607159628765416a895a9634806234579a53112072310 (packedPaletteRows 1 0x9a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5184 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5184] treecertify2192_5184 (by decide +kernel)

private def treecertify2192_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4356092378548173526870417469378946a56425739a59112082310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5248 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5248] treecertify2192_5248 (by decide +kernel)

private def treecertify2192_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8557209469a89615327680474a91463907a53827a49a41132062310 (packedPaletteRows 2 0x234011804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5376 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 5376] treecertify2192_5376 (by decide +kernel)

private def treecertify2192_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27a506996064a778935314506841a90675484571a895a1223341720 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6148 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 6148]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 6148] treecertify2192_6148 (by decide +kernel)

private def treecertify2192_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x73366519815a8a495407391a68242495a678549862a071203243510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6208 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 6208] treecertify2192_6208 (by decide +kernel)

private def treecertify2192_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x63754a019415596a838a7614a92726549a708735924071203263510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6400 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 6400] treecertify2192_6400 (by decide +kernel)

private def treecertify2192_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5375690a261868397874a31a481934a9275049785a6071206234510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6656 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 6656] treecertify2192_6656 (by decide +kernel)

private def treecertify2192_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x369367052458a378164a7194715905a92348894a375571206246310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_7168 : Classical.choose (branch_form_goal 1 3 [140, 832, 2192, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 832, 2192, 7168] treecertify2192_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192 : Classical.choose (branch_form_goal 1 4 [140, 832, 2192]) := by
  apply from_cover_form_goal 1 3 [140, 832, 2192] [2308, 2564, 3076, 3136, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 832, 2192] [2308, 2564, 3076, 3136, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4736, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 2308])).mp certify2192_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 2564])).mp certify2192_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 3076])).mp certify2192_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 3136])).mp certify2192_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 3328])).mp certify2192_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4114])).mp certify2192_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4116])).mp certify2192_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4132])).mp certify2192_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4144])).mp certify2192_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4162])).mp certify2192_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4164])).mp certify2192_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4168])).mp certify2192_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4176])).mp certify2192_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4226])).mp certify2192_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4256])).mp certify2192_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4288])).mp certify2192_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4354])).mp certify2192_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4356])).mp certify2192_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4360])).mp certify2192_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4368])).mp certify2192_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4384])).mp certify2192_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4610])).mp certify2192_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4612])).mp certify2192_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4616])).mp certify2192_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4624])).mp certify2192_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4640])).mp certify2192_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 4736])).mp certify2192_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5122])).mp certify2192_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5124])).mp certify2192_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5128])).mp certify2192_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5136])).mp certify2192_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5152])).mp certify2192_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5184])).mp certify2192_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5248])).mp certify2192_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 5376])).mp certify2192_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 6148])).mp certify2192_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 6208])).mp certify2192_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 6400])).mp certify2192_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 6656])).mp certify2192_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 832, 2192, 7168])).mp certify2192_7168 ht

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4272a9a54869833a249781a60259358a64318957643830107617420 (packedPaletteRows 1 0xb880),
    share 0x39862786a4548943a810125a36779a7509436843579971212602410 (packedPaletteRows 1 0x15804),
    share 0x8277a339481376986121947a36a398249a607868a95560421104230 (packedPaletteRows 1 0x15900),
    share 0x3497568625620a7340194875645893587029a38497a9a1211308260 (packedPaletteRows 2 0x1f2007880),
    share 0xa878123478926957a9534a68174a3542695780a4917560261104230 (packedPaletteRows 3 0xe400f1015804),
    share 0x157693398a67796a504835a9134a7598754026a8617562421104230 (packedPaletteRows 2 0x72015840),
    share 0x17894269a3509278386134a75794a8258a794041869643521051230 (packedPaletteRows 1 0x15840),
    share 0x646927593735a8891a60a2384177195408674584a69471202512630 (packedPaletteRows 0 0x0),
    share 0x059629748557493a7862073844183a8374509664a39981212302510 (packedPaletteRows 0 0x0),
    share 0x08a4756273a83962a89671435738a5952486704657a561291104230 (packedPaletteRows 0 0x0),
    share 0x5967823a8a06385490278a5464a7696410957365479971212402180 (packedPaletteRows 0 0x0),
    share 0x0a83794a8463389715624987a4568a6793a15014593951252702180 (packedPaletteRows 0 0x0),
    share 0x47a568a75972325890589143a4683a839a207649387961261301250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [140, 832, 4610]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4610] tree4610 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa21894273843903a654671a52684a75463087973564781021561320 (packedPaletteRows 3 0x4e402b080b804),
    share 0x98517432677a3989a351768022a985439675658a419560421104320 (packedPaletteRows 2 0xf1015840),
    share 0x4193266a3853079728458792a65487a34956197a584a82011406320 (packedPaletteRows 2 0x1b100f804),
    share 0xa29746357853a9734135086985a4870a91544512a79061202412730 (packedPaletteRows 1 0x11804),
    share 0xa5291a43297617385987a027482a0467389589a6714563651104320 (packedPaletteRows 1 0x15804),
    share 0x9877133a02a8375a9568092a582746930587514963a642161051320 (packedPaletteRows 0 0x0),
    share 0x718983270584246792680954596a96750384593467a643121051320 (packedPaletteRows 2 0x2b1015804),
    share 0x82a35a54966317951838340974739a087546a652841791202412530 (packedPaletteRows 0 0x0),
    share 0x9576a826410931875871a347243a543a97628a92746491058602510 (packedPaletteRows 0 0x0),
    share 0xa94724655a808576982943161a3993085746279836a4610123a2510 (packedPaletteRows 0 0x0),
    share 0xa2793452460783a465478122765853682a79785a926681031105340 (packedPaletteRows 0 0x0),
    share 0x9539826464593762a5a17344376276834092241a379971081201850 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [140, 832, 4624]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4624] tree4624 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [2192, 4610, 4624])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 2192])).mp certify2192 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4624])).mp certify4624 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x349a1636854a9837628a650745287607934258a1974842101721360, (packedPaletteRows 7 0x250202809328099102c82160915044)) [(0x50714a12753938463278056748452a36a4905868395a41261901320, (packedPaletteRows 6 0x27080f208790244420a1813048)), (0x3a1296345076a83529766587486a497493a28075194072101421360, (packedPaletteRows 6 0x2720154805a10448222210b024))] [exclude, exclude, exclude, color 0x57a916445283078720786462489029834653196a4832151601370, exclude, color 0x763838a5714938927535706485a67a9406846a955612122041370, exclude, color 0x573616890247835a785694645720497358a3485a9821201146320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x341825a6902a627974686758356a394978327891a54870101541260, (packedPaletteRows 8 0x3d0016400f10158404a202502262405102)) [(0x69321488904472626a9586754a56795a92377415a83580101731260, (packedPaletteRows 7 0x1e80268047220390454420a1409048)), (0x89245a36908a342486277856336a982736951297354760101541280, (packedPaletteRows 9 0xb900aa204d0806404b108188154301a1055042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5679a3436a28294356906785445a9387350912487a39a2111807260, (packedPaletteRows 8 0x7d002e201a880d40809083c822a2211048)) [(0x46892a7983aa284a392078564596376024591245793377101561280, (packedPaletteRows 8 0x6a014482064043102084854142a0915042)), (0xa436187729469038956076854968a47504895219a73842121a01260, (packedPaletteRows 6 0xf40158404a011c8216404b082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7013483928485a3689a650762974365a0978a951764592121761320, (packedPaletteRows 7 0x264012a00144048825440a20911042)) [(0x391449358267a0369740578675a407438956a571964862121a01320, (packedPaletteRows 5 0xb8809a043442161815082)), (0x689542a18343a07938a0758a56940348597656a3924742112205310, (packedPaletteRows 6 0x27400d9006c403610228111402))] [exclude, color 0x754339a162847367896508a497289263793527646202115045310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48798325a9710395a8074aa7458035a4978417595631221104320, exclude, color 0x6733495802492a65a98576a25a537681095673140a12104417320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a58175320aa7886925078693784639342a67591374652101391280, (packedPaletteRows 6 0x1320098809c0255082a810b208)) [(0x2718a3456a35346875905789395a6739048a26261744a8121901250, (packedPaletteRows 7 0x16201a840f404090854482a2213108)), (0x2543174a42650767a590568937389696a0842761a343a8121901250, (packedPaletteRows 6 0x27008b4805a042488124115090))] [exclude, color 0x764295298a850958860437537460a493725736591332111074280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49125326908853874a5056793a398474396838712647a2101641250, (packedPaletteRows 7 0x2e401b1013420aa044d00aa410b108)) [(0x95a2284479840a68492067593869376205a8175a3847a3111305290, (packedPaletteRows 6 0x168115210a90434480a204d0a0)), (0x36a71245a744a98395205768475683803679421a863962101831250, (packedPaletteRows 6 0x17100d420a91054842a4101090))] [color 0x45781609455a69748a605893a6394386427317848720121931250, exclude, exclude, exclude, exclude, color 0x98125734508495984256734679570436862917347602161381250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa462896349760292456057893594258034761782534577111308290, (packedPaletteRows 5 0x15a008c801e202b008d202)) [(0x8713a499234a4645687076893857296830a56291a84563121a01270, (packedPaletteRows 3 0x4842a22130a0)), (0x3568879492a206942a8056793a9525703a681672534a67111305290, (packedPaletteRows 4 0x3c404540125011102))] [color 0x8a264592483071248a0769838a79a703265692545436111309280, color 0xa5694372837a592a81568448928340957862574374031160a6210, exclude, exclude, color 0x349426a9787a4897420695833a880236712376547656101531290, exclude, color 0x649a32a50283178957869481a876395a029658430417104576210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3279a16429580665a9802a787259058647399348756561431104320, (packedPaletteRows 9 0xfa00ac801e202aa005420890454422a2095102)) [(0x68a8142923636a2a9787854573987a0234564516723350151401280, (packedPaletteRows 6 0x27100f8049a4054822a4049082)), (0x1283378723489a9a7566a5165a4745096387a751968560421104320, (packedPaletteRows 6 0xa8405408894044820e2407102))] [exclude, color 0x6a7338224aa5932957848965427094386174a6234950111807250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa734126385283a857420689534a8569502a46721974566101971280, (packedPaletteRows 5 0x15a009c0225020e4107204)) [(0x86174a3574a95352a960879637a6543289604593184932121081270, (packedPaletteRows 4 0x4c802540164401110)), (0x531397a476a9256925805896345a67860923a7671847a2101831250, (packedPaletteRows 4 0x8c021d02124109108))] [color 0x6393978404a6318a65568703a9435521849a85148402126519230, exclude, exclude, color 0x530845a9272037a5679854965a449236810897a38621117409250, exclude, exclude, color 0x735695a9743769a68478538694a2804395623184a605121801270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3515a988264a636a9478673894357243098523a1984970121051260, (packedPaletteRows 7 0x261016840f4045a013c812a210f104)) [(0x58240768a57a4295a2789564375663298047a763984163111043250, (packedPaletteRows 5 0x5a008a1045020a4055102)), (0x37a4185289964a4a79657835936729384056821a5346a0121031270, (packedPaletteRows 2 0x2a4115204))] [exclude, exclude, exclude, color 0xa45865972352497168741637972a4906598a456367201180a8210, exclude, exclude, exclude, color 0x56a09a849832a586465343756327640a8183724a9627111037250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47a3589a3886055670569749673a62a04938129a643392121401250, (packedPaletteRows 8 0x5c8045101e808f402a9080c80962103102)) [(0x7313a588a689539760579644683a267940a862a97439a5121401250, (packedPaletteRows 6 0x1f08058043a020484064055110)), (0x6914375328457aa69058964a47632869403778a1693895121301250, (packedPaletteRows 4 0x2c024d02024215108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x562aa8938770845260679837a436962043753796a24144111309280, (packedPaletteRows 7 0x1680172013804891054482a2215104)) [(0x6418978574a6a35620659848a7352953408752a1873733121901260, (packedPaletteRows 7 0x160112810940209084c48262113102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x243862a3646a897a95206957397a345702436837854841101571290, (packedPaletteRows 4 0x2c202e01128413408)) [(0x5a78722379860a1526805967396a85629053a8865244a3111309270, (packedPaletteRows 2 0x1e440f208)), (0x62a985976275031967a0598635876a83a02957785244a3111308260, (packedPaletteRows 2 0xa8415210))] [color 0x89a7272a9495826584589063a8457503297325a40461101761280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6919a64328840aa853906875435a962403692a41593755121301280, (packedPaletteRows 2 0x1b1011840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89232a5a09392663a5705987458445873a261746253a77101641290, (packedPaletteRows 5 0x118404c024d08128083202)) [(0x83147449a3a368679820897538a9259730469261574765121501280, (packedPaletteRows 4 0xac2016010e8041210)), (0x7289a338a25409a835705968457a456023971964523936111406280, (packedPaletteRows 3 0x3e100a8415220))] [exclude, color 0x563697a3534a8986320876544a97250a92591463a948121701280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a1393762047595867375843685a2504839694518636a0121941270, (packedPaletteRows 6 0x1308058047a4055082a8095402)) [(0x2803769824613a79625a728a5287457890363a74695561451104320, (packedPaletteRows 4 0x9c404510228053280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87a3a837a2650967806958493867465032971957643592111403280, (packedPaletteRows 5 0x9804a9084c822a4095202)) [(0x472a3a5283380925a079654a3956976024381968423866111407250, (packedPaletteRows 5 0xb8809c022d201e810f402)), (0x7318a842a9859657306987496a7329734085a251743536121401260, (packedPaletteRows 2 0x131001210))] [exclude, exclude, exclude, exclude, color 0x94a69283704a31687954175a8a43782508294a635802116639210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5664939a42832525786096873395a678042a9575394a41101871260 (packedPaletteRows 1 0xf804),
    share 0x9635a77680a80212749096573435965903683562a94842111a35270 (packedPaletteRows 2 0x1f1009408),
    share 0x25614a4a7575039376209568463a639084a7a217863378121401250 (packedPaletteRows 2 0xb008b420),
    share 0xa45718347a13658965269872584a68a79034934a675560221104320 (packedPaletteRows 1 0xf900),
    share 0x56aa7948a572063520987549563a297048a61872943368111409250 (packedPaletteRows 4 0x4c4035400a808d402),
    share 0x3827a36965029a82309587445a8328409a761276493a45141601250 (packedPaletteRows 5 0xf9003c023d40228811402),
    share 0x34a518673576a085674019a8397264256809a77a826a81231021530 (packedPaletteRows 1 0x9a00),
    share 0xa28975690a3672764a80567835364a3724591238594458101931260 (packedPaletteRows 1 0x5a00),
    share 0x84aa35748635a05739a0265985469248076a6978324162111024350 (packedPaletteRows 3 0x3e20230813804),
    share 0x10527468978a6226a9a14587a659a3749056459a317563231104320 (packedPaletteRows 0 0x0),
    share 0x918a7843254a679380657943a497729043a824719838a5121301250 (packedPaletteRows 0 0x0),
    share 0x2493a84a85a27952806597357849970263a81279364a66101371250 (packedPaletteRows 2 0xf2011840),
    share 0x243608298763956a7584a02a4785759a043618596a7643121051320 (packedPaletteRows 0 0x0),
    share 0x34596403967465a582757a8241a389793a6068a7213872104213650 (packedPaletteRows 0 0x0),
    share 0x3632a5a749969726304157878a9584a730564657839561281104320 (packedPaletteRows 0 0x0),
    share 0xa4674895135884917639025531a9057a2438368547a972106236410 (packedPaletteRows 0 0x0),
    share 0x4533940115683971aa84726876a976a4938068973a5072102264310 (packedPaletteRows 0 0x0),
    share 0x8916754817032567aa04698694a504a7389543589a1563221104320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3088 : Classical.choose (branch_form_goal 1 4 [140, 832, 3088]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 3088] tree3088 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9836842a67349a36495750a3862a5973715684475295a1012207130, (packedPaletteRows 5 0x59008a8045021a4109108)) [(0x2437a34897685a963755609a83269857715684a4267851012204130, (packedPaletteRows 5 0x15a004a044c482a2207108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95604712248a0619287876915435677894606a75984853231104230, (packedPaletteRows 5 0x15402a91054822a2415108)) [(0x987a33548a61351689760487a42576497a3575964815a2021104320, (packedPaletteRows 6 0x1a8411408a9045480862407102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x879355a8367638a64214075939543a70918aa289416641422105830, (packedPaletteRows 6 0xb020f4087a0104842a404b102)) [(0x408368943571a86535730a692a9473a791849286471251622104830, (packedPaletteRows 4 0x7c08548216220f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9678262039748141a522509a867a43921a479336574781506543120, (packedPaletteRows 4 0x3c403508224407208)) [(0x8452627a4089255a769638a9712763a8a9458035674071301134520, (packedPaletteRows 3 0x25020a5005208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47361258a1492739a85586709a24566a8471a897314971032064350, (packedPaletteRows 3 0x2e041a4405202)) [(0x172463959838a793872a7624051456407569659a418852301164320, (packedPaletteRows 3 0x56041e8055210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x372848a4a367891629710956864a725976349534817562051104320, (packedPaletteRows 2 0x2b1011208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42367287894a65753310a5689a49675a29649584a17561031104230, (packedPaletteRows 4 0x8c4015200a804d202)) [(0xa01384279a4391356265a73849873554187057268a9871602652130, (packedPaletteRows 4 0x2c080520125013208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa69758102a6624973482108795a739a858a96446573841301531620 (packedPaletteRows 0 0x0),
    share 0x203468995787144a923815a4026456986a175673a89a61302215340 (packedPaletteRows 1 0xf480),
    share 0x723a18462781839623540a9714a67595427889764a5563091104230 (packedPaletteRows 2 0x2a8105402),
    share 0x649a947582358935672650a14a58271a237821487a3871064012960 (packedPaletteRows 0 0x0),
    shareMany (0x7a3219448a6529563310a5687654795278a44762a19569031104230, (packedPaletteRows 2 0x2aa015408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x425381605a2a59248977691284aa394298675045673981301731520 (packedPaletteRows 2 0x13100d810),
    share 0x834621667032817593a9a41785254649786057894a6091302254310 (packedPaletteRows 1 0x15810),
    share 0x137834a6974a65a23685013979865779a8562597a18564021104230 (packedPaletteRows 1 0x11a00),
    share 0x975425a0387a966458621945365a34148670462798aa81302312750 (packedPaletteRows 2 0x274005900),
    share 0x257394378963615a9389075a28a9671765841842a56564012204130 (packedPaletteRows 1 0x15a00),
    share 0x8274327989631328631a065899837a5769a46591427564051104230 (packedPaletteRows 2 0x2b4015880),
    share 0x829439108477a267259067593738a66932a82618a344a1501561270 (packedPaletteRows 0 0x0),
    share 0x28548a67935641a78a2380496346576a39576972a45951012032180 (packedPaletteRows 0 0x0),
    share 0x2335a048774176935a20879649768365a9136924a51481802162570 (packedPaletteRows 0 0x0),
    share 0x23651948774a59842820975637a58965397a47a3651381021601420 (packedPaletteRows 0 0x0),
    share 0x349360597652286734278561a6a98773a290741a839a81804214360 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [140, 832, 4164]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4164] tree4164 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3516493795758a48708a15346473a98267403929437961221081250, (packedPaletteRows 6 0x2b4015804aa082d021a4115204)) [(0x3027486648615993a5a7643814357a87a934508a539951221107260, (packedPaletteRows 3 0x5604028815404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89446a8358016723457a096386751a509471a375482793122105460, (packedPaletteRows 4 0x9a204d02268055202)) [(0x20935683688437a474170a5296174574903675624a8985112206310, (packedPaletteRows 3 0x56802a4107202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95a353862704689466279a038465a712095473a9425482113057160, (packedPaletteRows 2 0x224091202)) [(0x471a738524923863a865240794565896704a6a957433a2113065120, (packedPaletteRows 2 0x270811210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x206617935754782358a0637789a1953a80418156492a94122406570 (packedPaletteRows 4 0x3a0234821a4091202),
    share 0x359582768a74692760a1634294395a670348a5a9738982112405710 (packedPaletteRows 1 0x15810),
    share 0x68752493689257a464a03856773654147a59517a432a90112208160 (packedPaletteRows 3 0x47000e8111402),
    share 0x70528a76399487246439025a7456591740866a59428283112605130 (packedPaletteRows 2 0x2b2015402),
    share 0x632497635878a6973148732489158a054169276a495a90122104630 (packedPaletteRows 2 0x172007408),
    share 0x37756486935904495023698a1468a78a50237443527911211208560 (packedPaletteRows 1 0x11804),
    share 0x2a45843387384676971602593513a7695a84958642aa70112205810 (packedPaletteRows 0 0x0),
    share 0x3a85498794013659a94730a8165462417a85a273856581223017290 (packedPaletteRows 1 0xd804),
    share 0x625784a36891755a3946732a49784530169a29654a13a0122104570 (packedPaletteRows 2 0x1f4011900),
    share 0x1945a4536728a8798106543549366a83974283624a7360211209a50 (packedPaletteRows 0 0x0),
    share 0x68915376a7086877420a5394a765025349a68359461391221401870 (packedPaletteRows 1 0x15840),
    share 0x069267245883471a33590a6285879aa65097a758164481213305120 (packedPaletteRows 0 0x0),
    share 0x028554a874674a59182963a463727a36854039a6514961201138520 (packedPaletteRows 0 0x0),
    share 0x058a63446385a575674a8094369778205a433978a41971221103260 (packedPaletteRows 0 0x0),
    share 0x546a836475907350219483a42836893504673a195869812210a1520 (packedPaletteRows 0 0x0),
    share 0x568438796a90a8902157a43423a57984035634a1589951221061820 (packedPaletteRows 0 0x0),
    share 0x586a475673093a5092173844a39685903a76369145a961221701520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [140, 832, 4256]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4256] tree4256 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [3088, 4164, 4256])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 3088])).mp certify3088 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4256])).mp certify4256 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x53839162875a374a29780a4636598704a27985975a8461241105230, (packedPaletteRows 7 0x4e400ea0074080a0234822a0901044)) [(0x38075196a75a42a9485046387748a69452706a6a827461231105230, (packedPaletteRows 6 0x27009140469401448162113044)), (0x583221694256a74a387a85309a76980859a72497862461341105230, (packedPaletteRows 8 0x9c4005010e410120478904c301e140d044))] [color 0xa685248569a70376827104659567474258924a754313133012860, exclude, exclude, exclude, exclude, color 0x8624a75721067358a54a987648725256840a8594a313133042170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a216294a50683691968507469745741085589a243452133082160, (packedPaletteRows 9 0x15a007a803d201e840b402a91054820620530c0)) [(0x79a61985a710683479358027624765269a813a25849684133042170, (packedPaletteRows 9 0xb8802a042ca02a441520828840c4082180b0a0)), (0x584278929a607638a53570469a2965a452873715842971133012860, (packedPaletteRows 7 0x26801a840922049043c42021815048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47278540a89a735769208a5646213865a2933946251531104612780, (packedPaletteRows 8 0x8c804e041e804720298881c20aa0907042)) [(0x37482540a89873765960382a4a2195762a9559a7641691104512780, (packedPaletteRows 6 0x1340059003c4055020a2051048)), (0xa065274367945543a721398a689a61467580981a465591302217430, (packedPaletteRows 5 0x1480890444420a2053042))] [exclude, exclude, color 0x9a03684413878936a742958975a4057867129a682731212604130, exclude, exclude, color 0x895943761332a865a82734386974576807648a592701212056130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa04659823717647a85983a03a9649230486782379a6641125503210, (packedPaletteRows 7 0x56802b008928049012c409e0913044)) [(0x3248073a9719445a8a938075691882a7406578a6254641123053210, (packedPaletteRows 5 0xb40849045430260893042)), (0x32450a3894197867a75390a57a14a29740567a96254641123053210, (packedPaletteRows 5 0x1188089404430221053048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47a725590667456a5a24388149364a57082974360631102382710, exclude, color 0x2a465486717557a39823063691430789492684370751102392510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398447869a5323617016738a574358a870269452649561291104230, (packedPaletteRows 7 0x5601028213408891054812a20850a0)) [(0x3a874936582a273190194835a74a539405278669a47561261104230, (packedPaletteRows 6 0x234015404090844821e210d0a0)), (0x3a84417674a923798089653a1769a89502876485627561231104230, (packedPaletteRows 6 0x270095420aa0204840a2409108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x687792247a6158987a10545a6340598462334a561432101563270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94283187a349163a5a50948378957a45728667a9281560261104230, (packedPaletteRows 8 0x3c803e202a82094084a0114880e210d082)) [(0x186a93424378a5369380916a7794835627844782a95560251104230, (packedPaletteRows 6 0x27201542069043480aa24050a0)), (0x984321468375a567217085a6339a87572684765a489560291104230, (packedPaletteRows 6 0x134013880aa1024820e2105102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x366278857139565927406a9a86554a971791a348a440132012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37541236942795148a62980578a7450896a38976341072101653420, (packedPaletteRows 8 0x3d0056042a820f404590154441a1415090)) [(0x58194a2069276478a320894513a67854369a9751346a42101653720, (packedPaletteRows 6 0xf020f8048a4045008e420f104)), (0x1763853549a342798a20476914560982a73535917a8972601125360, (packedPaletteRows 5 0x11900ac0855041a4409120))] [color 0x98037538654249874628a3015615a014967946856213122705930, exclude, exclude, color 0x9a43281508672a596a39725446a5461978097a480732103543120, exclude, exclude, exclude, exclude, color 0x50379587a96a8745362a845145a83672067213499442101623750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a087952a4766351870a8929762583694075394a576561231104320, (packedPaletteRows 6 0x2a84154088a0214a01a2407082)) [(0x30a74978435625687560a29942657a9850346a41978561231104320, (packedPaletteRows 6 0x231011480a9405488264105120)), (0x3079256947268a615a90482a84754738a09664a9375561231104320, (packedPaletteRows 3 0x3c88222405108))] [exclude, color 0xa73992569273573a81062416a6507a9425243a670714103642510, exclude, color 0x3572a7874966381a5269179618569a758a8562434920133052a10, exclude, exclude, color 0x82a19432857957a61697a36783974906a28a89655640321104230, color 0x947768285966349736254a826452907583782a415410133012760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a6986924708534163852406726574452107897825a941133052160, (packedPaletteRows 6 0xf0211500aa1055022a8091108)) [(0x425a82775468137497692a105a6914084657a3a8954933132062810, (packedPaletteRows 6 0x17401150019102c82222401104)), (0xa8265277a908438163954826776a956541a7909564a931133042180, (packedPaletteRows 4 0x8a0414820a408b120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a547286920893167356074247154a795682628a549391133042810, (packedPaletteRows 8 0x5d003e402a84154086a012c8826240f102)) [(0x482a97554908a3817327469761a5689427503768245591133062810, (packedPaletteRows 6 0xb400d804aa101482262113102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6498372356583562a031794a9187056493787825946891102742510, (packedPaletteRows 5 0x58104a0454820e2107102)) [(0x60a5726a9843365278315943419784a93670924875a531102742610, (packedPaletteRows 3 0x46010a4215208)), (0x7525968a69a07a468340592346570418735a8932457491212038160, (packedPaletteRows 3 0x3e80262113104))] [exclude, exclude, exclude, color 0x8347a4605589a6361478a761479a3564065287390421102832510, color 0x562397629783769a0683542835a034819529a537a741107542160, color 0x297a546046863943a267583568483174087125397a51102832160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a924528973851a0a743516863756458a02914a9678562361104230, (packedPaletteRows 8 0x9d003e0102821540899100484264109108)) [(0x89a2796548156370473a6183a947678420a94271965562351104230, (packedPaletteRows 6 0x2b40119009a100504024215202)), (0x17a38935469672804896a13498a7685240a72a41985563251104230, (packedPaletteRows 5 0x15a007a8005041e8041210))] [color 0x469a9a8543724a52068719728650693548a456738512301136420, exclude, exclude, exclude, color 0x497568249367375208648739aa3217859568219a6810146052140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x326258745108a384987a4906556924964507127a2534a1133062180, (packedPaletteRows 5 0x118109c024d011e500d220)) [(0x2a874635897669a7209543a18943a54a26905775486561321104230, (packedPaletteRows 5 0x11a000a080484224111204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54876a286a076315993542067a928527984a32591487a1133042160, (packedPaletteRows 4 0x5c404e0412810d220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x481582075468a37593972410646526980745569724a739133062810, (packedPaletteRows 4 0x2c024508228043220)) [(0x897428174508a36792579a061a25562a078465892433a4133062810, (packedPaletteRows 4 0x9a02350086500f202)), (0x6754a982690793a8138412a6528549a278602876549a31133042710, (packedPaletteRows 3 0x2e801e840b204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x872752165408538a93490719a6154a95867236a9245a96133072810, (packedPaletteRows 6 0xb40098047a043d00865005208)) [(0x8a4a7634282715726240a186798a05864937793a586569351104320, (packedPaletteRows 4 0xaa100501124109202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53432668a2a356707194583728a996803742291746a811451702650, (packedPaletteRows 5 0x138040a081d020e8049208)) [(0x874745294816a6505638a7998a75a2956084629a781563321104230, (packedPaletteRows 6 0x2b00814107a020484124109202)), (0x9048a683577675224907a16a4925653a40983a69485561231104320, (packedPaletteRows 3 0x4e20229005210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5732730684a9392578406921a419859a67481546573691203514720 (packedPaletteRows 1 0x11810),
    share 0xa5804749a567934183589210712a85749856867524a732133062410 (packedPaletteRows 2 0x2b2013420),
    share 0x398542174508736a925a970617158a62075468a9243a94133062810 (packedPaletteRows 3 0x160416a013404),
    share 0xa964251964088376a341079671957829064a385a246542133072810 (packedPaletteRows 2 0x1f0093402),
    share 0xa4814392677328a21869507875a603a96854694581a563521104320 (packedPaletteRows 4 0x9c402520128101404),
    share 0x4851257908538763a7482696a7952946a710729614593a133042180 (packedPaletteRows 1 0xd408),
    share 0x17a4799543076785a34a08651a653889046a276a819562321104230 (packedPaletteRows 2 0x72011804),
    share 0x8321a86945574a95125947068a5894714863927683a740102632150 (packedPaletteRows 2 0xf400d880),
    share 0x732193937a85a584646a180274565807632961978a5052401621340 (packedPaletteRows 1 0x3900),
    share 0x14792778a3023528950a46169a4884063a79a491578562351104320 (packedPaletteRows 1 0x13900),
    share 0x1892a86495a3718054a97127524898a430564635a98563261104320 (packedPaletteRows 0 0x0),
    share 0x7a82a845169621809a6427584975639450784576981563231104320 (packedPaletteRows 0 0x0),
    share 0x98414287763957a08a95316a43852a76908412a4587566321104230 (packedPaletteRows 1 0x13880),
    share 0x735981460a632a8678492a153a89475678405612947071202451630 (packedPaletteRows 0 0x0),
    share 0x363a648402952918a6429a578a5145a938705179368071206514320 (packedPaletteRows 0 0x0),
    share 0x52396348a08974a487a0692364570715846378923656412120731a0 (packedPaletteRows 0 0x0),
    share 0x736525978154a86430568a7984a5a46897216327a49071203143250 (packedPaletteRows 0 0x0),
    share 0x69142a8406a92371750a9384368a740829568a76514563251104230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3136 : Classical.choose (branch_form_goal 1 4 [140, 832, 3136]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 3136] tree3136 (by decide +kernel)

private def tree4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x536429328a177508a628430697a9460976845a98a47642113053210, (packedPaletteRows 4 0x5d0056202a810f108)) [(0x538490a281a27609a746589747168592754a804769a642113053210, (packedPaletteRows 5 0x7c00ac801d402a9009208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327468919841157694aa357085a769298a7478a3249640123053210, (packedPaletteRows 5 0x7a00aa0424822a4051108)) [(0x3274589198411879a46638705567a42a965475632a9640123053210, (packedPaletteRows 5 0x7a00ac402480a22111102)), (0x325468199871914a57676930a58a47247698738a264640123053210, (packedPaletteRows 5 0x7a00ac4054822a2053082))] [exclude, exclude, exclude, exclude, exclude, color 0x52394761881756896780497a5142479a389432656430126053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x984a77306170a3953985684201563896a5275a42379062114254310, (packedPaletteRows 7 0x27002740115008a0154a012404d082)) [(0x843716a03590716a68727a580687a48235965231489062141523470, (packedPaletteRows 4 0x9d004e4026900d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3085a89a5946753463a2784604672874205a931964a912111302580, (packedPaletteRows 4 0xad0036102aa00f104)) [(0x3017a678963863aa954270984495275426308a58496982111402370, (packedPaletteRows 3 0x568017008d108)), (0x3076472468585635789a925704a93759206a4318a94912111302670, (packedPaletteRows 2 0x230815408))] [exclude, exclude, color 0x35a9623765754886a960293a423768943571a5988102111702560, color 0x40956276a97368573483295485a572849601685a8132111402730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29138834a826a259773604545769756428a9579a628640113053210, (packedPaletteRows 6 0x278015208390144421e2095102)) [(0x371284289a7694598736045a5968856472a992a3648640113053210, (packedPaletteRows 5 0x7a005c022d021e8049108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x207758a39828167982a42a659654929346705839657564131104320, (packedPaletteRows 3 0x56102b008f208)) [(0x304675a29348196597a87a350785939a206584687a9564121104230, (packedPaletteRows 4 0x3d0016202b008d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32549639871821096247834a556897a426797a582466401a3053210, (packedPaletteRows 3 0x550092410f202)) [(0x3274a18984186105796536a745984a2657a87a36259640123053210, (packedPaletteRows 5 0x15a009c405500a65009202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4765a3a0289813697539526a7465950374a83281794a72101142360, (packedPaletteRows 5 0xdc004d00461016500b202)) [(0x592349643867135583a7a95084566a07894287219a6062101172350, (packedPaletteRows 3 0x56010e4087202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3478692758a0192a583a30568954a68209756461479562131104230 (packedPaletteRows 2 0x138009500),
    share 0x32987618176470a47955a4836a835126358953a4287640124503210 (packedPaletteRows 1 0x13c00),
    share 0xa06947358768394a4834289a046532805a76913a265612111502340 (packedPaletteRows 3 0x3e4017100f480),
    share 0x539a03671482046786a7845874a6925847a078526a3642113053210 (packedPaletteRows 0 0x0),
    share 0x3a850477986684067a51546a74935157318a40a3459921222013860 (packedPaletteRows 2 0xf100d840),
    share 0x5889a162731461a27453a086737a592375647963485640128503210 (packedPaletteRows 2 0x274015900),
    share 0x4679023978a83457453596840546685379a231892a7512111062340 (packedPaletteRows 1 0x15900),
    share 0x56277923a1486784934058998a644239876a896a257640115503210 (packedPaletteRows 1 0x15880),
    share 0x53380a17a8149768469570a48197925740a87a93654642123053210 (packedPaletteRows 2 0x2b2013804),
    share 0x513270a679348784398a64079485483506978563972642112052310 (packedPaletteRows 1 0x15880),
    share 0x066771a53428957346a59826048a96705a93325891a9a2131102760 (packedPaletteRows 0 0x0),
    share 0x49073876238a95a9740615872546958460378635479561221104320 (packedPaletteRows 0 0x0),
    share 0x026974a548a96481a81057347591576a3094387695a951222307610 (packedPaletteRows 0 0x0),
    share 0x03859485991a7268346752078246374065986741a89562131104320 (packedPaletteRows 0 0x0),
    share 0x85412a7982a03a236270948649a704378695964751a563151104320 (packedPaletteRows 0 0x0),
    share 0x6a58435a1075934183956784893a7468a390a237614821222706150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4144 : Classical.choose (branch_form_goal 1 4 [140, 832, 4144]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4144] tree4144 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3a7693752656744958a0458a39185a82094367a7982981211402650 (packedPaletteRows 0 0x0),
    share 0x23119a7628a79354a899586410376884762a8695a47640325501230 (packedPaletteRows 1 0x15840),
    share 0x694a374a573169123962618a5465973a52845a84379750201124360 (packedPaletteRows 2 0x232011840),
    share 0x3645a26845720379a019a824684989a065434583967971211308520 (packedPaletteRows 1 0xb900),
    share 0x123689248a97967150748a952a567a09483687536a1563421104320 (packedPaletteRows 1 0x15804),
    share 0x258713964a68941a7078a2416a87a69740858726a59641592052310 (packedPaletteRows 2 0xf0807804),
    share 0x625a7486096389a42a810792656443098a751739584913211405320 (packedPaletteRows 2 0x1f100d804),
    share 0x5858427918a60249a359a67543846576a4203a47682621213307150 (packedPaletteRows 0 0x0),
    share 0x739946385485205a736850a72456029673844138796671211024350 (packedPaletteRows 0 0x0),
    share 0x5757298967834a1820823154934a6408397a31a5476961261405720 (packedPaletteRows 0 0x0),
    share 0x75a0230468295968a4960a572465961540788a75643a41213873120 (packedPaletteRows 0 0x0),
    share 0x0a44637587294893252109847583769850a3361745a981261301620 (packedPaletteRows 0 0x0),
    share 0xa72a563889544679207215968987687540a338617a4931231401a20 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [140, 832, 4616]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 4616] tree4616 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [140, 832, 6160]) :=
  from_hybrid_multiple_tree 1 4 [140, 832, 6160] tree6160 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 832] [3136, 4144, 4616, 6160])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 3136])).mp certify3136 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4144])).mp certify4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 832, 6160])).mp certify6160 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := E19OutsideMaskedGroups0.checked
