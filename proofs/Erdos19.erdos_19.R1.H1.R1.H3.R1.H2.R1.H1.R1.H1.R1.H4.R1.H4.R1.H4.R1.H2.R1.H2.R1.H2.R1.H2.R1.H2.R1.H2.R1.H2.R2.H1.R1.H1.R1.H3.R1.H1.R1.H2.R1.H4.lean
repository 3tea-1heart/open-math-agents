import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2128_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a35564808b946289b8a24149b6716390b9136a526321a5015340, (packedPaletteRows 12 0x5a8055021e808f20408a004302612110827822340c1e048f014)) [(0x4175563037b0a9ba692b83b2a96a41960856492a2632145015430, (packedPaletteRows 15 0x3e80068403408aa020d009e600f21079043c811e404b110888134240e0911042)), (0x419574302ba65ba83780a6a8653861075624a87b5632124014230, (packedPaletteRows 16 0x9d000d0806810340279804c9026421320899024c80ae240f108684144110e0617024))] [color 0x75092a13a784b83705684927566840a7b38a5b8143221601320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x73a9842151406a896870658485497a10497956a32413236701380,
    color 0x7322618964550a274966438a94376a837815a397a305112708560,
    color 0x32445976063683576a75a08351839a1091978524a782124014230,
    color 0x68a47723a94530189a05672568907963836895a49814221104320,
    shareMany (0x45973ba23b60568a746403958b6540347682b8472611212803150, (packedPaletteRows 10 0x17800fa005a403cc01e411320498905c44262113090)) [(0x73ba8049b6905678526a370b576b42608958b3299a11213253170, (packedPaletteRows 10 0xf8009a004c4025402a6009210a9042481222409090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x304892145893a046a7a608744536786397259a839a15212735140,
    color 0x3244565a063730859881975aa69a6892078234a69711217026350,
    color 0x36495893630564717a72a50848269a18369a17865722145012340,
    color 0x3548598662234076a77934a914816798a71254684702135015230,
    color 0x4238559367867a146470937a98416a378951632a3702125015240,
    color 0x45325a786278940a966430751685a07158a165289732143013240,
    color 0x38475780622a36716353908a96891a086652a397a742145015240,
    color 0x423a5963676597078342859a184163a97517a2398702145012340,
    color 0x41375649686490aa02a876276a33587198917524a752124018560,
    color 0x425878276a690a973760945436701a468634958a9813212043170,
    color 0x4136648852097a6a597645089817557931aa37893722134014260,
    color 0x42361648546073938a5a98747935478969587623a702121105240,
    color 0x473639a05826854654a45879a6991708652976a38712123013240,
    color 0x3246735158a089657a96a1967258a976565389174701223103820,
    color 0x3846925657a615371034a8264a77584a9a9734864701223109520,
    color 0x4235876554670a71807a259a258394a8616a38946702131142350,
    color 0x846a291a56958025a8027684732a4485a69457633617191047520,
    color 0x347556816769a4343a2809a79a47298638261975a702125105640,
    color 0x3514847463a936076a0753896585a941661895729722127015430,
    color 0x35644281687305956a73a9245788a967597365a4a701223104620,
    color 0x355479806443702aa893578625a91a84017648526722137019430,
    color 0x26a838954764862a7a25638931a14035941723589a07112507460,
    color 0x3564178626907596740398a154898a47583794524702113253610,
    color 0x34a57567283601689564876349549073a72814938702121134250,
    color 0x14650647739255a882a506491789870143589467a623136014320,
    color 0x2481705336847a76496a856a25995a02778396515613241021340,
    color 0x2448565389307a79947a0676a150a962832879a55613214024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2308 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 2308]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 2308] treecertify2128_2308 (by decide +kernel)

private def treecertify2128_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x945281368296a75a06759417a943a4068a947253ba32115803210, (packedPaletteRows 9 0x14100908144822180d082882444109e0495012)) [(0xb25a9347068591ab4706a53b67460274b9471b238453121103250, (packedPaletteRows 12 0xac804d00aa600b208990154502a2115104a88124241a0493012)), (0x451058a89a830639a6b492b12657926803467a282623154014350, (packedPaletteRows 13 0xb410ba043d01264803202b8841c20a6090f0449821540c1e048f014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4735a1129a40956657aa19b7649873827365956032145023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x412a68533b40797b095764b691574965b6573b925623112042310, (packedPaletteRows 14 0x231011480a9805c822a2815120a88854422a209510288600424221041014)) [(0x47b67358a90348a2048a6756a4190876523657811613212205340, (packedPaletteRows 13 0xb408b9805c902e420b208b90134502620950c0a8225410a60493014))] [color 0x84b2a07158079798570649781b309a58a9b83a9131232251370, exclude, exclude, color 0x4279157106958baa8406847134076987a293ba8135232064310, exclude, exclude, color 0x4287935606b7982037a469b6ab847967238abb6113212a03810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x354679124569a03727607584895a60348562a895a611232801370,
    color 0x3a704518293567089865420a72a940397841a6371662151972350,
    color 0xa9302764862608578a7593045169440983a189264912153713250,
    color 0x74a1387a05165809916497a86529367a0825463a5622134024310,
    color 0x64337429071580659187639a285649a876067a85a811223053120,
    color 0x59436354268a89316742a098731a518378792a63a702154014650,
    color 0x36a9487a7510756289530197986043856a5623488611242203470,
    color 0x38461527630948a479509a73958377a65846a438a722151102690,
    color 0x42338569616870317aa84279a15957a86a4638255702154024310,
    color 0x46581349619a8a87724a36937625703982a357693702154024510,
    color 0x4685a23075a789384571a089294753a8074376459619221041320,
    color 0x41837a49a2508672486903478719459a8739562aa902153613240,
    color 0x3048563569480721299564a73a5678a307a51892a722141106840,
    color 0x32415385618a5709769678a571678945a469a8236702143023410,
    color 0x90a548a68772094443869536458257a608962357a513121103240,
    color 0x324953716a9a8716458a02875125893a7a6485796702134024310,
    color 0x52a143597604968a59670834386a5802719971257943124103260,
    color 0x4751364a62093243a95807344a890578a23789568762151106240,
    color 0x47539289a40695863a9708586141a0756815473aa823112062390,
    color 0x82a3748463098a710695747846a192768957a1236553125103240,
    color 0x4135726a60487752345908987a5896a17a2135965702193613240,
    color 0x4550264a73823a99786829042a87539105a736457a16114056320,
    color 0x9867a2484aa796559106857425a94806914736824732131102350,
    color 0x5606975a757a839398407286645841059284a3659a13112204370,
    color 0x4537325863960451a689a7547a2678a93a8617322702141108640,
    color 0x35a14857630493a756409a8169269a5389a365824722114026310,
    color 0x3571425a6863967a430852248675a748686492a79702131105a30,
    color 0x455236766204aa1978309639a8713597a971a3848702184413260,
    color 0x347511684208991763597829865854760a7935625702143623410,
    color 0x756542a943807167945608a87360a892781296a33623145015240,
    color 0x342588594760a7a391a408a8965069827621a3955613241021340,
    color 0x8243745730618a9606a598745a9958a7468493575613212204310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2564 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 2564]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 2564] treecertify2128_2564 (by decide +kernel)

private def treecertify2128_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4b95135608b7a74320847b89ab6a0859662798351632112502340, (packedPaletteRows 13 0x9880ba403d082e80532409908348096240b108a88234409e0495014)) [(0x42938a597b698b740647b8148656b5019851b7325632132012340, (packedPaletteRows 13 0x9880aa400d021e4813208990104442a1801090a8413c121e088d024)), (0x4301aa562b793b9670ab43984766b40a984927a65623121104230, (packedPaletteRows 12 0xac403d040e810d20489010c4806205108288213c0c1e0291012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423a5b0b98487976b385987b3159467b064879525632162012430, (packedPaletteRows 14 0x2aa003404190204502a2415110a88454412a20410c078485c209a0843024)) [(0x4081426b5a9ba535097297ab27593604aa67354b5632161103420, (packedPaletteRows 13 0xf8048920448422411120489010c481e2083102a84134121e088f024))] [color 0xb728343567bab267084681ba0349186528a5458115232061370, color 0x4586927265096784b7214789519438a71348636032156014520, exclude, color 0xab3524068177307682a6b56b4073a5735a69486154221104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327049653548397a807584b8526895470b6b36479b11221601320, (packedPaletteRows 12 0x6c401e012a8415240a90454812a2809108a88254302a0915044)) [(0x72b0a456a35870b350768489526638409757384a4a112216b1320, (packedPaletteRows 9 0xb8809a041c50262415108a8821c3026088d024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x324758463973a0893a9687a614851a76415697426702152012580,
    color 0x423307a65548639a785306916575678098a147926712142012430,
    color 0x42338196509a67a78490175a8a546039776938525762112042310,
    color 0x538905a7607684988a490567524241075a646a937913213243180,
    color 0x3648577653a98a14429307186a45a4698291847a9702132012530,
    color 0x4237388679540a560a89574179513078616953825762142012340,
    shareMany (0x463718643a0b5b7a90a374a5b6405264798b47868722131106230, (packedPaletteRows 7 0x2e0126820b40859083c8206240b110)) [(0x32494a6503a9b673a8467b897b5756318a0b58725712182102340, (packedPaletteRows 9 0x178040a20049026421320448a0244812210f104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4738396158a479a763a11528925476089a2958676701243023410,
    color 0x4639346a5a8a97175698782548523a960218956a5701241021340,
    color 0x3a4064676097a25872895698a52859643703795a5712131104320,
    color 0x3a41976327a6096582539a58973518476456a8976702142018430,
    color 0x314964650859a2a7837a967647521469069a3724a752183013280,
    color 0x621a454603197893a0854785635098a7478463599817221504320,
    color 0x3048826567043a529684964a245367980793548aa712171105320,
    color 0x3029a47573663178562a8927aa540387916783545624181104320,
    color 0x31469a6523507581729a049675a05763498a79868742132046310,
    color 0x4231665870a423798a9532596a86589a7a4879569702141106420,
    color 0x35406861497a0781a26759a93957a463063957282712142035410,
    color 0xa826523770329361a9829427648963a7513786545604151104320,
    color 0x26812897096a370965a84a7627a50386494583a75634121104320,
    color 0xa902763a954685498073914358a78694035657343511221807620,
    color 0x34656762837a5184290346a59745486a747a18959702131102830,
    color 0x3570456863457a97823905a899465a03727869a44712112032610,
    color 0x75a6286449803564590a2a4850479563898635a438112210a1620,
    color 0x3451676580432a0a948698a5745309a87a9874656722131105320,
    color 0x793825685a04679480a12a69404795836a5469376a11221049520,
    color 0x347176865a468953902729a4395a06748a2687944702131152630,
    color 0x355762239708a1496385974a86487952016a8547a702131146230,
    color 0x7495205361a983984680752a1758560a9854a631a613224014320,
    color 0x24786a6587913a09a356a89534516908797146a25632142012430,
    color 0x825456609487280361959457134806597592a374a613212703810]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2816 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 2816]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 2816] treecertify2128_2816 (by decide +kernel)

private def treecertify2128_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x4a78398106497645627650848946a29508752a735713231021360,
    color 0x43652364968859037a898a735719aa7611475a26a702124014280,
    color 0x4a750364563256808764a9731985a3a708712a953792124014260,
    color 0x845a218309175608a70893697a1a049563796a459613242253410,
    color 0xa679841a01856072793405985983441786aa42369813252263150,
    color 0x8209a51796705343867589a456347a85049625836a13212409170,
    color 0x6847297a5460358a36049375a64308a96798136a9511212207840,
    color 0x3a65543267203849817506938647908964a49a7847121a5105230,
    color 0x348524a36719a049678961a26976458a7731896a5701223013420,
    color 0x467513846a4a595729807a8169259a786a7265343702114026510,
    color 0x329179a064a87638345160894a58968307a637547815221051320,
    color 0x3985487563764a06a5249687a1329154a15694234702127013580,
    color 0xa27274505660a935734980a65648065a7389a1729613142182340,
    color 0x378456346869745147519aa259826809753927a89701223013640,
    color 0x31a45688690759aa6503497491396743858243674722115308210,
    color 0x31245a77689a4438573602a5817964578649358a8702113026410,
    color 0x355748306446859a766390828169294a057915741722113023560,
    color 0x37514634695042385963875a9478aa8792865a74a702121106230,
    color 0x3a6143a65756809956093742184859a467495a284722113023510,
    color 0x486634925a538241579a743748a751083a6758929702136106540,
    color 0x4762354954a7668a89713413894596870a6387953701212205640,
    color 0x3664375a297a0a8985476294568485370172845a5702131124360,
    color 0x78a263153609358a87976a043574a64075898a254512121096230,
    color 0x4357364568a57809450a62478a46903188719a252712127016940,
    color 0x43523a47655407983186a4a875269837517698a29702121106340,
    color 0x385143696809274aa4027575496578a492795a384762131108360,
    color 0x3782a30879480974605948463570976a35461397a415212265180,
    color 0x39524a6648a3285763098a76185180745a125794570213a416230,
    color 0x374522656a5791894983075718390685aa1947268702134614230,
    color 0x145046253978a6a5576904a487591a082729346a8623136012350,
    color 0x2844a056917585796830743968a79602a4a27369a613214023180,
    color 0x524166580743a79a8695714a791a58960348796a9613232205310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3076 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 3076]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 3076] treecertify2128_3076 (by decide +kernel)

private def treecertify2128_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x42913a14a78590856670845987406438a757a2436813221051390,
    color 0x4965238785a2067167a593a5894641a851694a783702147019620,
    color 0x45651387a0642939398506713a8679034842637a9722115045210,
    color 0x946527317568098a0a94a5481349057688a945360a11232264310,
    color 0x3548842706508781679354296a4964157a0a3978a911223063120,
    color 0x4925534666a97318a73089751a46872a51397a268702143015240,
    color 0x6428793637508a2551380669a0387461989126479715242013450,
    color 0x84241359037a57a857609461549a56324989a7629a32117062310,
    color 0x347524766a90316584a2a5238863197a591a86535702184014620,
    color 0x41a5294326a9a707859468715325907867628a435a83114063210,
    color 0x7349348a85790286072a9559a7296130a78657346a12114054320,
    color 0x341457386a5802895924a7739a26187a3a5763489702165013620,
    color 0x430a96876837929aa0758656458a1307987923519511252201360,
    color 0x35746796a3849815a25426537158620979418a564702134012830,
    color 0x743452a60879452908768a642a809754357839a49a13121103520,
    color 0x3696598742a457537648a143514852790271458a8702136016230,
    color 0x9a77865458490374038176293a686290354426a96415221031570,
    color 0x3651478a293647a9509283932a8645a8785a39744702161105620,
    color 0x3a6743895620827a68720946905149a63893567a4712157013520,
    color 0x4661382820573a5694a2538a475a3094897456a33702171198620,
    color 0x4361342a8935682a57096785275930648954a876870217116a320,
    color 0x3864765a467a4125830979a8395072864162a4974702131152630,
    color 0x35664839a92508a70489a545a27756108929a8632712143013640,
    color 0xa23794a5086596a23598049651464079a89734264712113063250,
    color 0x365045a9a37282a889267337546819075748369a571214a016420,
    color 0x8641935a5870996aa26529874372046897a962384605131182350,
    color 0x7491a72a08659835097a59864620347988a734269426151103250,
    color 0xa45342960747a10875949768a2743098619a672386531211a3250,
    color 0x34548763095a6787a3099562a1649a7525921a462702138168430,
    color 0x54594137097a86a88620a5179628653793287964a623114024310,
    color 0x824977a63506749a1083349870528a49751a69844613251021530,
    color 0x92485740a65519340187874a105a73986653748aa613262203510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3200 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 3200] treecertify2128_3200 (by decide +kernel)

private def treecertify2128_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x32459606a68107a97478935382a7463a980794838711221034620,
    color 0x3684231674597058945a87927685914a673a8419a701223053120,
    color 0x395417056732948a658027a168564358947968a38722117036410,
    color 0x347486a6709a38573190289a7956204a8128495a5761231021430,
    color 0x92487606957086a9389a4556284841a5620734a6a513213023190,
    color 0x342467958a594a951380a67268167942585a37695701213023410,
    color 0x32644586a4960a87037a955897592084697a34585711213023410,
    color 0x30159364469a35988a6754a7465743028a98a4716721271201350,
    color 0x3854786517a3424636a1a2756456290786a148579701231028430,
    color 0x35944667a73a851458a676298253a0697623a8598701214024310,
    color 0x360435644896779a27a5389a58285067a4957936a712121105420,
    color 0x3a9477504385617324098661a82683a5789143755702124619320,
    color 0x3545976307a688a5962804934a4860593648352a2712112043510,
    color 0x3a7468642689569a73a551a871589407643157a99702123013420,
    color 0x3185676a69345805978a24a97a471806296732a44752143012650,
    color 0x398494657587a4a36579561731547a96021a69486702132012430,
    color 0x3956346a2604978105a87653678a40857937a3548712121403260,
    color 0x35643746297a318660985a8a4755798349351867a702121104320,
    color 0x366a405378a96513978046463245980a3493782a8712127014260,
    color 0x36648958534a17a956a1147282495308787a5294a701236206310,
    color 0x37568860a9146a15a347a8175249607585372a899701293253610,
    color 0x34675a86790a91238794984a264593a70173564a5702121143620,
    color 0x32559a677864095604739a4687384910576485926712132012530,
    color 0x36475159860a39862790a4453126849155a79648a702127185620,
    color 0x32584a694630795708765a69a5478a96373954826712112032410,
    color 0x9567068914890a5348a14736525394a8686a14233a02721156270,
    color 0x3851706529a649980473613a75439806a4a65832a772112438510,
    color 0x3547626498347965748aa83568530a12916825739701217205140,
    color 0x3541a67a604a482687358573245396870983475a6702121153420,
    color 0xa54760544970815827946a6315a8a9570812a7639632132012840,
    color 0x415969a5308873732506689a704187659267459a5632142012430,
    color 0x074457980615a3a95168618922469857034658728612323304710]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3328 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 3328] treecertify2128_3328 (by decide +kernel)

private def treecertify2128_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a198472169556037286075848729a053a847695a487a1231401320, (packedPaletteRows 8 0x4c8036202a901542099204c8112210b048)) [(0xa3154296195a7903485706584427a603498a677a468671231801320, (packedPaletteRows 6 0xa600b24059042c810a240f0c0)), (0x72a31491a0638693a57856084a945763482097876949812210713a0, (packedPaletteRows 4 0x4c80150222090b024))] [exclude, color 0x421735a9106475433a856084a846953a2976935a8961221071340, exclude, exclude, color 0x372097a2584a574389306574465985340a8138a99412112802370, exclude, exclude, color 0x8754a317073694198a69855436792850a6421495a923121053270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4114 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4114] treecertify2128_4114 (by decide +kernel)

private def treecertify2128_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x308561239a466570894aa487689264a704954287935792131152360, (packedPaletteRows 7 0x2e8002900b20818900c40aa1815082)) [(0x3784624355906570819aa8925a627424a8968291734970131162350, (packedPaletteRows 4 0x5c403d082a090d042)), (0x742263a71a59607589146982785a648342951a59634540131802370, (packedPaletteRows 6 0xf200f8804a4014820a40550c0))] [exclude, exclude, exclude, exclude, exclude, color 0x8932a92434764309587576846855a98737153682a710112052340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4116 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4116] treecertify2128_4116 (by decide +kernel)

private def treecertify2128_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x348921a2807a6570914596348a7354634780761982a842151063250, (packedPaletteRows 5 0x13a003c402500a6410d048)) [(0x9820a1432a766075949359a87596845736804a87326762151103290, (packedPaletteRows 5 0x11c0049010c40aa1809082)), (0x2489479230a5607587a835069591646a08943184927a71123613250, (packedPaletteRows 3 0x25201e210d042))] [exclude, exclude, exclude, color 0x2374a15a884657098995747692490238a9264538a405131162370, exclude, exclude, exclude, color 0x35274839a5460578648a7919854a761909a261344928132102350, color 0x69732314280567a243059816584427986849752a7505113863210, exclude, exclude, color 0xa06214232836570948a60778a94790584874a5324553161172360, color 0x512a39a2649568789365a4a897460347846813277802151403250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4132 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4132] treecertify2128_4132 (by decide +kernel)

private def treecertify2128_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x94aa564980365237a355708176a88712309638917647621140243a0, (packedPaletteRows 6 0x27101180458602c1216088b042)) [(0x532981a4203785609a79036765824903675a6879a45a62141153420, (packedPaletteRows 7 0x26010e810740299040c40a21811044)), (0x5a304482197189a36760758189a5394870a66529a747a2132604310, (packedPaletteRows 5 0xba005c402e01122111042))] [exclude, exclude, exclude, color 0x9327306425680659877890695a248501796a93455712143183420, exclude, exclude, color 0xa73524914529065868546a68972640758817a6391932131a04320, exclude, color 0x4038292465a672819057756a9984a705617569a45632131104320, color 0x482a173206a758097a9048a67923904865a467356892131154320, color 0x7365148a5808590779975a9a4622436a842879366902131124350, exclude, color 0xa4968427120a3569580767a58938517a6539a8647802134164320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4144 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4144] treecertify2128_4144 (by decide +kernel)

private def treecertify2128_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x78934a8355a2570894206974a67814421a9658a6493152113063270, (packedPaletteRows 5 0x7a007c4045082a2101090)) [(0x38498613a05256087a457384926754a6129780942a6491213073150, (packedPaletteRows 5 0x158048a042c8426410d120)), (0x52963816207357084a774a396a78943819465084a65941212053170, (packedPaletteRows 5 0xba002a103482222411110))] [exclude, exclude, exclude, exclude, exclude, color 0x9a5332197a9075687664875a53a8462485381a391802121603270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4162 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4162] treecertify2128_4162 (by decide +kernel)

private def treecertify2128_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x58913342997375a47650576844a678648019a148693682125013270, (packedPaletteRows 6 0x228403208a9011c42021215082)) [(0x847362538a969a751895076849a418a25479759a123640123103280, (packedPaletteRows 6 0xf40059004a402500aa120f082)), (0x2389416a3094582772956708441a895724a989576a3a76113053210, (packedPaletteRows 2 0xf8005880))] [exclude, exclude, color 0x937a482345a65477966075945897a246918586938610123103270, exclude, exclude, color 0x278939243695768a4380a981674a4137616584276550125013290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4164 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4164] treecertify2128_4164 (by decide +kernel)

private def treecertify2128_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x5a7826a3146207581670542988a939408657915473a782131904320, (packedPaletteRows 9 0x98803c0255202a8415404698044809a220d102)) [(0x8490a368475207585a76789a256117352690962a134a22134104380, (packedPaletteRows 5 0x9c003c804c809a120f082)), (0x9a86a457953057087610326959533740a6281238647862141123450, (packedPaletteRows 6 0x132013804aa4055082a8215402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4168 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4168] treecertify2128_4168 (by decide +kernel)

private def treecertify2128_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x46a931928740576989457038a73654260a785485a26a83121103290, (packedPaletteRows 6 0x1340058046a104c84264103120)) [(0x39516821a72560387a96075942786409324718857a2a84135402360, (packedPaletteRows 4 0x9a204d02064111120)), (0xa4593791262085645a360859419a472830a967748a2873115602310, (packedPaletteRows 5 0x9c002c0225011e600f120))] [color 0x928372384a649a8769506794a95176542187a4538a01123163290, color 0x96a87340523795a7865068949a4a235901754a620621136172380, exclude, exclude, color 0x37649593a54866878056949a61752304917278a3a421128103260, color 0x9734389a2a6580916780547aa8624a25746491324505131162380, exclude, exclude, color 0x34a91634827807856580948659a0516a92797263a425113073280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4226 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4226] treecertify2128_4226 (by decide +kernel)

private def treecertify2128_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x53423a9806a608599679a28751648a1937461264837480152712350, (packedPaletteRows 6 0xb4007420a8a054482a2115102)) [(0x745a92a388a0675918702646259432904867974123a845131102350, (packedPaletteRows 4 0x3c0254901a4115204)), (0x609488a3558567091a9567497a2437204869249173874a131162350, (packedPaletteRows 4 0x3c021480a22411108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4240 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4240] treecertify2128_4240 (by decide +kernel)

private def treecertify2128_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x49a6912437384aa5606759481576357a09285289673762114083210, (packedPaletteRows 4 0x3c024d0826810d204)) [(0x23a5914935727896a6580947465a461a2587a827463870113063290, (packedPaletteRows 5 0x7c0049022c80862103102)), (0x9264a381224596597608594a35980583a4278a64523147116703290, (packedPaletteRows 3 0x1e40124101204))] [exclude, color 0x349158307a294865506794974a665a718a1768536a20123813290, exclude, color 0x81259482746a77a35784476a9a534908669315829a03112062370, color 0xa92134a9645867864379386545932078a41a79257520151083260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4288 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4288] treecertify2128_4288 (by decide +kernel)

private def treecertify2128_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x89507a2334674a986a7208694a86424679805334765591121103720, (packedPaletteRows 3 0x1e20268413408)) [(0x90835264432247868577a0982572396798504336754a41191103620, (packedPaletteRows 1 0xd804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4354 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4354] treecertify2128_4354 (by decide +kernel)

private def treecertify2128_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9725a463384a9456618056794189a77310984a89723852125013260, (packedPaletteRows 3 0x1e201e840b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4356 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4356] treecertify2128_4356 (by decide +kernel)

private def treecertify2128_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x912a8a8063a3546079350679449a063249584639872842117752310, (packedPaletteRows 3 0x2c842a4095202)) [(0x314057a46a2867957515068947a4a982306793167a2462131902350, (packedPaletteRows 1 0x11240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4360 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4360] treecertify2128_4360 (by decide +kernel)

private def treecertify2128_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa92368394360576984a840667814741a08391a24837592112072360, (packedPaletteRows 5 0x158807c024d08268113402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4368 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4368] treecertify2128_4368 (by decide +kernel)

private def treecertify2128_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x64339a72a8205869679a30458714241507961a69725978113053280, (packedPaletteRows 5 0xd8802c022520128047202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4384 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4384] treecertify2128_4384 (by decide +kernel)

private def treecertify2128_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x613085923a8a92256506894a4318426a3097925a743897115703210 (packedPaletteRows 3 0x3620130089204)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4416 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4416]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4416] treecertify2128_4416 (by decide +kernel)

private def treecertify2128_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x49a3351227365908846a6870952a84098647a27a634761151092350 (packedPaletteRows 2 0xb1013408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4610 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4610] treecertify2128_4610 (by decide +kernel)

private def treecertify2128_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa3981524724057696a850a784879a44638594859a32962131102370 (packedPaletteRows 2 0xf800f880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4612 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4612] treecertify2128_4612 (by decide +kernel)

private def treecertify2128_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x328447a21959078459606958479a864a35177351a62a56132102390 (packedPaletteRows 1 0x5c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4616 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4616] treecertify2128_4616 (by decide +kernel)

private def treecertify2128_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x652a2937754069581947a0698164381407594a28935a48132012360 (packedPaletteRows 3 0x36200f008b408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4624 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4624] treecertify2128_4624 (by decide +kernel)

private def treecertify2128_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x625893a73904261765690848364742938a57a841753740121153260 (packedPaletteRows 1 0x5402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4672 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4672]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4672] treecertify2128_4672 (by decide +kernel)

private def treecertify2128_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x413985268820a46925087949a716027495867456a93a73113603210 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4864 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 4864]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 4864] treecertify2128_4864 (by decide +kernel)

private def treecertify2128_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a78a2460522840946959a76265987967153a053764871134015320 (packedPaletteRows 1 0x13804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5122 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5122] treecertify2128_5122 (by decide +kernel)

private def treecertify2128_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x732a12489573905a6875670844a69745a819a593142890132162370 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5124 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5124] treecertify2128_5124 (by decide +kernel)

private def treecertify2128_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a277924865a8630675568094a670835a4174918752951132012360 (packedPaletteRows 1 0x5a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5128 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5128] treecertify2128_5128 (by decide +kernel)

private def treecertify2128_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa72438498520875919662a7768a4923076544a51739695131102380 (packedPaletteRows 3 0x56800f2015804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5136 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5136] treecertify2128_5136 (by decide +kernel)

private def treecertify2128_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6a35a319827568094437608156740984276a74a8625972113053210 (packedPaletteRows 1 0x11880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5152 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5152] treecertify2128_5152 (by decide +kernel)

private def treecertify2128_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa99336a847307887108659476549650a24971479a63542121103280 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5184 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5184] treecertify2128_5184 (by decide +kernel)

private def treecertify2128_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8314327a65906461806759445698790243589451872a52131802360 (packedPaletteRows 1 0xf804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5248 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5248] treecertify2128_5248 (by decide +kernel)

private def treecertify2128_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x23975854708679a41850a6979534390425871a39824486121103260 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5376 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 5376] treecertify2128_5376 (by decide +kernel)

private def treecertify2128_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x637504133675249a85a9827041a95796807aa486935472114026310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6148 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 6148]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 6148] treecertify2128_6148 (by decide +kernel)

private def treecertify2128_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5365749280246a1a8a79506861a93617089494a3678472135015320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6272 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 6272] treecertify2128_6272 (by decide +kernel)

private def treecertify2128_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x43255606779a359a8513086369786427a039a814367871241021450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6400 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 6400] treecertify2128_6400 (by decide +kernel)

private def treecertify2128_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x04a3568615948a27468013936a7175a32064437926a971259203510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6656 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 6656] treecertify2128_6656 (by decide +kernel)

private def treecertify2128_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa42365469059488a7708135537a16580974a37685a9971212206410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_7168 : Classical.choose (branch_form_goal 1 3 [140, 672, 2128, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2128, 7168] treecertify2128_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128 : Classical.choose (branch_form_goal 1 4 [140, 672, 2128]) := by
  apply from_cover_form_goal 1 3 [140, 672, 2128] [2308, 2564, 2816, 3076, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4226, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 672, 2128] [2308, 2564, 2816, 3076, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4226, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 2308])).mp certify2128_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 2564])).mp certify2128_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 2816])).mp certify2128_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 3076])).mp certify2128_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 3200])).mp certify2128_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 3328])).mp certify2128_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4114])).mp certify2128_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4116])).mp certify2128_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4132])).mp certify2128_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4144])).mp certify2128_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4162])).mp certify2128_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4164])).mp certify2128_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4168])).mp certify2128_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4226])).mp certify2128_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4240])).mp certify2128_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4288])).mp certify2128_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4354])).mp certify2128_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4356])).mp certify2128_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4360])).mp certify2128_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4368])).mp certify2128_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4384])).mp certify2128_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4416])).mp certify2128_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4610])).mp certify2128_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4612])).mp certify2128_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4616])).mp certify2128_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4624])).mp certify2128_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4672])).mp certify2128_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 4864])).mp certify2128_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5122])).mp certify2128_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5124])).mp certify2128_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5128])).mp certify2128_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5136])).mp certify2128_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5152])).mp certify2128_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5184])).mp certify2128_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5248])).mp certify2128_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 5376])).mp certify2128_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 6148])).mp certify2128_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 6272])).mp certify2128_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 6400])).mp certify2128_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 6656])).mp certify2128_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2128, 7168])).mp certify2128_7168 ht

private def treecertify2192_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x425304b76a95b8371b7965916a367901aba569245612325014230, (packedPaletteRows 9 0x114203980444802220f0c07841440c1a0483012)) [(0x425636a78a359197947b06ba396015ba88794a215612324014230, (packedPaletteRows 10 0x2e8117208690234808e241110278605414220853014)), (0x42587340a369719b64b507a7985915b68b8765295612324014230, (packedPaletteRows 7 0x5d009a4215208a8845c208e0903030))] [exclude, exclude, exclude, exclude, exclude, color 0x59434670518783a2745067a593285a18a3659a6621314024170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72b319a8a516797038569b81508746837592ab8062123563210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4315a769a83907b869407ab683505769828947a55612324014230, (packedPaletteRows 13 0x74202a0154c006420320819020c80aa21110c0b82414109a060d012)) [(0x45857a404320bb391b95726913aa8b910927b84a26123a5015430, (packedPaletteRows 13 0x11a007a803502168051300392044841a410f12068844c209a0903012)), (0x421534867a35096b0867ba83ba77ba951ba468255612324014230, (packedPaletteRows 12 0x9a100c821e4083202389004441a181708288244c0c1e0481014))] [exclude, exclude, exclude, exclude, exclude, color 0x846473256947386107b39b9a15284627394659b015213502410, exclude, color 0x42153466738aa37b95898ba686a7b17a4b82656012324014230, exclude, exclude, color 0x820974344798a65651a035a386706548956a494132721801230, exclude, exclude, exclude, color 0x4265385037b9698046a351b817948586a542ba6012326415230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x73a28049a746812952856704895a791a57867583651323401a320,
    color 0x6182484646590a3795297586a7596a928328a5147a01213304160,
    color 0x5290363a7448721657a894069645a06573a782958a12183103240,
    color 0x4217303467a596804565949a87185a760381692a5612823013240,
    share 0x94736b2703b65a77b6a840955a93429a047529466411216052130 (packedPaletteRows 10 0xf40095008a0844c00e4211208890244482e2211108),
    color 0x52aa44656534297798308a151872579a691634878701213306920,
    color 0x53296a7176745094198a42679a80528a92874a356413134052310,
    color 0x23a085976550437942864747369a6985071584298911312206530,
    color 0x693357a26042765859a804162465a4098a7783955711243103960,
    color 0x62347809685a259417039a942717a64853156478a401213853620,
    color 0x5613994a59870642350417a9486a3708546a59288712371201530,
    color 0x5844657763910656a90294a398490a857a7534262a12123307510,
    color 0x428036575a9142654a98076a27880a56413684759a31213703120,
    color 0x325064aa954038766845977a2969381a087936a24712154102350,
    color 0x9088a21562497a96253a047a49541085913584676437123701820,
    color 0x20578a4a949702634551873676a95625870837a99a11423301240,
    color 0x51848739439065a4367a9425267949876a2816736702125501840,
    color 0xa1576287636024524a4905a3a7808496787a34169451213307120,
    color 0x78a52944616073593a75923487a65a874516872aa801312204130,
    color 0x813758974a0466274903159a5280587463746958a521213603720,
    color 0x8295a6797082548334061a1524a06a4755168437a471213306820,
    color 0xa827936457168206475a90483218a0749a3547368315236015720,
    color 0x975a813487528433566397041975a49752419768a802126601230,
    color 0x7339a845728510a4a7896573564068951627983a9512423016240,
    color 0x92165a4714a7238a89920665a890675488957a612431532061730,
    color 0xa80626767394a5849a8305732918097645218a674711235502630,
    color 0xa7263a9568a277461805938947195768a61584374901213305620,
    color 0x48a97326a2497265143807896a10785463156a899651213043520,
    color 0x4a87657980146763380a242945a04578662a8435a612123305710,
    color 0x9435639052657a68814a055784948a3792a174867612326014250,
    color 0x75638a20483573499a24168967a517680264a8974612354012530,
    color 0x85683055426979a7a6940173a58391a67274a6184612324013250]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2308 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 2308]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 2308] treecertify2192_2308 (by decide +kernel)

private def treecertify2192_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4355b768694b07950a143628796a205b761825791631241032540, (packedPaletteRows 13 0x175003a101d020e805324029045c442e2115104b8814430260895024)) [(0x4156a83940a4872457a098268978973a6b395a623621315025140, (packedPaletteRows 13 0x34041a0134c0164217202a8845c40821817082282404112e0857012)), (0x415a9688402376ba5a4b682963b780a39b395a823621315025140, (packedPaletteRows 12 0x1a020d00964215208b9014c481e20810c0b84104141a048f014))] [exclude, exclude, exclude, color 0x594a73487309b8a20962a3656507484672a8506121361152430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x412554b960a9468a7948b283a96b36890a5837263621315025140, (packedPaletteRows 12 0x7a080d009e42052085888043026104f05078185c091e0295012)) [(0x43b59430a29ab86a754609ab253160758619b7525621314024130, (packedPaletteRows 12 0xbd001d081e820f210b90244481e2213108988234209a084f030)), (0x4625937b587905a8046a527935aa8036918a46273621314024150, (packedPaletteRows 13 0x9a006a805d201a880d4081a01148226241310288605c20a20a11048))] [exclude, exclude, exclude, exclude, exclude, color 0x46853a6593b7a7b28709691482975b752984116021316028530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x31476492039657853740866a982258360a928763a751214054310,
    color 0x473a532454859026a987a4687946128759a657231701213063540,
    color 0x31485429056827a879403126379637a08971645aa751261034520,
    color 0x364a67820357349aa530927488514092715897262741216056130,
    color 0x734055916a078a58973a6486a7428146590263584a12123803270,
    color 0x4a38575a5494827968903a9268761728416237a53701213065190,
    color 0x892a75386705814975026a86a09a3675836975414621321103920,
    color 0x324a66784359878297a65a29615630298914367587012170531a0,
    color 0x9841a762a5079a19024386479a332580649968416821751342570,
    color 0x4532692a4797936a3085a857415678a498146a373701283056120,
    color 0x36426a0025037493a789428597175348910879a697121a6146320,
    color 0x42375865037948946a0987a68256132a515276a39701217436180,
    color 0x354a5a66976089851093a4184063492a88734a954721215203610,
    color 0x374256a954a965823874a269886145079193785a6701213043120,
    color 0x42a36687965904037485a84718915076a57136499812123053620,
    color 0x3246478a905268a69345a76872975130896697385711254034120,
    color 0x3246468a85029795157a869752a5396848a476396701231104320,
    color 0x324648aa569207a51640397250513986753967a89781214034a20,
    color 0x4236a5287507a6a84639798423584097a16394879701251134520,
    color 0x4536693a6453a7107589715299584a72627849a38701213206410,
    color 0x4a36897305865316497a7182925937a80549a3288701214254310,
    color 0x7a0542a54298036860953a8529aa9840657637549811213364120,
    color 0x34657638725a993a5804374a92864972a1975a46a701215206180,
    color 0x3476689499720a538a405732a0528469323a784957112170a8610,
    color 0x34267501a52868723976634a945693018a9763419701257143520,
    color 0x345695806a74966370144a97627914058723a4598a12523013260,
    color 0x34162574a9889a61a975a78459530827476439a85701236206310,
    color 0x362447a5208a92146098659877538961a98731a58701234154320,
    color 0x356481a260557949157aa172996357a20749a8368701234264310,
    color 0x34457590658a789a6784029a762138965126354aa621314023170,
    color 0x3456887093aa1395a726785a6452698706a145781621341025430,
    color 0x35437a8671972696280a598a3045698178a956412612342015430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2368 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 2368]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 2368] treecertify2192_2368 (by decide +kernel)

private def treecertify2192_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x49505496587a0a76736851b8a232a7980328176a1613241032450, (packedPaletteRows 9 0xd4809a104d0426811340259045c42221817048)) [(0x49b15845a6579a7204162936798803a67729a6382612384304510, (packedPaletteRows 12 0x5a404d012e600d24009085c822e404312018842c20820a15030)), (0xa2614325607594978b906a783a49ab837b5a67323715312082510, (packedPaletteRows 15 0x25081e811121069045c80862203108988204302e1041044b821240c120491012))] [exclude, color 0x24836927057099742b865653743186189b634a4015312652170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a8570975394b67834106a9b2a8289057b5628191613241032540, (packedPaletteRows 17 0xf840aa4055101a8405404aa012cc022421720268905c409e180f04878211c0c1a0487012)) [(0x489236715308a35906759a79a64b07684a2549785612315402130, (packedPaletteRows 13 0x114808a045d012a804511028845c412a204d08218220c10ae0497014)), (0x498560ba56b4873834107b6a293287056b5a26181613241032540, (packedPaletteRows 15 0x56102690134407a104d040a8093402598044822a2817102a86054142a0887012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x3576a41784982037762085642859a038457946a54611236a01320,
    color 0x74631a2798a89604534743568a967182725197386905123051240,
    color 0x97a36728a5054a1283530496467a80567216983a8312143907240,
    color 0x35a28134a1097a649a697548791920378746238a6415286052310,
    color 0x5367238a019a56484197640aa5273490758249756411236052130,
    color 0x21959a467843715358628094a615872a58a476234803124036790,
    color 0x73840a21a79a58051989a7646949534a024869356412138052310,
    color 0x21508a2356605976a476199876a49725a7385142a331423401560,
    color 0x53a9168444927a076209638aa5173810547789646422136051230,
    color 0x32989a13a2804167036275675897056484576819a551423403120,
    color 0x9a57874093625a868921360a54829860759367454311423051720,
    color 0x295791a34a875404361648358a976297a58136296a06721051240,
    color 0x38a46237628319061859706446507a49895874a3a415123057210,
    color 0x3269718a95273647a346898542913408748193a56405126051320,
    color 0x65a293771837940448a0653985a028563a6425199411234062170,
    color 0x4a365435685079280872a57956280761937892462a12143103450,
    color 0x659743607376504849287a95a2418418a60a56249812135021670,
    color 0x917319876a8472082a584067a6903459a45a79316426231051320,
    color 0x521073a799657234a84689a829486407a37914a56413261051320,
    color 0x8944357529826639369a47a781510675821387a57602143a01240,
    color 0x903a45668a59227185a679798541870a44268713a632143103250,
    color 0x6a4945283217a8052a349068a6875081967637457813214063120,
    color 0x966a3457804271a1785980342517968a78a495624832134025610,
    color 0x98846927607a53852a370168654a07264247819a6411543301250,
    color 0x5862347099a156715a802772458478065a6395418731423013620,
    color 0x5302781974a0736462a915768a9a458603a462588112431502370,
    color 0x84597a468501229840739517a68065718a5827467a32134106230,
    color 0x9740a19a268705a325784979a25184370843679a6435126051320,
    color 0x3628657490a56827087439749a869275aa5831269711243301540,
    color 0x248657a0652399824378067a19659087aa1643793613254014520,
    color 0x35245866419057a608a7399768aa298565982a744613214032510,
    color 0x30457864579206a8948a15a8196736a102953a875612345013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2564 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 2564]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 2564] treecertify2192_2564 (by decide +kernel)

private def treecertify2192_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a3253979086b87ab684a91ba739607b16148a975621324014230, (packedPaletteRows 9 0x1721028a05c440a20410c068410414220497012)) [(0x463a527b5089659b1b68478314778356097568122612342013540, (packedPaletteRows 15 0x56402aa00d408a9801c80822815120a88854422a209510208604c20860613012)), (0x4580524677690a8b1b96a7ba13537a4609437b122612352013450, (packedPaletteRows 10 0x16821340289804484224111204890134209e0903030))] [exclude, color 0x93673baa44960154192b68729a458726b897aba021736012430, exclude, exclude, color 0x69459370450826a38b467826b4b8674ab3862ab112513023150, color 0x43695a1ab467b731504892687972a6895b62756013245201340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45806a419869746a5972b39753567a48072439a82612312053410, (packedPaletteRows 13 0xb420ba042d00a2410720408a05c421e10430501824340c26048d012)) [(0x42b39056a48865186059938ab7594602aa71869256123a1021430, (packedPaletteRows 13 0xf8042a041cc02e420f204b9011c500e240f10468243c111e048f014))] [exclude, exclude, exclude, exclude, color 0x98376067086585b0362a2b542708159435b4845142173123760, exclude, exclude, exclude, exclude, color 0x4715a4689b4689715a253b2594b3a08379b4236012387027410, color 0x34b367957889a7386055b49605178269659b226121423053140, exclude, exclude, color 0x412376389b6589b67938b78546a0b1ab7684256021342012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x36472135a70a7982a90867958645706984a894634612531105320,
    color 0x92a3586a847809154163476957a478926a3927684601523013250,
    color 0x3489293756a0677a09a148856437a089571854261661231205730,
    color 0x809753186536277a304a48a959a4670852a56487a711231204630,
    color 0x986a5439605084a6340a622768405241789937487812153123560,
    color 0xa47989255634778630a762156385a4198697a4152802132105430,
    color 0x96883a15405085a80394729a7a4209678273654a7512163423610,
    color 0x73a4185a564679148937a9723240679a567594a18601231205430,
    color 0xa365298a5407687179048a9a83507125396276936311234402180,
    color 0x39207481a76815604a391689a47592068a4239875625173304210,
    color 0x94a078962306587576429a298a75617389036745a812134501320,
    color 0x86a271508930547a7548695986a926780a4726811431231092350,
    color 0xa3657840789a49a24279084656851037a21836757912132051340,
    color 0x92a53966834a9154628781a75a43980614782a637801532012450,
    color 0x98624375745a040158966a8573a9608577296834a711234092310,
    color 0x9352a457a19167427685a891767983a4087426395406132082310,
    color 0x4982a15026a04a6973681457463365749204367983125310752a0,
    color 0x49a2734655897a713068a4849a386542971864251501231206730,
    color 0x283351a67907a1a6056287985a7604389743982a5641492204310,
    color 0x18227486aa9573597186764a29405368a43a68195603521104320,
    color 0xa185756804795103865a4a5367620a38439784a16321231402750,
    color 0x935a4872609657254702896581a380197a6637458612134401320,
    color 0xa85341204690a1568645797a895967380937a6814621231082350,
    color 0x6948a670873065a9a2159664598753a1034825172712432014360,
    color 0x7686837044859174407695a263296a0515129638a921538012340,
    share 0x4b2869aa40635437518673b5a6a27b4505842679b811231072430 (packedPaletteRows 1 0x13804),
    color 0x3610a1257906989487658a957798563404573981a724231041320,
    color 0x482864537969a17140a8638a4079628531273859a951231072540,
    color 0x486a9568467a720154a89a4832598704675a14291631231205730,
    color 0xa57846909410798262875a231a646387037a56915612345013420,
    color 0x3445a086734869a197027936595270a462a147955612351021430,
    color 0x3542795473089608a9126358aa5680917741a6852612342015430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2624 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 2624]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 2624] treecertify2192_2624 (by decide +kernel)

private def treecertify2192_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x475830595a746b67642018a839238605721657891621341023540, (packedPaletteRows 12 0x9c204d102e840f408992054822e241510898604c112e0617024)) [(0x4795b09152a47b67841069a3b98386057653ab922612342013540, (packedPaletteRows 13 0x114107a043d00a6408d20288881c411a10430481821440c2e0491012)), (0x45a637a059748148871b2a96351b4a67032b74a62612352013450, (packedPaletteRows 11 0x2d0422421320808a034482621010c0b8225c09220291012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a863985294776a918215a9835068a2435a1756012342013490, exclude, exclude, color 0x3279860538a2a546095724718690347aa579856112435401320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a9341b08576812016b7756b985607349b2798655612352302410, (packedPaletteRows 14 0x230095500aa4055082a820f408aa025500ae4047120388444410e2051014)) [(0x47904a6b580681827965256373598a47053a78911612341053420, (packedPaletteRows 12 0x7a405c90264107204b8a034482a181705028245c112e084d024))] [exclude, exclude, exclude, color 0x49a8552230a730794365a865a04728789146506112381475230, exclude, exclude, exclude, exclude, color 0x43764903b69a31645a8a5b7985210769b6a5756212354014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x438724a58a1064695087545748207253986629739511231a07340,
    shareMany (0x43b584761a9035976569412a8767842b56175428a601231208b30, (packedPaletteRows 8 0x3e001d02164117202b8905c409e1817082)) [(0x39702476843b651b509718458b7b843026158423a551231209670, (packedPaletteRows 12 0x9e00461026a013480ba104d0226805724069011442221817082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x26595438867014a70952384379a40865772a8594a813162102630,
    color 0x5089a57637142547709a4a7696a35402829634858411231206370,
    color 0x92aa41033680737a8453967948551827490592476416216052130,
    color 0xa73534654986748990a531869a27a42582178456150123120a730,
    color 0x52a4938665a40a960857914657918a356371852a6712432018340,
    shareMany (0x92443756b9647759ab24ab952b70a653961584378501321301620, (packedPaletteRows 6 0xb8003402490424810e2117104)) [(0xa35087563a94768ab4379482b7b0a624521754684811231205630, (packedPaletteRows 8 0x7c021d022e4057120988444412e2057082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x30559367418658944807a56a253297a801327a96a711234402150,
    color 0x84573264a27a18586914274a5679a435013564879a01231056320,
    color 0x3645502a578462987a30969316246197038867358712145031420,
    color 0x95a7346648a203462189758794559437a125a794a701321051680,
    color 0x3844aa2250a876747603929640658719453794689712153103520,
    color 0x8239a4679823057914a8a5784364875a919a47656401231051320,
    color 0x34963760614a852874569a157857a6940a2574395412132092310,
    color 0x54978654057975026784864a1183049652a81469a632132102370,
    color 0x35a09489635802747465288641764173a902a649a912132071350,
    color 0x9760139472890a362567a88a72554837058a47696413146051320,
    color 0x315a89786273a46279a405a64073495a654876916421231051320,
    color 0x78953479a6405a5417393a7622405987614629786501231281430,
    color 0xa7489569367182908314357a468a542972167485470123120a630,
    color 0x9302754472896a966a43087825a3809a547647358a11231501920,
    color 0x5406a794a16982681587099854797524a8742536a631236205310,
    color 0x578486aa163093492917856540839671a72a38569612472012340,
    color 0x4a6245719205695a49a186974359a67487158436a701321308520,
    color 0x655a79487a130528706476a140a3849653268a594812132062310,
    color 0x839a657983645214795a6954234807a9621684737601231201850,
    color 0x39624785a068691893479a5735674a920a1764254701231251630,
    color 0x28702496208a595a4276891451549837097514a86436136051320,
    color 0x643790aa5210881547586a986a437692025836715612345013240,
    color 0x248a6975a346340815793a798451970867948a625612352012430,
    color 0x9746904579a381268517a716845a68390825a7695612342302410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2816 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 2816]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 2816] treecertify2192_2816 (by decide +kernel)

private def treecertify2192_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x4506a1727a3708968966705492a546542a88934a2a13231481370,
    color 0x1a9459178646730a35495a1628a69628774289536703215032410,
    color 0x34a77832899a53127a0896456a54865072689a735912143106240,
    color 0x5048379a76698015a8456792654274a58859243aa413231102360,
    shareMany (0x54a60273b97359a9b478960a36ba824865ba7b846411317052130, (packedPaletteRows 6 0x2340094808a0825020a4081104)) [(0x5a4602738b7358974bb5860938a949b465a69a476411317052130, (packedPaletteRows 9 0x59002a4055080a8205408290814820a4081104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x824a164556936273979083a6782949a856538417a301213705120,
    color 0x734209a1a436a79518986257784893064295674a6415132052310,
    color 0x40862759579421672a804919468a7804696534716831213305720,
    color 0x5093793a637804565249716a84169258a9078523a811243201540,
    color 0x30682a544780997659736aa6285497a8072a16348911253302150,
    color 0x352a8a59667294a897037614a74284390a8467357411215035920,
    color 0x394876a57740916a390a65386574a087918534278921213205160,
    color 0x84395a4732a6530a920279155649a0836682759a5211412067340,
    color 0x879a6481964329826a24074a15706754858724a1a231532501630,
    color 0x7261987019a64375a78204839a53a086949265135314632042170,
    color 0x708648a57842662915079a29751a4607896514734931213305620,
    color 0xa758309092740a63545871364a8799a2870268596811423351240,
    color 0x9082a676783941572334a90548952479615684a7a751213306120,
    color 0xa03452757145a96893638a046879068a778614393721213402150,
    color 0x827793494546a086720195a8962085746496851716312135a3420,
    color 0x4a9375254321629880695a9746a68a95416547837601213304120,
    color 0x807a4a614a29027693018542a57680547584796a7931213583620,
    color 0x73621874509a237634961a52a7594840657952845a12381061830,
    color 0x45a956867a806253842403964a7091458851743a7912123301560,
    color 0x8567a92a3138064463849592385295a7335a19766501216702180,
    color 0x3460467a825381736a29057918a9a5478875a4935712196026410,
    color 0x87a2543579216a38356a849246a68745016594374301213907120,
    color 0x3470a4259a67086997538471a83a81420189642a6425136051230,
    color 0x7a6596714028548395073a5986a07495636514788921213306120,
    color 0x53594a2679602738a8457186934017a96217648946123a5015230,
    color 0x865974a041257964a74082743a6386a7925a38965612315023140,
    color 0x9854a67a456202a67150895693703791a3879a144612384013250]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3076 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 3076]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 3076] treecertify2192_3076 (by decide +kernel)

private def treecertify2192_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x8729934106570963a23685a547334852690968244611781052970,
    color 0x3715643285a80952aa47682978468a9579635a714701263013520,
    color 0x35250426a869836997150a798a26a437883a79464711275015320,
    color 0x3056249148685a5a7480a623775a06983849753a9711271304520,
    color 0x5323846aa96086a948925797534094817535473a7812612053160,
    color 0x3275648349a97547a51039932a46792141645a878701265012630,
    color 0x9a3445310650869828697a5925847a61071865438a12123073420,
    color 0x352594834792872a6154a976416480597834796a6701263013820,
    color 0x4215038266940a37856a3979a6296a45810739a13751283015420,
    color 0x4926538473672a1697a38a127653a0918a5793843701254014520,
    color 0x3049867546053783275986938278a93415056743a612126109420,
    color 0x32945425a6390897178354735a868745aa5164794701269012630,
    color 0x62398577848a0a920126786458546093a97a43255713412096310,
    color 0x34246285a60398657159a95727509481618694739701273314820,
    color 0x6547463798620402879528a9498350a64371865aa911321053620,
    color 0x3296482873a4a364157975492153a7980a9764585701256016320,
    color 0x70a8517a4509393649827a279a839864a70637456812125501320,
    color 0x4a6739553234964a9641071576857863a3892a758701214205310,
    color 0x38624597a9206a260783a46a8654a879159378464711253013520,
    color 0x46673458a572095a31981798625930867a8495363701214264510,
    color 0x346247876a5a59195367987128504672a63a59485701213203410,
    color 0x3465360872a97615974879a15a46589202a495635701213243610,
    color 0x3955483064675a397940328476a265a10782a9866712183021540,
    color 0x3452486796a788a5140397a791368952a957a6285701214204610,
    color 0x31504697442868a2586a3787a967a3041a3458796721235015420,
    color 0x9a815740657094a61a8925984749326808429a366a31251032750,
    color 0x96853870aa5694739025854a71742906836a17844a21613023150,
    color 0x4361398290394a6705a8a847585a7243973a69845701216246310,
    color 0x3754347a6838a2160a5794a12268970346349a785701215264310,
    color 0x5456483093708a378a19567695a762950248a5179612324014230,
    color 0x78439065309a96216a8438a47954276806518a474612351021530,
    color 0x0547176408a39a8a6921a85276548397095a68371621341305420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3136 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 3136]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 3136] treecertify2192_3136 (by decide +kernel)

private def treecertify2192_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x534892a80629377589a4562467a83a5049767a986411231051320,
    color 0x46257654132740972985a3839a56a39853548697a701217036120,
    color 0x4635280a537a094a18436992671692480837954aa771213062510,
    color 0x4925a98a7346053553485682a062a3189174839a3761214062150,
    color 0x54a29379634a03742680958a975075168948524a6411362052130,
    color 0x329487795684348965301a576296425371a53478a701218062490,
    color 0x532681a97a89041794a05874a0a85439775938426412132052310,
    color 0x35142664583a9734985a82a9696a204834698a21a701251031450,
    color 0x438602723a74996aa9356852178754980318a6576711246031420,
    color 0x34762a55738a365693a4895749482015712459686701216042130,
    color 0x3976a5884026a4650537982a597a54081763845a6712193103420,
    color 0x45354769348706a9a765181896a69a243837a4692701215035410,
    color 0x38158796409a1a57570481a47064a9283967385a4721265203610,
    color 0x4725a69532648936a394a4127165980a786491a53701273051620,
    color 0x349565a041396825a789861a776348a50a7238566712172042310,
    color 0x3a96254568a47589371a187a96425879075a98262701213063510,
    color 0x34678a984519056a17a0639832a05294378a68756721246032410,
    color 0x38556966438a5a491793067a4826529842914a784701231201530,
    color 0x346059054387a782679405592259061388673591a711247286340,
    color 0x436678a936a452734589a598775932086185a6275701241201340,
    color 0x356246457987851a9364a67819405726889365a74701213203510,
    color 0x3566a2407a984619a73593548758426a0a6187544701231251630,
    color 0x325087a845396967689a25a3167469a1083659a75712145031420,
    color 0x3456a8a246085a797415939874a693728158273a5701261201640,
    color 0x31684a404a2979727635849654587036953879616721251031a20,
    color 0x3165993245a387623478a9876458760a9845a7916701241201530,
    color 0x316958a047a21a638759482397549031aa5369845721276046120,
    color 0x3144397567aa9858a6178675276a89420249a6836701253203410,
    color 0x4562a136875a899748017913a8537092665948233701234264510,
    color 0x485360824610775869745a5139a7a59409347581a612326013820,
    color 0x8653a7a7346935291086a5789041895a746278a55612342012430,
    color 0x43a9204a587a871972658596265784390761589a5621341301420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3328 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 3328] treecertify2192_3328 (by decide +kernel)

private def treecertify2192_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x643855a7208741a833a957064a641991234068963a2281215065370, (packedPaletteRows 7 0x3e1027008948089044c811e180f048)) [(0x398648a53740738192a707654a759445102a3869482511216206370, (packedPaletteRows 7 0x4f001b40134209a025482222411108)), (0x648950a2470316275291586048765a59308467a7369a41231198320, (packedPaletteRows 5 0x78404a40250226410b024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4114 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4114] treecertify2192_4114 (by decide +kernel)

private def treecertify2192_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x79125842667180495a6349a3745a769a817438754a15a0213302860, (packedPaletteRows 8 0x9a404d0826811340229041480a22403048)) [(0x187542816a46a3709453a958676a91628a473924857950215072410, (packedPaletteRows 7 0x4508228107202288434300e104d042)), (0x358a92638761204758744596a4975a426a916a314829a0123103870, (packedPaletteRows 5 0xbc005a102d008a2103048))] [exclude, exclude, exclude, exclude, color 0x96184273a54a26097988197a239588a7456457363710321061420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4116 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4116] treecertify2192_4116 (by decide +kernel)

private def treecertify2192_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x384a7589465052137769602a42a916908745715a4934a1123308720, (packedPaletteRows 6 0x2290114108a04450096210d082)) [(0x962412835a90543188a7129a53a9764580765764198871372062430, (packedPaletteRows 5 0xdc0028810430161041050)), (0x7398128740a6a23178994205645938467508516a497a51352064130, (packedPaletteRows 5 0x59006c2044808a204d048))] [color 0x7a55a6893809784a47314069981a2167508392570612263213540, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5086392476827a155647092a956790a45a3874969631123103820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4132 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4132] treecertify2192_4132 (by decide +kernel)

private def treecertify2192_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x40728613a7535974669a0785892a894650a3a2584199a1231102470, (packedPaletteRows 9 0x9a006c801e100a408d108688154208e0907042)) [(0x83965274a754a07167980655a938046283a9a285493931231102470, (packedPaletteRows 6 0x1b4009240690434808a2115082)), (0xa9329487a7606471556a0586842a5708934682534973412311029a0, (packedPaletteRows 5 0xb8049a4034820a4091082))] [exclude, color 0x6130a82917550476744758465a94a8650586342aa832132201370, exclude, exclude, color 0x9a4462538736292a570869a173109748678569148701235145320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4144 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4144] treecertify2192_4144 (by decide +kernel)

private def treecertify2192_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x53198a67402265077894a728624a89875314a096345641316053120, (packedPaletteRows 6 0x2740159003a044c840a4113204)) [(0x53a4629170226807a94942658785398179a45053847641316053120, (packedPaletteRows 5 0x118043a0224820a2405108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4162 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4162] treecertify2192_4162 (by decide +kernel)

private def treecertify2192_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x216475a4665329178933089a77a18698a764a752486980123304510, (packedPaletteRows 6 0x13400b9001a102482162415082)) [(0x382a8251456945a79586079834a6727916a4179346a740123301520, (packedPaletteRows 6 0x2b40114808a0445008a220b082)), (0x249a738266568917735504a399a872a7541816394a7830123104620, (packedPaletteRows 2 0x138009408))] [exclude, exclude, color 0x6284343786219a77a895803646557a694a9524873710123054210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4164 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4164] treecertify2192_4164 (by decide +kernel)

private def treecertify2192_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x58129032467635a046895872a465a89167503a79581721432019340, (packedPaletteRows 5 0x158048a4054810a404d082)) [(0x58629032467a3560497a189754659751a8603a78592781432012340, (packedPaletteRows 5 0x5a008a4045082a420d082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4168 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4168] treecertify2192_4168 (by decide +kernel)

private def treecertify2192_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3269aa9856584637796174a1a475570821498721493450213302860, (packedPaletteRows 5 0x5408990454412a2051082)) [(0x72835a93765246175a4982696458460a89751796453840123103720, (packedPaletteRows 5 0x7a00ac8015022a2115102)), (0x703a23194828792695765a82a765654083a948659a7561431104320, (packedPaletteRows 3 0x56801f0087102))] [exclude, exclude, exclude, exclude, color 0xa216423948651a74a87697a82786304593974a818710321063420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4176 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4176]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4176] treecertify2192_4176 (by decide +kernel)

private def treecertify2192_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2395801a34472680a598196a797a437a81254064795641326051230, (packedPaletteRows 4 0x5d001d0816410f204)) [(0x62539547a6430795a389406817a2160785219a963a78a1243102540, (packedPaletteRows 3 0x36010e420b120)), (0xa39614517557028682a0896457a52926703a916a937981234401350, (packedPaletteRows 4 0x3e0026401a4109120))] [color 0x6480471a68231957569758021972a90678aa9563a332134204610, color 0x84a375986690a25536a80432264065271a975a869212143107540, color 0x3214973a4759260982a186578948a571349658a46401236051320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93258a906495a71626807485491430678598a2355a16132742310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4226 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4226] treecertify2192_4226 (by decide +kernel)

private def treecertify2192_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x91285340a665126872738945a7944a96175073964a5a70123453620, (packedPaletteRows 8 0x8d001e400684034081a014482224091202)) [(0x352791638a591aa14274968946784785039a86a2975640132052310, (packedPaletteRows 4 0x5a102d020a4203108)), (0x937851207662a44862438795a4916451a9707163485a80123953620, (packedPaletteRows 4 0x3e004482224083120))] [color 0x2698645741a9291a72198557386478a356035746a510321063420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x839176a678051a184956a57497529834094538a76424236052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4288 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4288] treecertify2192_4288 (by decide +kernel)

private def treecertify2192_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x49a2875a063916028265879a4a7428634187a035746761135045320, (packedPaletteRows 6 0xb40134809a104d02268085210)) [(0xa633982525871a407960729685a1724587091346735961146035420, (packedPaletteRows 3 0x2601224807208)), (0x9415727862258a607a3a92016853a70a69435736745361341059420, (packedPaletteRows 1 0x9c00))] [color 0x46972a3a43805699548790237289a58716a367455a01123187620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4354 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4354] treecertify2192_4354 (by decide +kernel)

private def treecertify2192_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9240a2a35785374635749860aa8452709a857659413631123109720, (packedPaletteRows 2 0x230805410)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4356 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4356] treecertify2192_4356 (by decide +kernel)

private def treecertify2192_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a4452870768210581976a59256497386a40592a6382a1132047310 (packedPaletteRows 7 0x3610270095480aa102484264089202)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4360 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4360] treecertify2192_4360 (by decide +kernel)

private def treecertify2192_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x186a47365709a316345098a728459a508467697a421482321107630, (packedPaletteRows 4 0x8a404508228055208)) [(0x57a81314462839a09279a78a4265395784a61859764640231051320, (packedPaletteRows 3 0x3f001e8111208)), (0x783a94965606412717550826a5839a07158421874a9453132209730, (packedPaletteRows 2 0x238011480))] [color 0x9753827092a4506461a893834a13216489089a37a415127037250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4368 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4368] treecertify2192_4368 (by decide +kernel)

private def treecertify2192_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4296a6747151692040518463879aa23807599a53487871326053210, (packedPaletteRows 5 0xb8404c0215008e410d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4384 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4384] treecertify2192_4384 (by decide +kernel)

private def treecertify2192_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x20358589654a07716973a6446129a62748503967452871123403510, (packedPaletteRows 2 0x2b0095204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4416 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4416]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4416] treecertify2192_4416 (by decide +kernel)

private def treecertify2192_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x39682a75056982047a98374155248aa519674043756471263013920 (packedPaletteRows 1 0x13480)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4610 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4610] treecertify2192_4610 (by decide +kernel)

private def treecertify2192_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x205967187a13862597539a408861a7829a65a453896564123304210 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4612 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4612]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4612] treecertify2192_4612 (by decide +kernel)

private def treecertify2192_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4536827476674095a85908a2696a08a7134521534873a1132201460 (packedPaletteRows 1 0xbc00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4616 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4616] treecertify2192_4616 (by decide +kernel)

private def treecertify2192_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5187327449035697a61a08984a6176398a54925a647642132052310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4624 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4624] treecertify2192_4624 (by decide +kernel)

private def treecertify2192_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x28983a1646532a7a904578267a599307468aa548976561132204310 (packedPaletteRows 2 0x229011408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4672 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4672]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4672] treecertify2192_4672 (by decide +kernel)

private def treecertify2192_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x805a43673918255a87409629647a4389507a295a473a71132204510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4864 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 4864]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 4864] treecertify2192_4864 (by decide +kernel)

private def treecertify2192_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x652784a50338290597248167a7489a539a718063745a91246016320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5122 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5122] treecertify2192_5122 (by decide +kernel)

private def treecertify2192_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x489a2736671247958653584095248a95a816793146aa50123103720 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5124 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5124] treecertify2192_5124 (by decide +kernel)

private def treecertify2192_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7248036aa46193789782a9501645853194a735729a8541652012360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5128 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5128] treecertify2192_5128 (by decide +kernel)

private def treecertify2192_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa934786967261a45485728a8561995483071135a479510312203460 (packedPaletteRows 3 0x3e400b0815804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5136 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5136] treecertify2192_5136 (by decide +kernel)

private def treecertify2192_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x85975a83077145264294086a216939a8705143695a7641324013520 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5152 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5152] treecertify2192_5152 (by decide +kernel)

private def treecertify2192_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa8458729566837351743a29297641976458093a541664012310a520 (packedPaletteRows 1 0x15804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5184 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5184] treecertify2192_5184 (by decide +kernel)

private def treecertify2192_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52a6936424870685a3482971957a687915407a18435470123351620 (packedPaletteRows 2 0x2b4013900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5248 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5248] treecertify2192_5248 (by decide +kernel)

private def treecertify2192_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2974865715084686a05a294a459347805a966291478963132102730 (packedPaletteRows 1 0x5a00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5376 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 5376] treecertify2192_5376 (by decide +kernel)

private def treecertify2192_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x85574612763920a524909a8439a6570478a66783415a81213306120 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6148 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 6148]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 6148] treecertify2192_6148 (by decide +kernel)

private def treecertify2192_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x647523840a729585641a7099285a36910875539a768a71234014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6208 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 6208]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 6208] treecertify2192_6208 (by decide +kernel)

private def treecertify2192_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8345566774a290a98361087927a30648752a5192a64271231041530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6400 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 6400] treecertify2192_6400 (by decide +kernel)

private def treecertify2192_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3654a9752a803669704a17897584430869258162453a81231201670 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6656 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 6656]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 6656] treecertify2192_6656 (by decide +kernel)

private def treecertify2192_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7643298504326796a54a7812958a357109866845a19a71234015320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_7168 : Classical.choose (branch_form_goal 1 3 [140, 672, 2192, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 672, 2192, 7168] treecertify2192_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192 : Classical.choose (branch_form_goal 1 4 [140, 672, 2192]) := by
  apply from_cover_form_goal 1 3 [140, 672, 2192] [2308, 2368, 2564, 2624, 2816, 3076, 3136, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 672, 2192] [2308, 2368, 2564, 2624, 2816, 3076, 3136, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 2308])).mp certify2192_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 2368])).mp certify2192_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 2564])).mp certify2192_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 2624])).mp certify2192_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 2816])).mp certify2192_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 3076])).mp certify2192_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 3136])).mp certify2192_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 3328])).mp certify2192_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4114])).mp certify2192_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4116])).mp certify2192_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4132])).mp certify2192_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4144])).mp certify2192_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4162])).mp certify2192_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4164])).mp certify2192_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4168])).mp certify2192_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4176])).mp certify2192_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4226])).mp certify2192_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4288])).mp certify2192_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4354])).mp certify2192_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4356])).mp certify2192_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4360])).mp certify2192_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4368])).mp certify2192_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4384])).mp certify2192_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4416])).mp certify2192_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4610])).mp certify2192_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4612])).mp certify2192_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4616])).mp certify2192_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4624])).mp certify2192_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4672])).mp certify2192_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 4864])).mp certify2192_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5122])).mp certify2192_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5124])).mp certify2192_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5128])).mp certify2192_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5136])).mp certify2192_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5152])).mp certify2192_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5184])).mp certify2192_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5248])).mp certify2192_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 5376])).mp certify2192_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 6148])).mp certify2192_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 6208])).mp certify2192_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 6400])).mp certify2192_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 6656])).mp certify2192_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 672, 2192, 7168])).mp certify2192_7168 ht

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x75a415263649386133278a5192879aa649758035764981021047620, (packedPaletteRows 5 0xb4205a044484124115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x258317a2346378791a92830458746aa6598791a4756640162052130 (packedPaletteRows 4 0x5e002d020e4113202),
    shareMany (0x3a278a8995714356741962a58456947368a08325697651012042310, (packedPaletteRows 3 0x17002a8045202)) [(0x976253247321388a9a15708964655a897634398a642681012057310, (packedPaletteRows 2 0x1e8055210)), (0x5698643a821a272857a138549456a25798603792a56471013063210, (packedPaletteRows 2 0x278011202))] [exclude, color 0x532a79868317a4a26175049346595687aa6439289421013056210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2684752945391a718678a59543769a3648508a53924a11021064270 (packedPaletteRows 5 0x58046a101d011a8047208),
    shareMany (0x72143835a94a125a58671948796552479860968a573691023043210, (packedPaletteRows 5 0x7a002a015484124109202)) [(0x36a982379114a958723a56427548749185604865a79a51023063120, (packedPaletteRows 4 0x6e003502164109202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8623a146457a827382915074a394754a87965375936961021031820 (packedPaletteRows 2 0x1a840d408),
    share 0x2376912491865374aa35708965a964587a9449a8612641032052130 (packedPaletteRows 2 0x2b0207408),
    share 0x40a665391871087928964172a546934a7560273a695a81352204310 (packedPaletteRows 1 0xb900),
    share 0x7631291487a09395a246a8148576349a85678a65429560132204310 (packedPaletteRows 1 0x15402),
    share 0x371789982a51846465a32975297815684790934a768642013053120 (packedPaletteRows 1 0x15804),
    share 0x8a49569224387472a61780329231799753814a63754341056016520 (packedPaletteRows 1 0xb900),
    share 0x29879542a51706563a82906544a579641873186a947740312382150 (packedPaletteRows 0 0x0),
    share 0x3528869327149248767310a595465924a7189a7583474106301a260 (packedPaletteRows 1 0x15a00),
    share 0x4567a1093761425879346813458a7a6835408316475982021a53720 (packedPaletteRows 1 0x3900),
    share 0x7256234aa58a49531780624487619501876a8637459a41023913520 (packedPaletteRows 2 0x1b4013804),
    share 0x1268925876017a50357a49889463940578264798651563231104230 (packedPaletteRows 2 0x2b4015804),
    share 0x4a57352969450167889340a6278249086745913a487081213673120 (packedPaletteRows 0 0x0),
    share 0x7a98841a6253622695709846453142937a565826743a91018057210 (packedPaletteRows 0 0x0),
    share 0xa345837462705796219405885a2904965837961754a781321061320 (packedPaletteRows 0 0x0),
    share 0x29578aa58a72364a6130945476356408937283914677210214618a0 (packedPaletteRows 0 0x0),
    share 0x5672a978492345623610587a38578527419a67a845998103601a430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [140, 672, 4288]) :=
  from_hybrid_multiple_tree 1 4 [140, 672, 4288] tree4288 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6573a18896547a7a4a1259436384524236789092768281021031750 (packedPaletteRows 4 0x9c40260116900b420),
    share 0x34a9287a89732525a610837a98754642987576a5294560131104230 (packedPaletteRows 1 0x9480),
    share 0x4026a1968a17292689580214746557384096894576a79133250a310 (packedPaletteRows 2 0x131015480),
    share 0x594768383510a73672746917a893682954a3136a458490221108570 (packedPaletteRows 5 0x158809a404d082a8113402),
    share 0x694a7838532a16a6421459087978a53857691a65743541024013620 (packedPaletteRows 1 0x7804),
    share 0x5934765738238647921a04596819a7a6348765724a8960112205310 (packedPaletteRows 0 0x0),
    share 0x549618583790467a6029745138a34760389a6539478381212205610 (packedPaletteRows 3 0x56802b100b804),
    share 0x6754a4673823952a393264836a584158706aa178465850112207130 (packedPaletteRows 0 0x0),
    share 0x54989767381046a02a7153682a47369085746315498471221508920 (packedPaletteRows 2 0x2b1015804),
    share 0x384753692795a5871a04639695a884029a6594a2768562131104230 (packedPaletteRows 0 0x0),
    share 0x2995342843a1693655273168a78a935867406a78549a81012072430 (packedPaletteRows 0 0x0),
    share 0x960573432531847a80659744891564239058a426893891217706210 (packedPaletteRows 0 0x0),
    share 0x27545495290748a031a26899a764890176546381457a81323601520 (packedPaletteRows 0 0x0),
    share 0x04574835a9075a14827361973a943965a840613845a961221803520 (packedPaletteRows 0 0x0),
    share 0x453a8a7443792965270486a86a913609287165172a9781035215340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [140, 672, 4416]) :=
  from_hybrid_multiple_tree 1 4 [140, 672, 4416] tree4416 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 1 4 [140, 672, 7168]) :=
  from_hybrid_multiple_tree 1 4 [140, 672, 7168] tree7168 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 672] [2128, 2192, 4288, 4416, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 672, 2128])).mp certify2128 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 672, 2192])).mp certify2192 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 672, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 672, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 672, 7168])).mp certify7168 ht
