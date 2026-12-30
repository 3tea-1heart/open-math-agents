import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2128] [2564, 4168, 4240, 4360, 4384, 4624, 6272])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2128] [2688, 4132, 4226, 4354, 4368, 4610, 4616, 4864, 6400])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2128] [2816, 4116, 4164, 4256, 4416, 4640, 4736, 6148, 6656])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 2128] [2308, 4114, 4144, 4162, 4288, 4356, 4612, 4672])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [2128])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 2128] ([2564, 4168, 4240, 4360, 4384, 4624, 6272] ++ [2688, 4132, 4226, 4354, 4368, 4610, 4616, 4864, 6400] ++ [2816, 4116, 4164, 4256, 4416, 4640, 4736, 6148, 6656] ++ [2308, 4114, 4144, 4162, 4288, 4356, 4612, 4672])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] ([2564, 4168, 4240, 4360, 4384, 4624, 6272] ++ [2688, 4132, 4226, 4354, 4368, 4610, 4616, 4864, 6400] ++ [2816, 4116, 4164, 4256, 4416, 4640, 4736, 6148, 6656] ++ [2308, 4114, 4144, 4162, 4288, 4356, 4612, 4672]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2564, 4168, 4240, 4360, 4384, 4624, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2688, 4132, 4226, 4354, 4368, 4610, 4616, 4864, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2816, 4116, 4164, 4256, 4416, 4640, 4736, 6148, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2308, 4114, 4144, 4162, 4288, 4356, 4612, 4672])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 2128] ([2564, 4168, 4240, 4360, 4384, 4624, 6272] ++ [2688, 4132, 4226, 4354, 4368, 4610, 4616, 4864, 6400] ++ [2816, 4116, 4164, 4256, 4416, 4640, 4736, 6148, 6656] ++ [2308, 4114, 4144, 4162, 4288, 4356, 4612, 4672])
    [0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 2128])).mp certified ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2564_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x69287310958493375a85607472a564a60986845aa914321021370,
    color 0x4a51564688910a936874735a729a3576228a93763601324024810,
    color 0x9058a464828190345635027969a73705676915a8a611342237140,
    color 0x8a3439250756088a7405696398101a957921574a2a16422713460,
    color 0x9384a1704560759281649357285647258407398aa416123023160,
    color 0x47935476836a75a18318409682519962526a9587a601324024310,
    color 0x93268130594a646759576081a97a5472972a91538514123023460,
    color 0x940a58758a3963586450237a27615762018394766a12413102450,
    color 0x5893475626408a9167a7826589a74a9834231a791603211023450,
    color 0x41305749856206789456737983aa89710621a5985623214014230,
    color 0x4286574289395a28147056a659779a6383a687595603124014320,
    color 0xa0247a835849a6293479082535862435086457639516711107420,
    color 0xa82429647938091865076584157a6a47954179a24933512012360,
    color 0x732a540398175579846270814568a90354682739a511642062310,
    color 0x45259a348697013586a857a83616425a991748a27602137012430,
    color 0x925a6369046985474708a3a982580436538754a27513211102690,
    color 0x4125476185a9381536490a59a67a58927876a9357602314034210,
    color 0xa3538985423602681305a7949a745740856924a865172110a7230,
    color 0x9568232aa8793135790685749a53740697a916428a44211102350,
    color 0x451574a66973434a95a6872658a782065938a7528602311102340,
    color 0x675a274808a694373904252a98480136aa3496589811275502170,
    color 0x53a4568789326871705294692849716a8149367a4602315105320,
    color 0x6838544967a73195568094127a80125879a56832a524316012340,
    color 0x4854683062715a892a9653a3295791a6056471989602314134720,
    color 0x4a085287265305381937945a6437a78a92049a869a12611067230,
    color 0x827628650a4939573a58607447a58a7893914852a714312012360,
    color 0x542470976485a769a839a805367a890468a634910613122213450,
    color 0x98a69723730593861a436746a285706481a587426a05211142530,
    color 0x5a24a769870915370985249438a78146332168574713265602190,
    color 0x6795a8153762896749038535419570846a4629518903122241730,
    color 0x4359145684a621a99a086527a19893047a4768237603215523410,
    color 0x825376945a05276436108aa98730a978541985676513421021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3200 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 3200]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 3200] treecertify2564_3200 (by decide +kernel)

private def treecertify2564_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x782410834647393268a75064a59789a60786857a5a19321021340,
    color 0x42a893578637405a63441698764a5578218256a79601321021340,
    color 0xa304579865a4614825609843897a367052513a879611322207140,
    color 0x72348954168057792a3670a67918a096559a32480a11423563410,
    color 0x403822914607552618985467758646758904a973a513123903120,
    color 0x4826a354735897a948164705a7896956a92136a85601321021340,
    color 0x4986225096578a265413047887957a09675186490631321431520,
    color 0x96359a85a3086258a30143974a6198075469a2457514122201830,
    color 0x421355837640983a64a982a5692694875948a6515601231021430,
    color 0x7692093889a3086907564334756a041784518a795811322274160,
    color 0x4692658a915a2879374065832a615876974591385601324034120,
    color 0x9403a794759a2862752086393a5465790a4376456412611103720,
    color 0x592647a57430861973057864a71598a5913a49528932412012370,
    color 0x4138958467a508457306792aa63a5041872146855623217012430,
    color 0x53a94875701466987350919235806854718762948721231402630,
    color 0x6046397824075a929625a8a5349598a4078531648a12716103720,
    color 0x7394849546058a371270a9673580587464617258a821231061430,
    color 0x8694254a75309518a74298033762808564797846a713211062530,
    color 0x40793574a986214689830562a3768a574957184a5622311103920,
    color 0x4327754a15689a649196388715a68405a9a836455601322203410,
    color 0x4953750a340696432370858a4750198746528479a912612812630,
    color 0x4326859a57196137105a487a486674a59a4753865601322204310,
    color 0x432954a075196187185a6369a487569a05a678348601322234710,
    color 0x436a8086a0979562a01743529a30587461a637599621321751820,
    color 0xa89405a24970338a7626358953168758a10537646412614015720,
    color 0x4615758425079a924636a928839a68a579a863455602311103420,
    color 0x457465430579217628a09875a6889564336819429623211103470,
    color 0x96714a508074359367806a37a29085647169a254a723211482530,
    color 0x3297a56348a079480a5396738568965a765184925612412012430,
    color 0x8340963a6a0657981098427a539076845a6125475a21231471630,
    color 0x425a598a60493541350968a986514896a6841a327602312132450,
    color 0x926885a435051a37056794871961a0968739a6824632712012350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3328 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 3328]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 3328] treecertify2564_3328 (by decide +kernel)

private def treecertify2564_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a98462a7814630759738a07564546180639588293a2a1122501370, (packedPaletteRows 8 0x4c803e202a8115404991024501220930a0)) [(0x85a7a31234686709a28365065749457803457824893471122901360, (packedPaletteRows 6 0x178015300a89054422a208d048)), (0x4958271368a4a80633678906574749a50347587a954591122201360, (packedPaletteRows 6 0x1b10134409a0244820a2415044))] [color 0x74183a615894a5073368a075646a9287948834799421521201360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4114 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4114]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4114] treecertify2564_4114 (by decide +kernel)

private def treecertify2564_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x39418a2929544730aa35766758458a69a3617164352650217012390, (packedPaletteRows 8 0x8c804d0822600320888a04448222049048)) [(0x513424a3064772508986725869467a946891a915367873215013240, (packedPaletteRows 5 0x340899101440aa1055042)), (0x40551364369a7a024a479886723673893586829a735279211105a40, (packedPaletteRows 6 0x16500b20889010c4806204d048))] [exclude, exclude, exclude, color 0x5733045a64882930a499763896187174618627a5472a215015230, color 0x5139345668a65a82491978452a874709aa4219834706123023150, exclude, color 0x3641a894923975308967557684a4634817185642a820217012390, exclude, exclude, exclude, exclude, exclude, color 0x43a2178a7430458573989a2159468657472598149560231102730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4116 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4116]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4116] treecertify2564_4116 (by decide +kernel)

private def treecertify2564_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x38492536a69562a70a798058a765714860497148293471213013250, (packedPaletteRows 6 0x2380158809904542096090d042)) [(0x423a054936575632a78a97948068a137860a9167285671214014230, (packedPaletteRows 5 0xb240a9011c24160913042)), (0x4239a546068557a82972a7530968a1736908614379a371214014250, (packedPaletteRows 5 0x159002a01448216090d042))] [exclude, exclude, exclude, exclude, color 0x5237345964a63286799a5034a718996a8418a2766701215015230, color 0x613a4680524346079158573a64485795380a7358872721a01a240, color 0x4736543862456870859a057a94a1496a8a1987323721215012640, color 0x4236693351a8645079a447989814aa893a5817261705216023540, color 0x5239651149578614a83467098a742895a7638a924706213023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4132 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4132]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4132] treecertify2564_4132 (by decide +kernel)

private def treecertify2564_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x43a7a593061597418628a56075897a24607882a4963671123023450, (packedPaletteRows 6 0xf800988079015441160913044)) [(0x658734292a344107695a80657a628904657897815a3891321a03420, (packedPaletteRows 6 0x17800b40879041c42261049042)), (0x69502841431a8065768a939767a531386975a739548591422203410, (packedPaletteRows 6 0x26810f20828814430220915042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x61a32548530674953648194798550684778691259402132271630, exclude, exclude, color 0x94625838437a49756a580669a7130a547a1495835801122213460, color 0x78a247a565189046595708a356709347642987a39831122013450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4144 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4144]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4144] treecertify2564_4144 (by decide +kernel)

private def treecertify2564_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x73a5951aa8695607842714836096278407285a94327291123043160, (packedPaletteRows 8 0x3e002ca022440b21059044c422620950a0)) [(0x4a17269a3a650657974815304866893404185758749851322203160, (packedPaletteRows 7 0x55082a8215408aa023c820a24130a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4162 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4162]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4162] treecertify2564_4162 (by decide +kernel)

private def treecertify2564_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x32449538765387a98761a609423a9573a69516a2857570211102830, (packedPaletteRows 7 0x4e400a810928049102482124053102)) [(0x3147652426857693438798930a5a5938a816961a72457021401a230, (packedPaletteRows 6 0x6810f210790434481a21050a0)), (0x58432354962aa697719a3437086a61737689195842a670215015230, (packedPaletteRows 4 0x8e004e20228105120))] [color 0x573134686475408a9653425a0761a238716a39788729215012940, color 0x5147435663a9501629a584732a8976879972186a8703124024150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4164 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4164]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4164] treecertify2564_4164 (by decide +kernel)

private def treecertify2564_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x51442395a65927a09687303a8757167806a98a34296673214014250, (packedPaletteRows 7 0x56200684034041a0124840a2411082)) [(0x3a462513867480751389a09a634598904a75765a918574122206130, (packedPaletteRows 6 0x2b8011880790114480a20430a0)), (0x50372465169a8973354988a01567389430a7618a74347a122201950, (packedPaletteRows 4 0x791034808a2405102))] [exclude, exclude, exclude, exclude, color 0x64837341a9059867a85480765275a6a195261743a502213123480, exclude, exclude, exclude, exclude, exclude, color 0x34aa63448687557a96809572968150a466251a437502213123480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4168 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4168]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4168] treecertify2564_4168 (by decide +kernel)

private def treecertify2564_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7a489a528645306a29a730193543851460475826897451122701630, (packedPaletteRows 9 0x13900aa0855022a809124089101c82262113104)) [(0x48652a58347093763769891035473a14604857a9658a51122201630, (packedPaletteRows 4 0x8e004502164105120)), (0x5137042a6483856749683a645076a3748790a3513a9972215012840, (packedPaletteRows 3 0xd08068103404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4226 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4226]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4226] treecertify2564_4226 (by decide +kernel)

private def treecertify2564_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x415653a46497630a827938576a98643728a9932871a270125015360, (packedPaletteRows 4 0x1a100d022a410b102)) [(0x524183676199740a683a4a852a961243987675a4863370215025410, (packedPaletteRows 4 0x8c801500864411108)), (0x31595461687298a36738146728a49673049aa253978470215025310, (packedPaletteRows 2 0x68115202))] [exclude, color 0x5837463654495206218778599a678174614a9863a702213013450, exclude, color 0x95a2698317a6378346892567a4984307a321a4564710512052390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4240 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4240]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4240] treecertify2564_4240 (by decide +kernel)

private def treecertify2564_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x47515329643637088a73a5609968a5014968a948527872217014230, (packedPaletteRows 4 0x69200c8206404b104)) [(0x5134346864579a50a37076285a519268041a827a364972217018350, (packedPaletteRows 4 0x1a0124820e2807104)), (0x97a8268953a043199634057683574656a879614587aa71122205130, (packedPaletteRows 3 0x490224105102))] [exclude, exclude, color 0x54384596250a76876a78430991391048616a84926723217012530, exclude, exclude, exclude, exclude, color 0xa6326037a998a107845a6334756497368516937479011222851a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4256 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4256]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4256] treecertify2564_4256 (by decide +kernel)

private def treecertify2564_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4139354262594728a67673a817589a8a0549a678415570123013420, (packedPaletteRows 5 0x340899103484264047102)) [(0x3458743961785a623589a403729a13576918a618572170214024530, (packedPaletteRows 4 0x4a01348822410f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4288 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4288]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4288] treecertify2564_4288 (by decide +kernel)

private def treecertify2564_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x86459523a280a18427a49719308a836949063534576911721075420, (packedPaletteRows 5 0xdc003c4035201a840b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4354 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4354]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4354] treecertify2564_4354 (by decide +kernel)

private def treecertify2564_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa8308252674496a57a31950768465897408916a4382943211102350 (packedPaletteRows 1 0x15880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4356 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4356]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4356] treecertify2564_4356 (by decide +kernel)

private def treecertify2564_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x957386746187293a291a308a295465a304866a29784821512056310, (packedPaletteRows 4 0x4c402d00925007202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4360 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4360]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4360] treecertify2564_4360 (by decide +kernel)

private def treecertify2564_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x84155366a799a70426385240938a950576487914825a41231021630, (packedPaletteRows 2 0x1b1009408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4368 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4368]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4368] treecertify2564_4368 (by decide +kernel)

private def treecertify2564_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x967082654a349a3734630879528795a450767594862861211102430 (packedPaletteRows 3 0x2e201a810b280)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4384 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4384]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4384] treecertify2564_4384 (by decide +kernel)

private def treecertify2564_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4139596267aa7882479358a01765295486a7a834519670123013420, (packedPaletteRows 3 0x2620068105280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4416 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4416]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4416] treecertify2564_4416 (by decide +kernel)

private def treecertify2564_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x423359686470892575489a73406615749a06156a278571213013240 (packedPaletteRows 2 0x231005420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4610 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4610]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4610] treecertify2564_4610 (by decide +kernel)

private def treecertify2564_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x297452a38465a39083965658074687013879a857942791412012360 (packedPaletteRows 1 0x7880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4616 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4616]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4616] treecertify2564_4616 (by decide +kernel)

private def treecertify2564_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x87529a1a3293485619a8737464873a5067486154892970211602530 (packedPaletteRows 2 0x2b100f402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4624 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4624]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4624] treecertify2564_4624 (by decide +kernel)

private def treecertify2564_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3250437964aa68207585846794a69589a760713829a671213013240 (packedPaletteRows 1 0x13880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4640 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4640]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4640] treecertify2564_4640 (by decide +kernel)

private def treecertify2564_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35415a88679273a83247963a52356960457846795a2970211106430 (packedPaletteRows 1 0x11880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4672 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4672]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4672] treecertify2564_4672 (by decide +kernel)

private def treecertify2564_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x513248a6940397648733a6025a6738976a187215469870215512430 (packedPaletteRows 1 0x3408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4736 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4736]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4736] treecertify2564_4736 (by decide +kernel)

private def treecertify2564_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa425896a43904516738508674659a707165973591a2892312102340 (packedPaletteRows 2 0x138009408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4864 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 4864]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 4864] treecertify2564_4864 (by decide +kernel)

private def treecertify2564_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64089724837389517a5125086932934a95a08443567a51126604120 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5122 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5122]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5122] treecertify2564_5122 (by decide +kernel)

private def treecertify2564_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4571364968589a275a67264053837895a397a398462270211104a50 (packedPaletteRows 1 0x13880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5124 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5124]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5124] treecertify2564_5124 (by decide +kernel)

private def treecertify2564_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa30285734798946a463a590a18764554309668591347911222013a0 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5128 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5128]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5128] treecertify2564_5128 (by decide +kernel)

private def treecertify2564_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x45723949678865131436aa745589a4635078a168579370122209140 (packedPaletteRows 1 0x13880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5136 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5136]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5136] treecertify2564_5136 (by decide +kernel)

private def treecertify2564_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7508671286739854635509234a859643a0766234978931211402750 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5152 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5152]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5152] treecertify2564_5152 (by decide +kernel)

private def treecertify2564_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4a87913985a60469187549203264a5075846185427aa53211062730 (packedPaletteRows 1 0xf900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5184 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5184]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5184] treecertify2564_5184 (by decide +kernel)

private def treecertify2564_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x453934765734a828a136290a4a78698650971968725570211126340 (packedPaletteRows 1 0x13900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5248 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5248]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5248] treecertify2564_5248 (by decide +kernel)

private def treecertify2564_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3475426836a02913a754783a9a95839167805219786870214614230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5376 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 5376]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 5376] treecertify2564_5376 (by decide +kernel)

private def treecertify2564_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x85a5418349413076298095671279a66207483a67984461325025310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6272 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 6272]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 6272] treecertify2564_6272 (by decide +kernel)

private def treecertify2564_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8469a0534457063a968715894a7249927850268573a561321021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6400 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 6400]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 6400] treecertify2564_6400 (by decide +kernel)

private def treecertify2564_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x424396597a401336184508719756a808697a97a5864861322205310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_7168 : Classical.choose (branch_form_goal 1 3 [140, 2128, 2564, 7168]) :=
  from_hybrid_multiple_tree 1 3 [140, 2128, 2564, 7168] treecertify2564_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564 : Classical.choose (branch_form_goal 1 4 [140, 2128, 2564]) := by
  apply from_cover_form_goal 1 3 [140, 2128, 2564] [3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6272, 6400, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [140, 2128, 2564] [3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 3200])).mp certify2564_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 3328])).mp certify2564_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4114])).mp certify2564_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4116])).mp certify2564_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4132])).mp certify2564_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4144])).mp certify2564_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4162])).mp certify2564_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4164])).mp certify2564_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4168])).mp certify2564_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4226])).mp certify2564_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4240])).mp certify2564_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4256])).mp certify2564_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4288])).mp certify2564_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4354])).mp certify2564_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4356])).mp certify2564_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4360])).mp certify2564_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4368])).mp certify2564_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4384])).mp certify2564_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4416])).mp certify2564_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4610])).mp certify2564_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4616])).mp certify2564_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4624])).mp certify2564_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4640])).mp certify2564_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4672])).mp certify2564_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4736])).mp certify2564_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 4864])).mp certify2564_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5122])).mp certify2564_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5124])).mp certify2564_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5128])).mp certify2564_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5136])).mp certify2564_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5152])).mp certify2564_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5184])).mp certify2564_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5248])).mp certify2564_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 5376])).mp certify2564_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 6272])).mp certify2564_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 6400])).mp certify2564_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [140, 2128, 2564, 7168])).mp certify2564_7168 ht

private def tree4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5327894837a579a0a41568560921a60a92148764783691213023450, (packedPaletteRows 5 0x7c004c8025081e4413120)) [(0x59837143a65260876a4518056927890a462987297a3724213103450, (packedPaletteRows 6 0x278007a00ac024d082a6003104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x578921354743650861a95a67837a4a9867233218649860211023450, (packedPaletteRows 5 0x13a004c023d081e8055220)) [(0x792a365348127804845a7567287154a126984698a531a0213093470, (packedPaletteRows 5 0x13c003d0036400ea00d120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x649377439824a06781a8065926810512894797a2153125213503460, (packedPaletteRows 4 0x3d005601128055202)) [(0x5a3864923a12047541a9506826980485196719a5483687213703420, (packedPaletteRows 4 0x3e0055042a8087300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x304576798a2330a64a627752348985658a47306458a981211105620, (packedPaletteRows 3 0x56202a8415204)) [(0x4580637a7942094532596634287a388a97564068379971211108520, (packedPaletteRows 2 0x178015804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x843a94a31a058796574199506729877264a876284a3650213123490, (packedPaletteRows 3 0x1f00231015210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4389a6a36201407aa785465729611754296881745637502132834a0, (packedPaletteRows 6 0xf8013a005a024ca0264413202)) [(0x9628a74974a2506818456075235a059387a65761348a83211103420, (packedPaletteRows 3 0x3700131009220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa98643297542058657903a78263539a04785578a349871211103420, (packedPaletteRows 6 0x1340158804a4034841a408d202)) [(0x74a592636384508727a092756389950a46833765948a61211103420, (packedPaletteRows 3 0x27001f0091480))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3029549a651448394852a860723a787a56109476859971213306520 (packedPaletteRows 2 0x1b1015804),
    share 0x94353491186957a468a75806572186a728497a48263570213203410 (packedPaletteRows 1 0x15402),
    share 0x6379482372a504a618273968a465536708949581437840211195320 (packedPaletteRows 2 0x170095480),
    share 0x64978a160364580774878a392395a42376903a29546951211023480 (packedPaletteRows 1 0x11900),
    share 0x432a76438a86955948180759269a19520a76a751643950213123480 (packedPaletteRows 3 0x1f001b2009804),
    share 0x8439611267a49867549908752815045a2786a9684535a3213203410 (packedPaletteRows 1 0xf420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x49762a388471604558379015936a960a59489541687651322201430 (packedPaletteRows 0 0x0),
    share 0x435726538a04a68a9750718366897890154a9164785651322201430 (packedPaletteRows 0 0x0),
    share 0x7a47585639904a24398061375867940a2578815a279a81321201430 (packedPaletteRows 0 0x0),
    share 0x835794295a4087a263401368562a460529877a81659651321701430 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4168 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4168]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4168] tree4168 (by decide +kernel)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x394072a3a346057948a67785976284a926483059834861211102370, (packedPaletteRows 3 0x2e0126810b240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x587323649a7495086318556749285a4193a814a9362762016012350 (packedPaletteRows 3 0x4700228055202),
    shareMany (0x9482732459a7360435176658479a641398a71a867928a5012012350, (packedPaletteRows 3 0x16801b0089402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8524647293736a0843691376a987a71894567856412911052052430 (packedPaletteRows 3 0x17002b008b408),
    shareMany (0x1640598273a08972916a6582574698746530893a571563421104320, (packedPaletteRows 2 0x2b008d402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4739921378a60859347a5547859264a8204796a86398a1211602350 (packedPaletteRows 2 0x2880f408),
    share 0x4a9253247657369a17983576494a78510468681a4528a3012012370 (packedPaletteRows 2 0xaa015420),
    share 0x82a59732476a83496978358644a5391406574695a72561012012380 (packedPaletteRows 3 0x17001f2007804),
    share 0x274a982331885609374925656914398567a46a745384510120a2310 (packedPaletteRows 3 0x3f001e8115402),
    share 0x413897212a46a589651576427948754209386853942593016082310 (packedPaletteRows 2 0x2b0083408),
    share 0x732a39864607598a347597657264a94628509158a34451211802370 (packedPaletteRows 2 0x28807404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x756493a5642513478972a3a81a296868094548179a6371023016420 (packedPaletteRows 0 0x0),
    share 0x34535667886a93284a9a173a9735452980769124a75671021021430 (packedPaletteRows 0 0x0),
    share 0x34931467586309452a3a95728765752a849659674a1671021021430 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4240]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4240] tree4240 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x683a97005275a389965a37065845863412607943672a7121a912350 (packedPaletteRows 4 0x8e002601228411404),
    share 0x38a587357299486a1379670658454726a35969a1352a60211102370 (packedPaletteRows 4 0x4c402510228411402),
    share 0x584832992757035413678586494839a246574671392a60611102380 (packedPaletteRows 1 0x5880),
    share 0x496957413a2640a7569805964168082a3917a3184525a3215802360 (packedPaletteRows 2 0x130093402),
    share 0x7268a8532a9748a531780675494545372a6914a3692540611102380 (packedPaletteRows 1 0x7880),
    share 0x6a3724a85094375897a7068947563920681546391a29a2114102370 (packedPaletteRows 3 0x45082a8215404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x137467a954262980a5697563084857915a873a82659872413013240 (packedPaletteRows 0 0x0),
    share 0x13746239504a58a72843597066879586021a5a19738872413019240 (packedPaletteRows 0 0x0),
    share 0x83526564975a9039178074a25a32941508a61678a49a72417016820 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4360]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4360] tree4360 (by decide +kernel)

private def tree4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x54287602a37953a0a6970586461a9703725419845628413189123a0 (packedPaletteRows 3 0x5620129009408),
    share 0x243a95386243967a659607854972a47825395a94782a50111102360 (packedPaletteRows 3 0x270023100f408),
    share 0x764a9763529053a497a905864857a63028574a83762582111102390 (packedPaletteRows 1 0x7880),
    share 0x234895463977068223572894a2698a69357498a7436560111104320 (packedPaletteRows 2 0x2b0095408),
    share 0x25a8342379a6827588076544365aa6837429629a473740111103250 (packedPaletteRows 2 0x178013480),
    share 0x372a945568563a9735087946a987a7342086483a792982111102350 (packedPaletteRows 1 0x1410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x13845490681a93047599567a2627a86a87407a26358572315026310 (packedPaletteRows 0 0x0),
    share 0x148365236324808a70759866a937a597062356179a4972414015280 (packedPaletteRows 0 0x0),
    share 0x039485a9187364a76620374419757684503936a2895972112502810 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4384 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4384]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4384] tree4384 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x269a12743713a6855365987698577583604a5324a168a1042402190 (packedPaletteRows 1 0xf804),
    share 0x972685923980261837a0a5672548046739588461759563411104320 (packedPaletteRows 1 0x15804),
    share 0x264a37672658098a196940778a240523874a9471832183511052360 (packedPaletteRows 1 0x15900),
    share 0x793a432a880956a3169794595a8445203786685273a541211602390 (packedPaletteRows 0 0x0),
    share 0x636241a3598507868537a89167a569743a95941573a471022201360 (packedPaletteRows 0 0x0),
    share 0x435947389568a71a62528a3a97628604539775a1394372011104520 (packedPaletteRows 0 0x0),
    share 0xa3627849a64893964327851259a745036a89785461a371021105420 (packedPaletteRows 0 0x0),
    share 0x62375648a947133a1456a197389a45936078a548763571022208410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4624]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4624] tree4624 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 4 [140, 2128, 6272]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 6272] tree6272 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2564, 4168, 4240, 4360, 4384, 4624, 6272])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 2564])).mp certify2564 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4168])).mp certify4168 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4384])).mp certify4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 6272])).mp certify6272 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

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
    branch [
    color 0x8426807390a4726356758458976963145a0a4267a411322591380,
    color 0x42134798390a6a5745a683972a5546872a8756415601321021430,
    color 0x67326a809714457990a4388a49346085741957865813122206130,
    color 0x56349a409417a8620758815767950284627689a39713123203410,
    color 0xa842a9150685914730854a7a69406431789698376713522203150,
    color 0x46527a7a49679a84129086938a2586437341697a8601231031420,
    color 0x428360a79049547818546a47965928a30a3157897651321021340,
    color 0x431a480975a7683594560a8a69365120897597685622314014230,
    color 0x457346145696298538a18725325869047a9174869601321027430,
    color 0x43201964570a78958a7671a9885743a90a8956345612312042310,
    color 0x4365994139a864a75863852a7758a46202647a811601321025430,
    color 0x3709a6453876a7539426585967a250836973529a8612411102340,
    color 0x4a197457639387456328098657a5184672946a859602312012430,
    color 0xa5259380a763874a09364546546a0831767431927412812102850,
    color 0x6a07563468778a1409868946a9378a05412543974725211102560,
    color 0x4038966470836721970478451867049535926438a912152532610,
    color 0x2519476789a4860864a7a98627645a03983a79416431351051320,
    color 0x46053592640283167389455946886a7354042736a517211087290,
    color 0x45259470a86864911a9683a86315349a76987a353601322205410,
    color 0x485aa93640864137935708a6905284796759861a1621321025430,
    color 0x4a39578346a641a257839862725984076765841a1601321205430,
    color 0x534661a809463720875497416864a0759792583a04123125a2310,
    color 0x731882596a67390a967249527690a7354976a4855624311104320,
    color 0x3a480574959472179608825a697480a657618a346421621051320,
    color 0x745798a78046318226a30484293035649783a7653412511065720,
    color 0x47149652863695a8280973a492756897a87354a63603211104520,
    color 0x7257098603735914405968645a481096793861426912312482350,
    color 0x6825574398618a736384a64973a97605292314577304211102580,
    color 0xa987580a859537352904643a7743a01682961a374812162062150,
    color 0x386557978296134203679a7237a3486591639458a904211104520,
    color 0x7230a496865197085794978a585a7103653a86724a12312652390,
    color 0x325171a65909a625084397698a457084682964714617322081530],
    shareMany (0x4680793159a54872786307584945a63a194056a3249851622201370, (packedPaletteRows 6 0x1f2007804a9203c422a1807044)) [(0x395a483171860742786307584645a901a493568325a541622201370, (packedPaletteRows 6 0x2780134809a105488220911044)), (0x94653781a9059462386507584674a884109376a6247781322201350, (packedPaletteRows 3 0x2c822a18150a0))] [color 0x9720478239837a6693a06574a5894345608a31896812412102370, exclude, exclude, exclude, exclude, exclude, exclude, color 0x30966a88358a4767470963459267824309a437a99712211102860, color 0xa6803414939a2587305684976a4341a9067a32677951722201350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a515376869380464a2324a972978a6134787859a63370215015620, (packedPaletteRows 7 0x570026480322019040c809e1045048)) [(0x594a736463275098a325879a6126a86185374518763370214014520, (packedPaletteRows 8 0x9e004d08268113402a92054809e21110a0)), (0x523a7463453970a641287689a185a26185478a49763970213015420, (packedPaletteRows 3 0x3c421a1411042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x897242a96403789653732450a71a654580675817a49a51312012830, (packedPaletteRows 6 0x278013408290124421a120b082)) [(0x83256943480671aa853219a0479a84456087a7426959a1132072630, (packedPaletteRows 5 0xd9003a042c900a420b208)), (0x52343456a4985a0978606a9758a9766780247132948671213013250, (packedPaletteRows 4 0x49041c442a104f042))] [exclude, color 0x5849135706a5989a6343805772a61380aa2647196732124024150, exclude, exclude, color 0x52383496a75859a46430927142668a59796175484701213013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a48493506716848975570827a195792a04692467536a1123023410, (packedPaletteRows 8 0x5c0255202a881540289044481224053082)) [(0x964023194a8075974a6968538a7178354690a586347571122203410, (packedPaletteRows 6 0x1b800d40839041440a21815042)), (0x6a574930068065945a7837559261982a17603782146271423183450, (packedPaletteRows 9 0x15c00aa4055102a811540279044c81122091048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6233546879640a5a731890a250497832aa8934765714126028310, exclude, exclude, exclude, exclude, color 0x59318266543767a40378a85923a7956847a843958902211105620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a69792a640658218474508365936408341759823578a1122703160, (packedPaletteRows 9 0xf900aa4055082a8215408aa024c8816410f108)) [(0x54a386399057087681208645a67a542410a657952a3a91123273180, (packedPaletteRows 6 0x2320094804a104442261413090)), (0x6387a7180756082a54650364786a944590371a49238941122253160, (packedPaletteRows 5 0x7c00ac801d021e4109204))] [exclude, exclude, exclude, exclude, exclude, color 0x38aa653520587928078465967a4483026794673a6712411103250, exclude, exclude, color 0x947241960580756479a658837547890361486a390631122283150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34521465878a947a983513096937a1628347a947638670125025410, (packedPaletteRows 5 0x522029041480862415082)) [(0x485a73656349879a418517096192a662847327694a8370125025410, (packedPaletteRows 4 0x8e0045022a420f108)), (0x4531a57369249734a252a70899856a6184757698a53870213016420, (packedPaletteRows 5 0x1590019100c8206404d090))] [exclude, exclude, color 0x514873259a78353993a057264a5689412a7168943740217012850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x753a34981a4065489a660759275109642a189267483862213103450, (packedPaletteRows 7 0x2f001f008b420398054842a4043082)) [(0x354405237687959a168a764029a88615a0491397468672213013520, (packedPaletteRows 6 0x23008b4205a0144811e1415090)), (0x5a4743159673a062a8308497139626580973392785a871124024510, (packedPaletteRows 6 0x2b8015480aa0234881220530a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4159836542379078345076a323a1255628041994785a76217016430, (packedPaletteRows 5 0x1190099104c82222211108)) [(0x4236a56887954014a760743928a1965613029857286973217013540, (packedPaletteRows 5 0x159002a0454502a2215104)), (0x3a51246398270a94586634702786a9061954a87896a475213013520, (packedPaletteRows 4 0xae000c88064105108))] [exclude, exclude, exclude, color 0x4138564aa938675952907895732768190a34a7566723214014a20, exclude, exclude, exclude, color 0x978a43606580919a576954829743645278aa41384702311182390, exclude, color 0x826348947a3693587580949a418430729163a7525901215162380, color 0x8325a70598378a3560879456714a3409715934a24a21412102380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7245a83270685948965a09715674390a47158971432956312102360, (packedPaletteRows 8 0x2e00564012440b202a8a054482a2115102)) [(0x5437642aa25398815398672a9857967104a516987a3370213016420, (packedPaletteRows 5 0x138044a1025009e440d108)), (0x395184a3427a5676529896a6247856170984a369547470213013520, (packedPaletteRows 8 0x9e00464026811130019100c82064051102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5734a46953265098304587a28179861307291a72386976214014350, (packedPaletteRows 7 0x5640230095300490154502a2115104)) [(0x5431a465572a80a72874035289350613948a3987462976217013650, (packedPaletteRows 6 0x2b200940819040c80aa2115102)), (0x513404a957856967824a769a9854962130a88762a35673217012340, (packedPaletteRows 4 0x5c020d02068041110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3751542349482367a46a098a87929618a3478a96375670215015320, (packedPaletteRows 5 0x1380459800c88064103202)) [(0x513a742947363a658658379964a526810974497862a870213014250, (packedPaletteRows 5 0x34201a040d00aa408f108)), (0x384545299a83961a7256783a7369163a0749714836a670215015420, (packedPaletteRows 5 0x11c008a10450222808b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49133890264708258a65a1639a72538a64793036754761521041820, (packedPaletteRows 5 0x13c008c024d20268115208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x324157663785a9a93258a4906569826173854583a67970214014320 (packedPaletteRows 4 0x2a080c88064103202),
    share 0x3149567630539a8963478a405748a62804195a18962472215012630 (packedPaletteRows 2 0x2b008b202),
    shareMany (0x9615a817983024a7896a9834536723064a571273a94360251451280, (packedPaletteRows 5 0x138046a203500aa440b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x49a7754360489a367605284a89658620375a2738569531211102740 (packedPaletteRows 5 0x13c008c024d20268095208),
    shareMany (0xa74036765038184a382a5795a846953684703951476472211105320, (packedPaletteRows 3 0x4e011e8113204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x52334979586a077a624643a08a84620618549778a59471213013520 (packedPaletteRows 1 0x5410),
    share 0x7134a9152047838a63965807497a25685a793657a92a92411062340 (packedPaletteRows 2 0x68403402),
    share 0x573849a94028562613738760aa29165907846157839a74213014520 (packedPaletteRows 1 0x11900),
    share 0x29415376702a897896a5a828a62737084659a659437564311104320 (packedPaletteRows 2 0x278013408),
    share 0x32554a8977962087506938264a98a61705948356a47471213013520 (packedPaletteRows 2 0x2b0085408),
    share 0x892175a24729a65387084626a7984a36857938967a5560311104320 (packedPaletteRows 3 0x4f00130093420),
    share 0x354628a20436137a969a7047639aa58947234781395970211158260 (packedPaletteRows 4 0xac022d1016840b408),
    share 0x79506719a25780a4895463a82839243486597043765651211043720 (packedPaletteRows 1 0x7804),
    share 0x456a328742304558a718739629a568671945164587a370213106420 (packedPaletteRows 1 0x15900),
    share 0x46a932465278033975a0856729a57531896a54378a9871214014320 (packedPaletteRows 1 0x13900),
    share 0x4578395a46841716a293a65316792639407857863a9970125203410 (packedPaletteRows 1 0x11900),
    share 0x63374918550769537420836968a3057628492895647a91211402530 (packedPaletteRows 1 0xf900),
    share 0x457a3845a6279281326379a87a631639587034591a8670214104520 (packedPaletteRows 1 0x15900),
    share 0x846795197a30318a5587094495260a3248761a98742a72311062350 (packedPaletteRows 0 0x0),
    share 0x34863a7534702a54665928776a9295861a30197836a470214158320 (packedPaletteRows 1 0x13804),
    share 0x752648a9609174a45273185098293aa40687437985a561325013420 (packedPaletteRows 0 0x0),
    share 0x347766546a50289470a1893a953885240967912a475561321021430 (packedPaletteRows 0 0x0),
    share 0x4347aa97a0846875203195a95863850926472451798561321201430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_form_goal 1 4 [140, 2128, 2688]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 2688] tree2688 (by decide +kernel)

private def tree4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8399774635a8206572a96058a4767514540286a4813462113103270, (packedPaletteRows 6 0xf801588099404c84264115110)) [(0x87219a61264356057a4824039873567439748a4a395952511803260, (packedPaletteRows 5 0xfc00ac8005042a210d090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68772934139540657a87602368565a53028751a8249182411903460, (packedPaletteRows 4 0xac403c80aa1207082)) [(0x793094821a462056746a88a73521a557498065371495a2113803420, (packedPaletteRows 5 0x7c009a401c808e2215082)), (0x5a74938126321605737a580a492956a539879467a35762114804320, (packedPaletteRows 3 0x268002820d090))] [exclude, exclude, exclude, exclude, exclude, color 0x8172934674890756a81227599a8530286561a348a932411503470, color 0x3468893429097587a69560727a54a126871564836502513213490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a832593a5208062778167650946497a697458546930712131832a0, (packedPaletteRows 6 0x2b8007a009c80550426410b108)) [(0x69a3247385410269779267605845841a80a65917a83a92113503240, (packedPaletteRows 5 0x7a004c804502226009140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25a37a81263a765098497784519674541389829643a940612052370, (packedPaletteRows 5 0x7a005a042d00aa2815108)) [(0x429583a8256375609346a7a45817543497866a19832970112012350, (packedPaletteRows 3 0x17002b2015402)), (0x28a39a631742756096493784a6258439a7824172835180511052360, (packedPaletteRows 4 0x9d0054502a2115102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8463754322a4256198675609468a79591a7817895a3a90213013260, (packedPaletteRows 5 0x7a004a042500962113102)) [(0x9643aa63272597518767560845a9848714a91849a23850213013260, (packedPaletteRows 5 0x9c003d003502124055110)), (0x697391a2838247651967650948a4355367a851a4723a80211053290, (packedPaletteRows 3 0x4d02124109102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x524a38a97a624506987536057849781a734289961728631151023a0, (packedPaletteRows 5 0x5c000a081502024815210)) [(0x579247a3432a039686751650874a1694801279459a29a1315802360, (packedPaletteRows 3 0x16801e8105208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a03824296a736955718805674428578a0918973a2a75311102360, (packedPaletteRows 1 0x5880)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x29a4382a753665078691402971756468749aa489136845312102350 (packedPaletteRows 4 0x9e003e20268101240),
    share 0xa043283a7925794689a650784987166a420929641a3855113103270 (packedPaletteRows 3 0x27000f400f880),
    share 0x41290a73573260748651a9562042918558069aa5637768314492310 (packedPaletteRows 2 0x2b2003480),
    share 0x976a37984329a43508567857064a46436289514a892682115012370 (packedPaletteRows 1 0xf440),
    share 0x23467a68950385706843725a9175943a149841a2836a80512912370 (packedPaletteRows 3 0x3e4027100d500),
    share 0x3a979a32568a2497582608574841672540a92197463740113613280 (packedPaletteRows 4 0x5c405504128115402),
    share 0x58a4982337465a01958756094a476829147813874926723150123a0 (packedPaletteRows 1 0x13900),
    share 0x37a6544832954209516608754563874873a9129a763870211193250 (packedPaletteRows 1 0x15c00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x35740325968729a43a856a802918766a9407a816749672115015420 (packedPaletteRows 0 0x0),
    share 0x135467054a893575948428067986a46718097a23965672312012340 (packedPaletteRows 0 0x0),
    share 0x74031445399685023a73567898a7636829702958641671521021430 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4132 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4132]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4132] tree4132 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5473298669a9075416835650784a29463a5879341a2842711102360 (packedPaletteRows 3 0x5100e4801210),
    shareMany (0xa69254286874037a17935750694a69023495684a162985311102370, (packedPaletteRows 1 0x15804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa297283a368850699435aa9475761436059718842356501121723a0, (packedPaletteRows 3 0x3e80130089420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3927957348a6a085527805694564970a36248748a93481211103250, (packedPaletteRows 4 0x7d0056012a8813404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237a6564423476195876507947193843012968a2953590815813270, (packedPaletteRows 6 0x2b4013420a9105484264115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4163a2987248497073a196570849a645573689815a2592311062340 (packedPaletteRows 1 0x15900),
    share 0x92a7a392573364505817675609441a061a473835682648112082390 (packedPaletteRows 1 0x5c00),
    share 0x493a12a958365709314864607726540672389a61438a95211072350 (packedPaletteRows 2 0x130093408),
    share 0x652314978a47085946506987a876344930268585a24952311103270 (packedPaletteRows 2 0x2b008b408),
    share 0x258739245366a71936a60859497a85a3451987a97327a0812102360 (packedPaletteRows 2 0x168409404),
    share 0x73294984708a359738a805694a58174360a917a65426a2112102380 (packedPaletteRows 2 0x17008b408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x159304266a76425087a94a84395768a9317860958a6572315013240 (packedPaletteRows 0 0x0),
    share 0xa463676357543881947928a0338159159a806772965572412012430 (packedPaletteRows 0 0x0),
    share 0x9403a665a3648013758879236a819565184a902579a572412012430 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4226]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4226] tree4226 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x724935296343987568597507684176848a1639631a28a0412102350 (packedPaletteRows 1 0x5c00),
    share 0x49598a33a285706468719805974648073429564a532a62711102380 (packedPaletteRows 1 0x7880),
    share 0xa86327a9427302585498359a22a549759634a834567490111107320 (packedPaletteRows 3 0x37001f0091408),
    share 0x84a352472199076851a035968691741680a5477a524a42313603290 (packedPaletteRows 2 0x1f1009480),
    share 0x73a9493164286a821a560857456a1442178569748939802135032a0 (packedPaletteRows 1 0x7c00),
    share 0x84952693a03875953a750789478a5437204986748a2a42111102350 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa5469238a7209853367a993046868a74058647495a2782111102530 (packedPaletteRows 0 0x0),
    share 0xa41352659697085647a73280991542067894158a754472313013620 (packedPaletteRows 0 0x0),
    share 0x0783439468a3927296896027a48a766497a03858a74562111104320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4354]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4354] tree4354 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x67a98624390925782579643283145a8506341934567571017813620 (packedPaletteRows 2 0x2b8009880),
    share 0x462539a5a48873593a98656749876a634078a147362791012012350 (packedPaletteRows 1 0x5c00),
    share 0x7a29632931487540386a7576465a4593761864815325410120823a0 (packedPaletteRows 2 0xb8015480),
    share 0x596a92747087834a356a237a748968103549249a568841012512670 (packedPaletteRows 1 0x13480),
    share 0x46a783532962781826548797594a830496759731456560211104320 (packedPaletteRows 2 0x2b800d408),
    share 0x4a6275aa8607891389696748256429403578574123a783011142360 (packedPaletteRows 5 0x13804aa2055082a8115404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x845351a76316973015968249a97285687a354a69528372014024610 (packedPaletteRows 0 0x0),
    share 0x1473698799352852674a25348a5685614097a54367867201301a920 (packedPaletteRows 0 0x0),
    share 0x275a7a2639306739528025668a420346857975839a4564181104320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4368]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4368] tree4368 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3272839465a9806779853675084516a4437a6964932890112412350 (packedPaletteRows 0 0x0),
    share 0x67524a812947365058713859064a690912346769a82a84318072350 (packedPaletteRows 1 0x13804),
    share 0x2541396673807285985720296827a978094635654a8564311104320 (packedPaletteRows 2 0x2b1015804),
    share 0x5a7426303948760595792876475194648519a04a135163212082370 (packedPaletteRows 0 0x0),
    share 0x49a87465812356a3927378a949241865a0948163475730123501620 (packedPaletteRows 1 0xd804),
    share 0x52a2498646397a765138560949876419a035877a182a80312152360 (packedPaletteRows 1 0x9900),
    share 0x367862a345807915a366029847a8240293a6872173a894911102340 (packedPaletteRows 1 0x15880),
    share 0x8465369052897a233128aa34096493a8a5409757468672116015230 (packedPaletteRows 0 0x0),
    share 0x59704187a639a8384768639054263573a560924297a962111052780 (packedPaletteRows 0 0x0),
    share 0x535739468349a04876581657979a45a6249830a8374671221021350 (packedPaletteRows 0 0x0),
    share 0x513987452034298a7439067a2a49684680a795756a8572311106320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4610]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4610] tree4610 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    share 0x2a587325914743963596a85748459370a81669713a2a40112602350 (packedPaletteRows 1 0x11900),
    share 0x7852458092a674937615960844a5421930879631482863116072350 (packedPaletteRows 1 0x15804),
    share 0x2547832a6803646789386709491837a64915149a752490512152380 (packedPaletteRows 2 0x2b1007804),
    share 0x4a3924184798301568a86709487a0972a635a196352672511052380 (packedPaletteRows 1 0x9804),
    share 0x8624943a7a368039a7667809486409143785743a8929a2112012360 (packedPaletteRows 1 0xb880),
    share 0x74663580524432093a1289674a589513a89019573a8572a16016240 (packedPaletteRows 0 0x0),
    share 0x4355492a792608718648693025a706748a95683754aa72113013420 (packedPaletteRows 0 0x0),
    share 0x43487756935a64915a88260a4947a67850396a29385572112012340 (packedPaletteRows 0 0x0),
    share 0x4635275890437616894307a25a48a630897447613a8872511102650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4616]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4616] tree4616 (by decide +kernel)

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
    share 0x7356464a8587a91628380375945a929650a4924176aa72011124680 (packedPaletteRows 0 0x0),
    share 0x63462434a93657a813587091869595021846a954872872017152430 (packedPaletteRows 0 0x0),
    share 0x8758a6790a62183a5a902476a597047683957491356563411104320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4864]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4864] tree4864 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 4 [140, 2128, 6400]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 6400] tree6400 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2688, 4132, 4226, 4354, 4368, 4610, 4616, 4864, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 2688])).mp certify2688 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4132])).mp certify4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 6400])).mp certify6400 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    shareMany (0x314476a52605847839249a8072a596968703a573589576121031420, (packedPaletteRows 6 0x2b1013804290424811e21150c0)) [(0x3a664787937508a237960865494a560514398789243591122201360, (packedPaletteRows 7 0x5700231015500aa10550112280f048)), (0x58472a37526301492a4808697a69780874593a95867461321105320, (packedPaletteRows 5 0xd240989014422a090d044))] [color 0x4236968547058a9947a153087a38468a07972563375a121021640, exclude, exclude, color 0x4236076a7815499458960a75a969542806768a575713123023410, exclude, color 0x4238875469753051943635973529a697428a47866701121028430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423756854638a0917843147a6653946958729a23715a70121025840, (packedPaletteRows 6 0x23100540879044c80a2104d048)) [(0x3849764536a18402935774891625a96a23781579836570121026340, (packedPaletteRows 7 0x470022811524078845430121415042)), (0x4239768546514a035a8778391692486a59721875a96a70121026540, (packedPaletteRows 5 0x118802a011c881e21070a0))] [exclude, exclude, exclude, exclude, exclude, color 0x413298546983a05a47359678a78566258796795a6730121021340, exclude, color 0x354678593209366a227a487a85468497393547864710211105320, color 0x5136a84537502896a6a495948566928a4a2496814730121021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324863957a4698087460a6583715a36540a7a917452571212012430, (packedPaletteRows 7 0x1e2022411120268843440a6120f048)) [(0x5893746839a5064645a028379475934068752a71594971212102630, (packedPaletteRows 8 0x6c404510228111402a92054501a1055048)), (0x41330a7546a9530684a98a635829766579406725981572121021430, (packedPaletteRows 6 0xe411110878603c242a0915042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a59686137803a4827369a69a4140576827485914851122205730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x305926487268713953aa07982a95a73850647438596561421104320, (packedPaletteRows 7 0x56011a4813204a88234301a0915044)) [(0x413286a6270a9734539589078425957306a43965841576121041320, (packedPaletteRows 6 0x2b1013804a9404450222095082)), (0x637726a194049a68542065782a95495071689a815735a1323103420, (packedPaletteRows 4 0x4c023c82222111048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x458262a5610678915a434087689754073415897843a791322a03160, (packedPaletteRows 6 0x2b100b41029104c481a21130a0)) [(0x41396875235a09276588a7904a6427069834a545a61573121041320, (packedPaletteRows 3 0x148826410d110)), (0x38502a972a763873256609148a9765486390a74573a561421104320, (packedPaletteRows 5 0x138808a8045020a21130a0))] [color 0x41327665a473859384a456978453526097885a318706121021340, exclude, color 0x4835a354763497928661490a27a5862873556387a701121025340, exclude, exclude, exclude, exclude, exclude, color 0x38572284a69359321675986a58747039856986345601421104320, exclude, color 0x84738460768a18950395a75267479a0256893a769a21123503140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413935a5748769896a37639015a2836284752457618670121025430, (packedPaletteRows 7 0x56202a5013208990144282a1215082)) [(0x39478545738a76236491a4608a6294628375615a837570121021340, (packedPaletteRows 5 0x13c009a084d009e4111108)), (0x453a3765a89564246a31839077625362748591487a6870121021430, (packedPaletteRows 6 0x16840b402a9085482264053082))] [exclude, exclude, exclude, color 0x3948865230a3776459057643235466a9782768595714211102830, exclude, color 0x8327a659386529621708454598aa7538614a68375620411104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4135873564a8692973a05a48646a96230587a825731677121021340, (packedPaletteRows 5 0x1380459104c81262081090)) [(0x31424a869a7360a58730368596937524086a98754a1675121021430, (packedPaletteRows 5 0x1188029101480922413102)), (0x31424a765a8630a78530379869368529074a96584a1675121021430, (packedPaletteRows 4 0x8c0214880a404f082))] [exclude, exclude, color 0x423367694a90847551a80656905824697968a743a717123023410, exclude, exclude, color 0x453673645645929a3817a482a852390761a96785a707121021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4139a66740a8596457838740a75a948521079693865572213013240, (packedPaletteRows 7 0x460106840340869104c840e2215104)) [(0x46371769835084a836590a5375493a05264798a5964872211102630, (packedPaletteRows 2 0x1e4103120)), (0x413035674807a56a348a6873579683954a267085641572121201430, (packedPaletteRows 3 0x4e01264093104))] [exclude, color 0x5634967a95340348650a539781a142706a816a748772213012650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a4243698869759856313a767a53752690481578a46570121021430, (packedPaletteRows 7 0x57002a8815420aa0214880a4105202)) [(0x3542766a887a43983541536637a945269078194856aa70121021430, (packedPaletteRows 6 0x16880b408291014820a404f102)), (0x4639746578146a18259a5345738935269078298a371a70121023640, (packedPaletteRows 2 0x1a840d402))] [exclude, exclude, color 0x5134867a6a354a4268567397824659078728a5918730121021a30, color 0x513266a9657838a493579457a74269058874a5914730121021630, exclude, exclude, exclude, exclude, exclude, color 0x4a38268764925834967a97268654a037871493a53750121051420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9534a2a830983662467a8033467576150a948a96715241122057130, (packedPaletteRows 6 0x17800f80449203c81124055108)) [(0xa7924335686a90a85629084345670714839a5872913981152072160, (packedPaletteRows 4 0x7a081c82122809102)), (0x324409658a89506389164a587a617532a6906a53978571124024310, (packedPaletteRows 5 0x54082a013c8112404f104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4132376a98a4695a49465787548685276930a639871570121021340, (packedPaletteRows 5 0x1180429101482224085202)) [(0x3244936a379aa865415a87369875756248908176549570121021430, (packedPaletteRows 3 0x15080a8105402)), (0x46323964857a9a487175496a86548529763071a6598570121021340, (packedPaletteRows 5 0x11804291014820a4047102))] [exclude, color 0x4135856996a6725a3470189237165a7397a842368720124034510, color 0x46377698a6412a64054a794988513097698135722753212015340, exclude, color 0x30a7798490653792a4684685a843697a06498a375612211104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3a4871689507949168525067a7915a0564a87925a68674212302410 (packedPaletteRows 4 0xae001e200f0091208),
    shareMany (0x354a98576485a96315a2648077a9466173851286379970212012340, (packedPaletteRows 5 0x118805a042d00aa4215202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x41355a5630a789384a7926705495769a0318271986a876212012350 (packedPaletteRows 2 0x131009804),
    shareMany (0x2475a0932a29083648a976298a2676584390816974a641351051320, (packedPaletteRows 5 0x94804a042c8816410b202)) [(0x23a7287940864aa45631a275698246583790173a698649151051320, (packedPaletteRows 4 0x3e0046200e880f208)), (0x40267375983562a8256a84776a899840a73619748a5562311104320, (packedPaletteRows 3 0x4e0102880d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x41388065964a0775a2975847a469a5619380926738a573212012340 (packedPaletteRows 5 0x9880ac020d02068051208),
    share 0x3026947a8735a8912762a958576a9530867414a3698562411104320 (packedPaletteRows 4 0x3c404e0102820d220),
    share 0x324a87634463906a7589580a48764505196837935a6571212012340 (packedPaletteRows 1 0x5410),
    share 0x4236475689075237a145a98328937a659487184a936a70211106420 (packedPaletteRows 1 0x5408),
    share 0x40336157328a94729485a08639739648a0178541972a76212106430 (packedPaletteRows 1 0x13804),
    share 0x74597296582a6313687a582a8947680439573971a56560211104320 (packedPaletteRows 3 0x2700129009402),
    share 0x324798567435a9a630863a965a87a61940759785462571212012430 (packedPaletteRows 2 0x231015804),
    share 0x367158a259a3a37960867424a925740a3689943678a562811104320 (packedPaletteRows 1 0xd408),
    share 0x45310643a9489756a26a8748947575289630a863975670211152340 (packedPaletteRows 0 0x0),
    share 0x86424692a70953532870957813769a9a50384676543a71121806420 (packedPaletteRows 0 0x0),
    share 0x3462975134a08998a341546a786951687359a354678570122206310 (packedPaletteRows 0 0x0),
    share 0x633a508419748a468952a50976458597601472916385912120723a0 (packedPaletteRows 0 0x0),
    share 0x2a3146374860729273a2a954562a783a5964a956837560911104320 (packedPaletteRows 1 0xf804),
    share 0x6490679a1a5496745286503875134598a06732a74895a1212082410 (packedPaletteRows 1 0xf880),
    share 0x366497538a54185a28a371494781245938705742936a70126206510 (packedPaletteRows 0 0x0),
    share 0x354a36868053765192970a394367542679a81798546870211142530 (packedPaletteRows 0 0x0),
    share 0x344152968a302a397590786768a28637195aa568374970214164320 (packedPaletteRows 1 0x11804),
    share 0x8793aa4530489663a584206195974106854726419a5761232102830 (packedPaletteRows 0 0x0),
    share 0x1a50894723a886a73478309347656732405a9562741a32161051280 (packedPaletteRows 0 0x0),
    share 0x7a4049167a054631a9258675a89135867490234579a861232032410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 1 4 [140, 2128, 2816]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 2816] tree2816 (by decide +kernel)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x34809947185a456072185993a077358410a38467238a71622263150, (packedPaletteRows 4 0x5c402c82162413108)) [(0x6a27335924a896507148723a46587164456a8914859982013013270, (packedPaletteRows 4 0x7d002e402a8415408)), (0x34528768109166507a2498374a6673a419a387a9238971522053160, (packedPaletteRows 5 0x9c008d0045401290110a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87aa24938961456075671a83652957741589329a847152013023460, (packedPaletteRows 4 0x4c8036201a8409120)) [(0x3156a8941549387064786a65782a93832541724a153a72017023460, (packedPaletteRows 5 0xda009c804d2022204b0a0)), (0x54769361a14a385077548967582987832941a2145639a2016023470, (packedPaletteRows 3 0x1e401a4411120))] [color 0x7951352494128607a64897568327a83a741a81528663015032490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36457823997a75608984a32876519264a13497a1539a82015012360, (packedPaletteRows 5 0x9c005d003508124411108)) [(0x8961a3542473756095a918857a462894234a8617836a72011062390, (packedPaletteRows 4 0x9e001e4012a007120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5473294a0634705685989a2568165486139a6271a38a91012872350, (packedPaletteRows 4 0x2d001500a62113102)) [(0x934422a907a3705688a778495567148563911298436866012152370, (packedPaletteRows 2 0xf8015900)), (0x68a1948232067650897170a969526453a798a189735073211452360, (packedPaletteRows 4 0x4c802d02164809102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x674259a2339438081a5656784187698a14693698742495012012350, (packedPaletteRows 5 0xfc002d0056401e8415220)) [(0x3792a97284354308a1676758418947614a934563982a86012012370, (packedPaletteRows 3 0x1680168053120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4a532760193a60587718569625458914841a93248378a9012742360 (packedPaletteRows 4 0x2d0055102a8415408),
    share 0x6a2153943942437a0789565678418687a6939638752572015012340 (packedPaletteRows 6 0x2b80154808a105500864403202),
    shareMany (0x2743a8596912a8130345254869a865196247567a493451073072180, (packedPaletteRows 5 0x7a006c4045101e8111208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31286982a4933909a76565784674a875a46874136a2455012012390, (packedPaletteRows 6 0xb8011a00ac400d08068111202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x748423a9a1926087382365105499568456a19434657591327701a20 (packedPaletteRows 2 0x2b1001440),
    share 0x8a349528724560a3918673576846a779348537916525920111023a0 (packedPaletteRows 3 0x5700129015420),
    share 0x529a136746a26085779849856986a4230495854293aa43711102360 (packedPaletteRows 2 0x28805408),
    share 0x4a7285646849072125a3972a87869595836793a1785563011104320 (packedPaletteRows 3 0x57000a8415408),
    share 0x64a882343275608379160569856794783594192a537a90211172360 (packedPaletteRows 2 0x138009402),
    share 0x85357a269770648a1963682a46821527159842a9137193014402360 (packedPaletteRows 3 0x2d2016840b402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa4455387766290819a2452a967619a6134789386a47872015015420 (packedPaletteRows 0 0x0),
    share 0x8453570564416989286731094372456a930529a8376671721023840 (packedPaletteRows 0 0x0),
    share 0xa3241545696807a756917468a3478960a358598a743871922203510 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4116]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4116] tree4116 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x845a223146279354538717650946819a476a98a9672973015082310, (packedPaletteRows 7 0x568006a009408a9105484064105108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81a9754266347805753196574682a924196849a3162a90317082350, (packedPaletteRows 5 0xb9002a800d020a410b108)) [(0x97a58a72429346058391a576428a5751296846137821403140823a0, (packedPaletteRows 4 0x7a10350096440b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6394aa2738260254658750694817965a14282491583541913803260, (packedPaletteRows 6 0xf8001210490454442a2115102)) [(0x2038648a35298297576760584a957474a12997426a36a1513103280, (packedPaletteRows 4 0x3e0026400e6011208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa912937584278649658233a180446a93643a9534576581021061720 (packedPaletteRows 4 0xac404d041e5005208),
    share 0x437a26282847954a18935850764a68a035795641972799611102380 (packedPaletteRows 6 0xf80074803a015488024215202),
    shareMany (0xa765321818294750681a35674294787a249883a9462950315062310, (packedPaletteRows 6 0x2b100f4207a012c8812410b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4728283831756a93453259065a97356a478691548a791012062430, (packedPaletteRows 5 0x9c00ac404d00a64105202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x29578372a8266a931a965608574745a863048981942493511102370 (packedPaletteRows 3 0x5620028213408),
    share 0x623842a7374994659853a75608465a51387957a9632a91012012340 (packedPaletteRows 2 0x132011420),
    share 0x3a577263894639a592a170528692874789561854367564011104320 (packedPaletteRows 7 0x57000b2011880aa4015082a8115402),
    share 0x67588729396a85674359120465a641193a75237589a4a1032012760 (packedPaletteRows 1 0x15408),
    share 0x71952481a769a28a67965708454a38832659a289653963011053270 (packedPaletteRows 4 0x2c800d08128103402),
    share 0x783959426a58691a278506874975a484016962741a3a43213103250 (packedPaletteRows 3 0x504228111402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x752364a569819339a149170a88467a628374a348765471025025310 (packedPaletteRows 0 0x0),
    share 0xa39458054376095624741768929a746859a0721368a671321021340 (packedPaletteRows 0 0x0),
    share 0x4354197568857aa76293046188a739693a5725a8439971022204510 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4164]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4164] tree4164 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x63a0382475698a74695705694598a6a572901847a23891213103260 (packedPaletteRows 1 0x9804),
    share 0x8a22963470a6507997a98524617894463817746153a4a0312182390 (packedPaletteRows 4 0x5a205502164205202),
    share 0x3827a6184a64053763a6507944190932467857498a2a82115902310 (packedPaletteRows 3 0x3e80270091440),
    shareMany (0x51407a3125880569a4892a5279544983276062a4738a87311602350, (packedPaletteRows 3 0x4e01068053208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8199236a6304878656058944a3763a54921772145a3a50218713260, (packedPaletteRows 5 0x34085a022c84264113202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8243a7926703690a36170859498745051437a6a63826a1512582390 (packedPaletteRows 2 0xb8011804),
    share 0x24a3a9277527065898456439a1856447192893a8127850613103260 (packedPaletteRows 1 0x7402),
    share 0x2148836472a795a6819657094a24a53270685731482469311052390 (packedPaletteRows 1 0x15804),
    share 0x5376832aa5360759684894a1957449a01856a496135942712102370 (packedPaletteRows 3 0x4640028807404),
    share 0xa372539860464789175609484a7945236a781a725836402111a3290 (packedPaletteRows 2 0x26a007408),
    share 0x65a2927489673a95180679478945243a60851738642480311152390 (packedPaletteRows 2 0x17800b402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9435531963802a64874756a026a1877409388627a39472115025310 (packedPaletteRows 0 0x0),
    share 0x732485618a5974a6939140746a316543a028927638a871527023510 (packedPaletteRows 0 0x0),
    share 0x2483756833649058a0174a97a9659532087669a1578571421021340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4256]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4256] tree4256 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa9425a329645936378a80697441a2737204615765a2761018812390 (packedPaletteRows 3 0x1e01268413408),
    share 0xa28494245705389a5637085645678963a47931679a2671012912350 (packedPaletteRows 2 0xb8015880),
    share 0x3252794798346a93a56809654a8964103587568a432461012712390 (packedPaletteRows 1 0x15804),
    share 0x36847a8423693797218269a7594689073a6414a9587560211104320 (packedPaletteRows 2 0x2b100d402),
    share 0x78524a7530945636497a285a9387481039766249a833a1012612450 (packedPaletteRows 2 0x1f1005402),
    share 0x513628a7463a9a8366075948916439204718a749352742015512360 (packedPaletteRows 1 0x3402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5423634452789a76a29615708a7681a85749891a643371023015420 (packedPaletteRows 0 0x0),
    share 0x17a3481a9324748a390738635467589076244259681892051651230 (packedPaletteRows 0 0x0),
    share 0x43496360a587263597a935858471651089749752861871022214630 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4416]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4416] tree4416 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x82779a5243963a98645268a64a2593684750a841597560311104320 (packedPaletteRows 0 0x0),
    share 0xa399243684a752185876094684a9172a60955917a63740213513280 (packedPaletteRows 0 0x0),
    share 0x8296445a395670657a7539873894534028a638a16246a0211183270 (packedPaletteRows 1 0x9880),
    share 0x039542365a28970479875083a48a6568a3493167924982117416250 (packedPaletteRows 0 0x0),
    share 0x5980a7610702933288693a748a1563258a903a74685972117456210 (packedPaletteRows 0 0x0),
    share 0x0357a845752893a466103294832a7a6980543915a48981271401520 (packedPaletteRows 0 0x0),
    share 0x8061464727952035885379446a9859468320389a546952111036270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4640]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4640] tree4640 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x87a685334597187a67560944697a530416989a35182692012142370 (packedPaletteRows 0 0x0),
    share 0x73514a364809674627398605a658929453875278943372011125460 (packedPaletteRows 0 0x0),
    share 0x53463613784924a788059a37968545810a969a72461671022251430 (packedPaletteRows 0 0x0),
    share 0x5630167457982a6858637a4a29567482a19039841a5971023423160 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4736]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4736] tree4736 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 4 [140, 2128, 6148]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 6148] tree6148 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 4 [140, 2128, 6656]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 6656] tree6656 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2816, 4116, 4164, 4256, 4416, 4640, 4736, 6148, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 2816])).mp certify2816 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 6656])).mp certify6656 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x58a035aa146973273960567474185934058962486918122201370,
    color 0x93614155a047687539109874826757098a9426356522314802310,
    color 0x8273652a304698a9767804954951a0756968a1325a14312102340,
    color 0xa973864730851457260658519764a098724895736811322203410,
    color 0x8a76752510568241a94903a536a94034786294689a13122803150,
    color 0x41552846393a797864827093a6178a91674a98653602315015420,
    color 0x83a9213464a89a985760578157607652958492637911423203410,
    color 0x73696255540762981480437547689087269a3986a912413103250,
    color 0x56428a679347639a415138a179842806778954161603125025430,
    color 0x20a68415530276a9498367a147998763037564827613512204510,
    color 0x56414589a573276aa349688723978a610916a5872603214014530,
    color 0x7253a85409a38a16534309689624780564784a526a19211702530,
    color 0x437a54260a3851857a50697429474096889714629a68211102350,
    color 0x504357938206a7a518786468947a9456016a87394622311109320,
    color 0x345075538a2672a6906487a87947690536938a522614211103540,
    color 0x48571637a95963581459a762a78a98620234a9785601324024310,
    color 0x3250638447a26614a99378527a859a968708975a5612413013420,
    color 0xa473529286a7513598508674296a4a3696871a927603811102350,
    color 0x5342a446690879863a01a754594809a76a7861397613122201340,
    color 0x46897319537a47a6235674a194830465824a56918605122201370,
    color 0x9286a7344609a357078324794855038698124935a316211502670,
    color 0x5344a59897576a31207865a561267138a81462a91603214204350,
    color 0xa926874a3067395a057894516a838a91614893726825712012350,
    color 0x6a85822390a46396787601454279307984a46753a711325501820,
    color 0x4551468a69073724a9268953a7982786a98a56473602311105420,
    color 0xa402764a93548683955081944568590a7391867a7817322201340,
    color 0x453139a46705928a435687896a271486996782415601235201430,
    color 0xa723610a607a33477860955287984056343956829314211582470,
    color 0x45718a2a9476925434896a96478830a75a2638575603211103240,
    color 0x4521983a40794568689a2383a765609a7a2659847603211142530,
    color 0x45356a8962012a85230a749746a567498a4873567602311143520,
    color 0x3491987360aa52635a780486a74029876278a6916514321021340],
    reject 1,
    shareMany (0x37569834a891980a526a970576451864043758a72434a1122201360, (packedPaletteRows 9 0xfc006d001e201e810d24088902c42260913044)) [(0x9a60453131488769525789056747894a41a36893264681722201350, (packedPaletteRows 9 0x15c003c4055402a9015420092004811621070a0)), (0x47a59a43651830a54267895067498176036958942a8861122201370, (packedPaletteRows 6 0x1f800f440590454482621070c0))] [color 0x9063a185452987643a86750764642a534089738a7452211102360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5283119843692a97a62604754a87560574857a967601231451230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8372a92454a060587483a947685198545196a197632790312612340, (packedPaletteRows 6 0xb400b8803a402c209a0915042)) [(0x31524a48763a5293097162639848975aa675685794a470214018230, (packedPaletteRows 6 0x681034022901544816180d042)), (0x42a357609681056871394a78206617a40a98892143aa85312452360, (packedPaletteRows 5 0x5c009c401ca01e240f102))] [exclude, exclude, exclude, color 0x5841367565473a8097a2938646892a6519124367a720217014580, exclude, exclude, color 0x46213473a9273508a786556874849a94181a34625820516012370, exclude, color 0x8963714a982380671354973872a8656742a5971641502a1062530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54324986a657025a363797984053a159796381a3276671214014250, (packedPaletteRows 7 0x562012804114098815424221051042)) [(0x3256447386a2a475098a503984671a966597981672a571213013240, (packedPaletteRows 5 0x1188008882442221813082)), (0x425a3094563736850728a745a899a167869081972a6671214014250, (packedPaletteRows 5 0x15a002a201c500e0907042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x639a72814a5387041a49805767165906957854869a3951322203410, (packedPaletteRows 7 0x26200e8115300a90454810a2051048)) [(0x56934482273a0571978640576a29587a069884695a39a1321103420, (packedPaletteRows 6 0x1b800d408390424502a2111082)), (0x5348621441937018a6798507697a560a5948a896743671322203410, (packedPaletteRows 6 0x23400b8803a0444820a204f044))] [color 0xa473995185a6946287a310845387a6058476a4957112231205630, exclude, exclude, exclude, color 0x8247549a672065398a50685a8290648576831574a931321104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74836968591405762a158650437879a40378699a278a41122203150, (packedPaletteRows 7 0x1e801710094204a021cc00e4113120)) [(0xa342582756915067916480749357a9544038766a348691122803150, (packedPaletteRows 5 0x7c00ac401d020a4411108)), (0x8499638254185067a2149705a3663a54063874a47682a1122703150, (packedPaletteRows 6 0x17101330099084c8226408b0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x415833475624a28929568769a04a7195867593a5768670213013240, (packedPaletteRows 5 0x11a001a100d00a24107110)) [(0x3751443556422789a18978a3604986a4695729a7865670213013240, (packedPaletteRows 4 0x7a040c820640550a0)), (0x325149375642964a6a58986a504a78658917713a829470213013250, (packedPaletteRows 4 0x2a100c8226210f082))] [exclude, color 0x5132437668aa109765915984948a72786893476a6704123023150, exclude, color 0x513846a369725987a63264250995176798a835a72740214014360, exclude, exclude, color 0x7042a658623968a58738074963945a765a7435265914211103280, exclude, exclude, color 0x48367543518a367a7196482326a38078669514271705219204530, color 0x25a6927086443a934548907681a57987aa7563827916312012340, exclude, color 0x4239a18466a72a58676078547941885199725a435730213103260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4132567306a4418538751a560849a4869027928a76357712302a140, (packedPaletteRows 4 0x1a013448262053082)) [(0x53413785965817602a64107a94569aa2497889237a6674123023150, (packedPaletteRows 5 0x138803a080c808222130a0)), (0x34524078a6352a381935778690a69a9176858a16274675214014230, (packedPaletteRows 3 0x562012a005220))] [exclude, color 0x52463a95614398785a4378616173820799a738151704125026a40, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x465139876740a5688194334250a72a39a9836736a79572215012840, (packedPaletteRows 5 0xd4106a040c82064081140)) [(0x54314967653782a0a29340a658769a43318964758638722170152a0, (packedPaletteRows 4 0x4a200c88064101110)), (0x82a395746984029593a670178426813775084645269a41132601530, (packedPaletteRows 2 0xb800b120))] [color 0x32508466a279385139a76057946a4a74058873a28a54211102360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4539578461337108126959a378a7652689a5a425768670124024130, (packedPaletteRows 4 0x9d004c82264055102)) [(0x564734a56722369a821355a89189759180a6a946873370214014250, (packedPaletteRows 4 0x6a1035021e440f204)), (0x4155396463827609692a44a788a734781a36a295783370215015240, (packedPaletteRows 4 0x1a100d02068051108))] [exclude, exclude, color 0xa9763654a7029784a204877384a85049348231563815216106270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5148367465732a5069a035984a96379816377a28346472214018250, (packedPaletteRows 5 0x11a001a040d00a24101110)) [(0x5627a034473951a8a984825063457689605a2189543a91172062170, (packedPaletteRows 3 0x37001a8045102)), (0x27681012437524a0a94a569833457698a36069385124a1572068170, (packedPaletteRows 3 0x4680224107108))] [exclude, exclude, exclude, color 0x57314566482579344a790898a74a19863862a395370221501a240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3842563467a297916524a8053793a8167a89a518967570214014230, (packedPaletteRows 5 0x11c0029014c481a220d108)) [(0x394256346a3587a165846907387a96187a95721a598570214014230, (packedPaletteRows 4 0x9e00148822210d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x857244a3a2808659a97354309769a384605748694a2791211102530, (packedPaletteRows 3 0x2f000f1005208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8492a8793260a368168356509747493057987391a52a75211102360, (packedPaletteRows 5 0x9c004a402510128089402)) [(0x453959406277620328179a43586a6417a940618a45987321501a230, (packedPaletteRows 2 0x27400b420)), (0x315246806a9a8394791535460287a26370a9925387a874215016340, (packedPaletteRows 3 0xd01068045220))] [color 0x4037a9782668a053927a51340868487034a584769a12621431720, color 0x43a8698392a5674187366058742a8735974315929705211102360, exclude, exclude, color 0x58346a461553824987907423a87796458673592a3701213206510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x7285a6939a2406851973643759387a650748a741892850211142630 (packedPaletteRows 4 0x3c40150216410b202),
    share 0x315a437864292650735068a795a984791a652856973674213018240 (packedPaletteRows 6 0x2b40118801a040d00aa5015202),
    shareMany (0x6482a659523a07a5718038946879a65068471948a52793211102530, (packedPaletteRows 4 0x4e003620128105208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x86750539a2829486349257129084a67158701636754a61433017520 (packedPaletteRows 2 0x27100d420),
    share 0x382a24957639350a1a859056784617847839791a462a84612012350 (packedPaletteRows 2 0x171011402),
    share 0x7a2a81906934370535861265489456584970976248a641312072310 (packedPaletteRows 5 0x15500aa4055102a8415404),
    share 0x725a3426938184909a5616a57473855076488965471a80132172930 (packedPaletteRows 3 0x17001b1005402),
    share 0x627349739a608567354508326862a3a5047971a8594951211402730 (packedPaletteRows 1 0x5402),
    share 0x49351768614489a51372635a8789a26085475a74239370213206410 (packedPaletteRows 5 0x13c008c404d40268413404),
    share 0x32451a768674059685a89a62373698503a47a528734470211132560 (packedPaletteRows 1 0x5408),
    share 0x7328a945a0435668573506974a678949071817968a2892312102350 (packedPaletteRows 1 0x7402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9524478673160a73a18a819056a957025867843a956561324024310 (packedPaletteRows 0 0x0),
    share 0x847a5053436748923874160952986a6590a7a721658561321021340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308 : Classical.choose (branch_form_goal 1 4 [140, 2128, 2308]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 2308] tree2308 (by decide +kernel)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x813324a27054898653a189650747596a7943087a964a66212012350, (packedPaletteRows 6 0x13200b8801a042c5012210f048)) [(0x9a362872a386440859753a5067458916a439789741a751212102360, (packedPaletteRows 5 0xda000a2055020e1809048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6740389514539684a2873605674916a519a758a42895a3122201360, (packedPaletteRows 4 0x7e0046401e8111108)) [(0x79405438219236a78837a50657457894254198a9645a8321a102370, (packedPaletteRows 2 0x1b10030a0)), (0xa0591741a3948369557382605742876a3a5298943a8684121201370, (packedPaletteRows 5 0xf9008a0444a0264111120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3615a0971843689507923527a94546924387a5a8473452161021360, (packedPaletteRows 5 0x15a008c4035080220910a0)) [(0x409536871761867542a43939a588a981504a76462a9953122201430, (packedPaletteRows 4 0x7c40550816440d120)), (0xa4374071538a98a908613592a64564927384a028673692151027350, (packedPaletteRows 3 0x252016600b0a0))] [exclude, exclude, exclude, exclude, exclude, shareSome 0x47a39784624b6a196b707583b2a593820466a1b86503211132470 (packedPaletteRows 4 0xae005e0122a00b404) [exclude, reject 1, exclude, exclude, exclude, exclude], exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9523aa69273484670175650844798a03814597a8359746212012360, (packedPaletteRows 5 0xbc005a041c90064095104)) [(0x34a1276257349683079a56084a8794041a853793457896212012360, (packedPaletteRows 2 0x166003208)), (0x8723a658273494530a9756084168970391468717a68495212012350, (packedPaletteRows 2 0x2b400d900))] [exclude, color 0x947a3a275947803a68905684a25023946a7561795483211102380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x693124a294768373a7596508475864081439674a836a95212012350, (packedPaletteRows 4 0x8c024d02064403208)) [(0x52a31a319942805768230567495a870634795896483846121701320, (packedPaletteRows 4 0x2a0424812a2415104)), (0x45735619431609a837256058494a8509813467a8743a67122201350, (packedPaletteRows 2 0xa240d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a20a4528534463975873905764976853490689861a691212102350, (packedPaletteRows 5 0x118803a4055082a8107240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a896a2483726073516589507644a80293647838149495211102350, (packedPaletteRows 6 0xf1015480aa2055082a8087204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x308592386a97760455247a9834a37285246a9046539961211108570, (packedPaletteRows 3 0x56200f0095408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30a51417892a3857823650674a94276743a09879536459121601320, (packedPaletteRows 6 0x23100d8042a40148816410b204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x53824629036a874a579358560746a57974306817846a41212012350 (packedPaletteRows 3 0x4e200e8813420),
    share 0x41235862a975748a068a9357064a7506314978943868a9212012350 (packedPaletteRows 4 0x5c802620068407404),
    share 0x356904737845614a028a981344a2588a3762908a967911251023650 (packedPaletteRows 3 0x3e202b0095408),
    share 0x2654139837423a5927680a295789568a754936a3768560411104320 (packedPaletteRows 1 0x11804),
    share 0xa729341273693a098a76560848a4650568943745897461212052310 (packedPaletteRows 3 0x1e4017008f408),
    share 0x6797a554320497a8651908674a264542a0863584963953211102370 (packedPaletteRows 2 0x1e840f408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x034a25a3a9529864059781701467296165074848965641323173520 (packedPaletteRows 0 0x0),
    share 0x8106a971646a927728350568449758385240974a835952131301260 (packedPaletteRows 0 0x0),
    share 0x3a022748568796a691530587474a959713408664391a61232802150 (packedPaletteRows 0 0x0),
    share 0x625872a79474690317a8580644896504351897a3451891232032160 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4114]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4114] tree4114 (by decide +kernel)

private def tree4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3274aa84775829836a92305148569794306a58635a7561621104320, (packedPaletteRows 5 0x138042a042482024095108)) [(0x7830a1247492362a5965874966a589940837a559678563211104320, (packedPaletteRows 3 0x47002b4015408)), (0x4820918936732572876590874745a9936a4085a4659563211104320, (packedPaletteRows 4 0xac4045022a4095108))] [exclude, exclude, exclude, exclude, color 0x46265a377a950673890a4818962735218a9489158503214124360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa64798624358235a9739a5607298517a135851a7684980124014320, (packedPaletteRows 6 0x1380078806a0424c01e4107082)) [(0x704693a18139567288a465067a31955a37988745a93584212203410, (packedPaletteRows 5 0xda009a4034821a4053108)), (0x4a81572139346089a398160578546797a468697a524563212204310, (packedPaletteRows 4 0xae003e402a8103208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41685724197539058a78104367960386a75953a94276a3212204510, (packedPaletteRows 5 0x11a009c402601224055104)) [(0x478812a6496255907975a4380a29051a3867536781a633124014520, (packedPaletteRows 5 0xfc00ac804e202a4093082)), (0x57a83264a9825175032969407618075916a84867193693124034520, (packedPaletteRows 3 0x57002a6015082))] [exclude, color 0x46552670784306859836894aa798734a2502a9730313211124560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a42a68354a965085617397661892082147a597548571213023460, (packedPaletteRows 7 0x26802300915007a0444822a2815108)) [(0x9521a4316647865097895a97069382083457a682a45753211023490, (packedPaletteRows 3 0x568013200b408)), (0x736944572a28850699a1503965a7820946a7858534a681213103420, (packedPaletteRows 4 0x3e005502264115104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a69a379227328584160568857a668304a571468573794211103420, (packedPaletteRows 6 0xf201540299040481264047108)) [(0x70983213482569782674a966a75894508a37476a915563121104320, (packedPaletteRows 4 0xaa0444808a2115102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x465029853a7893a2593760649724a8834760a5a9467561211104320 (packedPaletteRows 4 0xac4046011a8115240),
    shareMany (0x74889427a2930a2866598506763a575049789761453563211103420, (packedPaletteRows 4 0xac402510224111202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a3379744a61098271a85056859685403a977865943981212203410, (packedPaletteRows 4 0x4c402e012a8047280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4276a154839708635a240959826705a37968769841a563121104320, (packedPaletteRows 4 0xad004620130095404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x30925473675a72963a48187a44159885301496429a5981212605370 (packedPaletteRows 3 0x36202b0081440),
    share 0x94731a326425806575948a89359a725689a73876945760211103420 (packedPaletteRows 1 0x15900),
    share 0x74395813047592648976158068a765a290878647953a61213023410 (packedPaletteRows 2 0xf8009404),
    share 0x32477162483a9a658927689a84579503487a8a93714560121104320 (packedPaletteRows 3 0x4e011aa005408),
    share 0x948613a44685709786a957353a827209564aa239546670211123480 (packedPaletteRows 2 0xf2007408),
    share 0x63a984a5149067858a7853086752427a15965932647170213293480 (packedPaletteRows 3 0x1f0013008f404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x480974286a5490718a3976a5037265960458835a962562131132470 (packedPaletteRows 0 0x0),
    share 0x69974a185170428a594307617635048a56795436798863212203410 (packedPaletteRows 0 0x0),
    share 0x4a6872752408759631a90a895a428409637513596a7563211104320 (packedPaletteRows 0 0x0),
    share 0x6912782a43a203639a5065775a68038745693a59874564811104320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4144 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4144]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4144] tree4144 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9346a7391617650827849a35685264512987a484a59a80123023160, (packedPaletteRows 5 0x9c007c802e0112240f108)) [(0x1078a63245a985977321860892567a9843a06597561564321104320, (packedPaletteRows 4 0xad004e01224115104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43289a3477a205688a5063847576146a9027455496a751213103280, (packedPaletteRows 5 0x11a006c024d01224115108)) [(0x31775a684a296058921056734538944803275941358846211a03260, (packedPaletteRows 4 0x79045444262115104)), (0x61472953832a5068741065478386a448032769a1793875211903250, (packedPaletteRows 4 0x9c8056011e4113108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x834437a9690250679274178635a1685429a854751a95a0213183260, (packedPaletteRows 2 0x1b1009280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x843a42a1395205781678497036586407234698186746a5211903250 (packedPaletteRows 6 0x1f008f410a9403c882a4215204),
    shareMany (0x38524139a8960a57968727051625a807a3695847836564121104320, (packedPaletteRows 2 0x2b100f804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa433429a5962507825a0a83791768487091645875169662131032a0 (packedPaletteRows 5 0xb8807c02252012820f408),
    share 0x453218469725075687a947a938669874a6281583a14a50213103270 (packedPaletteRows 4 0x3e004e2016840b408),
    share 0x58929437462008576a92837a0955840815a674436a8a71213613290 (packedPaletteRows 2 0x17100f410),
    share 0x3645812a2873a73678295574aa94654706583938496560121104320 (packedPaletteRows 2 0x1a8413408),
    share 0x9472831638290856a97560a4868a740534276997453761211503280 (packedPaletteRows 3 0x27002b1015804),
    share 0x58691298a70758724a6a406986357404523697a6453473211103280 (packedPaletteRows 3 0x470026a011408),
    share 0x91468207840856792455390a8861744250a716a5617653213793280 (packedPaletteRows 1 0x13804),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x468139125a342047753a208569169a75065847a9864942131706230 (packedPaletteRows 0 0x0),
    share 0x48346a32270658a58499a016756174091587247a958851233901260 (packedPaletteRows 0 0x0),
    share 0x982aa343055087649527610a852674073846a914685a41321791320 (packedPaletteRows 0 0x0),
    share 0x564713853208569276a08a9747968434a0275675a416a1231401280 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4162]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4162] tree4162 (by decide +kernel)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x792a68a3a37546682958057945694734702a1648693491218103250, (packedPaletteRows 7 0x1e01028213404a91054842a4101204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x7230684259457958a61605784869544a8079973a682491312102350 (packedPaletteRows 2 0xb8015220),
    shareMany (0x54307a5368269817865805794a45742a9036a961742692311102380, (packedPaletteRows 2 0x170093402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa124589a4a278578931568426179694320a75371962970315062380 (packedPaletteRows 5 0xd8048a100d01124109202),
    share 0x248613285a957a347372945a93549715486056a7198741062062130 (packedPaletteRows 4 0x8e004e0112804d208),
    share 0x35a785964621437892397a084423786948a71334765a81025015620 (packedPaletteRows 2 0x1b0085408),
    share 0x5894271a235495162876570944763a6247987a19463983011063250 (packedPaletteRows 2 0x228111402),
    share 0x4829a3928654365367a657094a8737145a9897a43827a1012012360 (packedPaletteRows 2 0xb8011420),
    share 0x382945678549a8138277a6974296940637a86a31954560211104320 (packedPaletteRows 2 0x228111402),
    share 0x74260a9786aa563479782456845959138760a523986851312012340 (packedPaletteRows 1 0x5c00),
    share 0x3129a6643845798356078949764a84a093154317892a82012512360 (packedPaletteRows 1 0x3408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x8443956161a7531a973a580926274836a98439287a6572015026310 (packedPaletteRows 0 0x0),
    share 0x34236a6588494795381537a5967aa52746807a18456671021021430 (packedPaletteRows 0 0x0),
    share 0x7483276588344629a6a459151a67a5390187395a768271022015340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4288]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4288] tree4288 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x2a359400a596087491358572864891a548796026739784312612350 (packedPaletteRows 3 0x5510068415410),
    share 0x8a63274392645837739856075849a6a8506954a6192942114102370 (packedPaletteRows 4 0xaa4055102a8401410),
    share 0x743456a2a93607848a5168254a764562897a1597836580311102340 (packedPaletteRows 2 0xb1013480),
    share 0xa92345265103498a6937056848a6178745a9537a462461012872310 (packedPaletteRows 4 0x2e004d20268113402),
    share 0x29637414a39826612a8506874a7869824a791a79243740311503260 (packedPaletteRows 2 0x278013420),
    share 0x3a48524794607387931507684756982835696358a929a2114102370 (packedPaletteRows 4 0xaa205508028215408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x733456845a5296421a989a2061a9786174859864a73572013013420 (packedPaletteRows 0 0x0),
    share 0x435878495a64371564372390a379a86185745a12698672012012530 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4356]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4356] tree4356 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    share 0x25634280a89497a39a37586507446534508951a9482a97112012370 (packedPaletteRows 0 0x0),
    share 0x546a7390324657089a316069486524a0897519a4732497211152360 (packedPaletteRows 1 0x7880),
    share 0x6a39732154975a40856586074a756946a2198941263492013183250 (packedPaletteRows 0 0x0),
    share 0x46a1738932492a752a8586074897642745692459673690311153280 (packedPaletteRows 0 0x0),
    share 0x562834694735a619873657084a815981205947a9582972317012360 (packedPaletteRows 0 0x0),
    share 0x932471a490953651a978706547a184705a69654a372a52312602310 (packedPaletteRows 0 0x0),
    share 0x74513268a50389859439a47623679263a47869857a3472011106520 (packedPaletteRows 0 0x0),
    share 0x7356954879a8412145a40a7686918364a5798562973a71022206510 (packedPaletteRows 0 0x0),
    share 0x5134774a6a5829479a26028355649368573489a6547972011106a20 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4612]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4612] tree4612 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x82376945a827152a65680949765a2a0936876a71293a93011183250 (packedPaletteRows 2 0x1f2009804),
    share 0x745242a839651578656890467a58a32604978a21473463011173250 (packedPaletteRows 1 0x13880),
    share 0x245938aa697753769214031588a27158693753648a9371024104620 (packedPaletteRows 0 0x0),
    share 0x5846309a528416a48a37195346577a982530972a618852061179240 (packedPaletteRows 0 0x0),
    share 0x6a83574520689271607a498489728740a9351948376562311104320 (packedPaletteRows 0 0x0),
    share 0x512584726a689873a790452864970479a368643795a563211104320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [140, 2128, 4672]) :=
  from_hybrid_multiple_tree 1 4 [140, 2128, 4672] tree4672 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 2128] [2308, 4114, 4144, 4162, 4288, 4356, 4612, 4672])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 2308])).mp certify2308 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4144])).mp certify4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [140, 2128, 4672])).mp certify4672 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H4 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H4 := E19OutsideMaskedGroups0.checked
