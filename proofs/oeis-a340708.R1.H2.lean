import OMAReductions.R_oeis_a340708_R1

-- Step oeis-a340708.R1.H2: hypothesis H2 of reduction oeis-a340708.R1
-- Credit: @YaYaYaYaDenia
-- H2 := ∀ d ∈ Denominators 20, d ≤ 39918

/-!
# A340708. Upper bound for 20 unit resistors

The 20-edge part of Air-crypto's R1, adapted from the R2 proofs of
AJ Ghergich (ajghergich, math-is-hard project with Claude Fable 5.2)
and grigiq. All source files are identified at the corresponding sections.
The finite data below are checked by the kernel. The trie contains the
deletion-contraction bounds. The classes with degrees 4^10 and 3^4 4^7
need the finer voltage check, since the tree count alone need not suffice.
-/

-- Graph and circuit lemmas and enumeration checker by ajghergich.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1cd6c54925c4aebf36d094ff4adbc1126f1ddcb/proofs/oeis-a340708.R2.H3.lean#L18-L3875 (via LTS Wiki)

namespace A340708F.Enum

/- As in R1.H1 (#388743), hints consist of a permutation code followed
by a skip count. Each part uses a frequency-based prefix code, read
low bits first. The decoded lists are normal inputs to the covering proof.
No part of the packing procedure is assumed correct. -/
def perm20 (i : Nat) : Nat :=
  bif Nat.blt i 262 then (bif Nat.blt i 44 then (bif Nat.blt i 4 then (Nat.land (Nat.shiftRight 0xed0f2d4 (Nat.mul 7 (Nat.sub i 0))) 127)
  else (bif Nat.blt i 12 then (Nat.land (Nat.shiftRight 0x87105432008700a90098006400210032 (Nat.mul 16 (Nat.sub i 4))) 65535)
  else (Nat.land (Nat.shiftRight 0x987654321098756432109786543210009876543200009854320000978610000076543200006543210000765421000000a9210000008721000000983200000054100000006543000000765400000053420000006521000000433200000054210000007610000000432100000065320000005443000000762100000065100000000053000000006200000000520000000075000000006100000000510000000010 (Nat.mul 40 (Nat.sub i 12))) 1099511627775)))
  else (bif Nat.blt i 134 then (Nat.land (Nat.shiftRight 0x2a29a10874635120eceac82195914c87b2a190800986521010ea86402a5d8c80433a9080875421010eca4202a5944004c3b2a009876320152ec42021d5040054c39080987610014b2860021d9440054aa1080a96532010e642002a59484043a190809832100152a8640261d88402a2188006542310086642001955084032aa190065434200c8a4600150c840031a9208054432100c8a64201d5904002a19188076431000ca862001d590c803ab2108076321000ec86420194c8400004a9800009870000130ca0002a50c0004b180000a91000010ec000021d5000054b080008732000152a8000261500004c108000a932000130200001d9840003b21800065510000caa4000195400002a20800064530000c8a40001d94400029a0800065540000846200010c400003ab200007632000042200000c8400001910800000850000012e00000218000005400000063000000e800000104000002100000031 (Nat.mul 31 (Nat.sub i 44))) 2147483647)
  else (bif Nat.blt i 172 then (Nat.land (Nat.shiftRight 0x8796543210a987653210a8975432109876534210a79685312098756431209685743120a796853210a897653210a69574312065645342410098765410008765611000a965611000a963524100a796213000a897312000a96532100098764310008765431000a9873210008765432100a9656221009854321000a965432100867532100098764321009876542100978654100097863210009876711000a796851000a975643200a89732100098653210009876321000876532100087543210 (Nat.mul 40 (Nat.sub i 134))) 1099511627775)
  else (Nat.land (Nat.shiftRight 0x3a1930f34261ea86c3d90d0bb1918f67530846241d48502a1890645310cac2a1910d47b2918f56453ecea815084829a108766510ece4c30c84831a128f56431eca685d908c69b120f63120e8c6a5d9950fb32a0534231c8a685d994cb29890645320caa821d58d07b3290f65410ca6462021d48043b100a8700130c2021d04054180087650152a402a544054b10097300130a2021d4404c3880a965010e8602610c043b080754100eca00195040212880766000eca401d58803b1800753000e86001950003aa000615000ecc401d5800393080433000c8a201d90003b20807665006240000298000420000a700012a000258000398000720000800001c400030000020 (Nat.mul 23 (Nat.sub i 172))) 8388607))))
  else (bif Nat.blt i 532 then (bif Nat.blt i 352 then (Nat.land (Nat.shiftRight 0x32aa191880867530010ca6400218854004329a080863251010e84a2021d8540043a908008763420130a6820260c9c004c21b800a932510152c8a202a50d8404c38b0009872610150e4c202a54d88054193880a87542012ec86202621d8404c43908087761001310e6402560d0004c322900986543012d0ae8025690c004baa1800a864310152eca8025948c404bc32080978621010eca8602a5c54005438a800a943100152e2c002a085c004c310800a9726101308642026246000549890008765640130ca20021cc4800433a88008762100152a820025950c004bc31900a871600130a68402a61d50043a9a100a932610152c8a60261d90c043a11880a943210152642002a5914804c2a08009865320152a684029a54c00544b9800a897100130eca202a5950c04c218800983120010e862002615084043b2990075643000ecea8201d8c90402920980076214000c462a00190c940032909000765431 (Nat.mul 31 (Nat.sub i 262))) 2147483647)
  else (bif Nat.blt i 442 then (Nat.land (Nat.shiftRight 0x87654231a9756410a8753260a9987150a9534210a9534261a8756341a9987261a97643219786431098756432a9767261a974523198745231a897543098543120a9765432978631208753421087653120a9654310a963425198653270a9763120987631209864532198978610a9654231879681109876722198a73120a695312087645120a875643087867510a9743120a953624197864321a854217098756120a9875421987564219865432198654310a9765421a9645321a995a43076653210766543107643212065323130537241607654323176434210657391807675746265743210768532106554321065646350756453215473426175544361769521307564323176756421765443427653412064534210736251407665212065646351765342107564531076757461645321205443325176543120766532316554436276654342756431206543323176654321654342417564321076756432544321206554212065645310 (Nat.mul 32 (Nat.sub i 352))) 4294967295)
  else (Nat.land (Nat.shiftRight 0x3b3ab22928f675645352ed2b484261950cc904c3b329918986564436251ecca866463d5914c8483b32a1a120f675643210eca8a68421d5510cc987b3ab218906554323130010eec6240021950c480043aa18900087765342010ec86240021d8c8540043aa19188087432160010e64c2a0021d9504c0043b1a12880a9a871500150ea84c00261d8c944054ba989000a99871600152c8a46202a190c5c004c3b290800987642100150ea864002a1d508c0054bb190800a87461300130c6842002a1d8c48004c21b10800a86472510152ea846202a1d908c4054bb211880a97463520130c6a482025e19d44004c43b290809865323101310eca64021dd8848004c3b393080987542310130a8c4e20261d0c98404b42b8900086957120010eca842002a660c48004c32989000a95432100152a8624002a65a94c0043cb2a1800a9876521012ecac86002a61d9084043b2b21080a9756421010ae8c620025e08c580043cb29188097865341010ae84260021d9148c404c3b21a880a95432610152ec862002a1d9c9840542a193880987653420130e684c2021e58c840054c3aa080084735120010ec68240021d88c540043aa19300087645321 (Nat.mul 39 (Nat.sub i 442))) 549755813887)))
  else (bif Nat.blt i 712 then (bif Nat.blt i 622 then (Nat.land (Nat.shiftRight 0xa953724160a975543120a9655431209876435210a976534210a97643521098657421309876653120a976543120a954734261a976756421a998734261a876436271a99874635297968574109685643120978675212087763231309854734261987675642198766452319685627160879685312098869571208765434210a897653120986574321098a7643120978654312098978652319887965231959392817095944281709876757160a865742130a876757160a973625140a863427150a965646351a86453217086756431209786534210989685312098766542319876756432a897643210a89675312098a7543120876564321096a5743120a998756432a976756410a873625140a8635241709876543120986564532197867531208765645321a974635120a975643120987643421095847261309897863120a976756432a8975431208786753210875453421098754361209873625140a976656110a79654213097a6853210a965645321a786952130a976543210a98754321076653221207665432120757463521076736251406554433261764332413076544352417564434241757392618064533231306564534140655453426176746351207654434210 (Nat.mul 40 (Nat.sub i 532))) 1099511627775)
  else (Nat.land (Nat.shiftRight 0xa8977675322120767574536261407695845342916076655493827150008765643231100087654332413000a9767463512000a9745362613000a9985372416000a9986342715000a9766554312000a998756431200098767564312000a8656453217000a965545342610098767532311000a9986453211000a9766463523100a9766453623100a998767532210098878695741000989765543221009776856431200087869584312000988765543231009786958341100098966554817000989584726130008796854341200098879685312000a99887a6958400a9a89765321000a8979632311000a9a89786312000a8a79675312000a897867531200098978675312000a998a79631200098955473726000989483726150009554837261500087768473512000988564829170008776857431200095645392817000a9987463512000a9a87665611000a9986554212000a9767564312000a998635241700095847352615000978675323130009786958431100098767543422100a8976564321000a9a8656432210085544372716000a9987675716000a9987632711000a97695a4213000a9986554323100a9a69574312000a965644362510098968573412000877564632110009876544342100087856443212000a9a87362514000a9987362514000a996a574312000768574323110007665433231300075949392618000767594837160006564534231300076756453424100767564535251006574536261200076655443327100656453424140007674634251400000878574312000008776524130000087764231500000876564531000008765534120000087655431200000a874635120000098746351200000a974532160 (Nat.mul 56 (Nat.sub i 622))) 72057594037927935))
  else (bif Nat.blt i 802 then (Nat.land (Nat.shiftRight 0x989786756453329180988796858493827160a9a87665647352614098979695845332513098879685746352615098979685746332613000a99865745362612000a97675745362614000a87675546372415000a87675545342716000a9a865546352217000a9a876656443422100a9a876755443726100988795847342614000879695544392811000989796755443816000989796854332413000989786654332413000988796854332413000a9a8a7968574312000978695844342212000978675644382214000988776856342812000979695948362614000989776947332513000878695947362614000978665544332918000978675644332918000988795948362614000a97675546372415000a99865645342417000989786756432313000989665544332817000a99875645342514000988796958452313000978675645342918000a99876757463624100a9987674634251400000876564434221200000a97675745361400000a97574634251400000a87674634251400000a86574536261200000a99874633251300000a99874536261300000a9a874536261300000a97665643231100000a9a876643251200000a99854736241500000a86564436251700000a9a876654321200000a97675545332310000a9a876646352310000a99865646352710000989786756431200000989786756421200000878695844341200000989685433241300000879694435281100000989796755481600000879675433241300000989786433241300000879685433241300000a998a6957431200000879675843231200000a9a887967531200000989554437271600000979554838221600000876574737261100000966594636281700000978674636251200000878674636251200000988584634291700000988584534291700000979665639271800000877654534231300000a96574536261200000a99865643231700000a99876534271100000a99876754231100000987675434241100000987665433241300000a87665433241300000a87665547332510000a99876756453520000988765645342410000989776a53221300000a9a865543221700000a9767463425140000097867543324130 (Nat.mul 72 (Nat.sub i 712))) 4722366482869645213695)
  else (Nat.land (Nat.shiftRight 0xa99876755463724150a99876656473526140988796955443928110989796858473626140988786759483827160 (Nat.mul 72 (Nat.sub i 802))) 4722366482869645213695))))

def symBits (z : Nat) : Nat :=
  bif Nat.beq (Nat.land z 1) 0 then 3 else
  bif Nat.beq (Nat.land z 3) 1 then 5 else
  bif Nat.beq (Nat.land z 7) 3 then 8 else
  bif Nat.beq (Nat.land z 15) 7 then 11 else
  14

def symCode (z : Nat) : Nat :=
  bif Nat.beq (Nat.land z 1) 0 then Nat.add 0 (Nat.land (Nat.shiftRight z 1) 3) else
  bif Nat.beq (Nat.land z 3) 1 then Nat.add 4 (Nat.land (Nat.shiftRight z 2) 7) else
  bif Nat.beq (Nat.land z 7) 3 then Nat.add 12 (Nat.land (Nat.shiftRight z 3) 31) else
  bif Nat.beq (Nat.land z 15) 7 then Nat.add 44 (Nat.land (Nat.shiftRight z 4) 127) else
  Nat.add 172 (Nat.land (Nat.shiftRight z 4) 1023)

def skipBits (z : Nat) : Nat :=
  bif Nat.beq (Nat.land z 1) 0 then 2 else
  bif Nat.beq (Nat.land z 3) 1 then 4 else
  bif Nat.beq (Nat.land z 7) 3 then 7 else
  bif Nat.beq (Nat.land z 15) 7 then 10 else
  16

def skipCode (z : Nat) : Nat :=
  bif Nat.beq (Nat.land z 1) 0 then Nat.add 0 (Nat.land (Nat.shiftRight z 1) 1) else
  bif Nat.beq (Nat.land z 3) 1 then Nat.add 2 (Nat.land (Nat.shiftRight z 2) 3) else
  bif Nat.beq (Nat.land z 7) 3 then Nat.add 6 (Nat.land (Nat.shiftRight z 3) 15) else
  bif Nat.beq (Nat.land z 15) 7 then Nat.add 22 (Nat.land (Nat.shiftRight z 4) 63) else
  Nat.add 86 (Nat.land (Nat.shiftRight z 4) 4095)

def unpack20 : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, z =>
    let rest := Nat.shiftRight z (symBits z)
    let d := Nat.land (Nat.add (skipCode rest) 1) 4095
    Nat.add (Nat.mul 4096 (perm20 (symCode z))) d ::
      unpack20 k (Nat.shiftRight rest (skipBits rest))

end A340708F.Enum

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def deg (w : V → V → ℕ) (A : Finset V) (a : V) : ℕ := ∑ c ∈ A.erase a, w a c

def gmat (w : V → V → ℕ) (A S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then (if a = b then (deg w A a : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def tau (w : V → V → ℕ) (A : Finset V) (g : V) : ℤ := (gmat w A (A.erase g)).det

def Symm (w : V → V → ℕ) : Prop := ∀ a b, w a b = w b a

theorem det_eq_of_unit_row {M M' : Matrix V V ℤ} (y : V)
    (hy : ∀ b, M y b = if b = y then 1 else 0) (hy' : ∀ b, M' y b = if b = y then 1 else 0)
    (h : ∀ a b, b ≠ y → M a b = M' a b) : M.det = M'.det := by
  have key : ∀ N : Matrix V V ℤ, (∀ b, N y b = if b = y then 1 else 0) →
      N.det = (Matrix.of fun a b => if b = y then (if a = y then (1 : ℤ) else 0) else N a b).det := by
    intro N hN
    refine det_eq_of_forall_row_eq_smul_add_const (fun a => if a = y then 0 else N a y) y
      (by simp) ?_
    intro a b
    by_cases hay : a = y
    · subst hay
      by_cases hb : b = a
      · subst hb; simp [hN]
      · simp [hN, hb]
    · by_cases hb : b = y
      · subst hb; simp [hay]
      · simp [hay, hb, hN]
  rw [key M hy, key M' hy']
  congr 1
  ext a b
  by_cases hb : b = y
  · simp [hb]
  · simp [hb, h a b hb]

theorem det_row_add_unit (M : Matrix V V ℤ) (y : V) :
    (M.updateRow y (M y + Pi.single y 1)).det = M.det + (M.updateRow y (Pi.single y 1)).det := by
  rw [det_updateRow_add, updateRow_eq_self]

theorem gmat_row_not_mem {w : V → V → ℕ} {A S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    gmat w A S a b = if b = a then 1 else 0 := by
  unfold gmat
  simp only [ha, false_and, if_false]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem tau_eq_one_of_erase_empty (w : V → V → ℕ) (A : Finset V) (g : V) (h : A.erase g = ∅) :
    tau w A g = 1 := by
  unfold tau
  have : gmat w A (A.erase g) = 1 := by
    ext a b
    rw [gmat_row_not_mem (by simp [h])]
    by_cases hab : b = a
    · subst hab; simp
    · simp [hab, Ne.symm hab, Matrix.one_apply]
  rw [this, det_one]

theorem tau_eq_zero_of_isolated {w : V → V → ℕ} {A : Finset V} {g y : V} (hy : y ∈ A) (hyg : y ≠ g)
    (h : ∀ b ∈ A, b ≠ y → w y b = 0) : tau w A g = 0 := by
  unfold tau
  refine det_eq_zero_of_row_eq_zero y ?_
  intro b
  unfold gmat
  have hyS : y ∈ A.erase g := Finset.mem_erase.mpr ⟨hyg, hy⟩
  by_cases hb : b ∈ A.erase g
  · simp only [hyS, hb, and_self, if_true]
    by_cases hyb : y = b
    · subst hyb
      simp only [if_true]
      have : deg w A y = 0 := by
        unfold deg
        refine Finset.sum_eq_zero ?_
        intro c hc
        exact h c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
      simp [this]
    · simp only [hyb, if_false]
      have := h b (Finset.mem_of_mem_erase hb) (Ne.symm hyb)
      simp [this]
  · have hyb : y ≠ b := fun e => hb (e ▸ hyS)
    simp [hb, hyb]

def dec (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if (a = y ∧ b = u) ∨ (a = u ∧ b = y) then w a b - 1 else w a b

def move (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if a = u then w u b + w y b else if b = u then w a u + w a y else w a b

theorem dec_symm {w : V → V → ℕ} (hw : Symm w) (y u : V) : Symm (dec w y u) := by
  intro a b
  unfold dec
  by_cases h1 : (a = y ∧ b = u) ∨ (a = u ∧ b = y)
  · have h2 : (b = y ∧ a = u) ∨ (b = u ∧ a = y) := by tauto
    simp [h1, h2, hw a b]
  · have h2 : ¬((b = y ∧ a = u) ∨ (b = u ∧ a = y)) := by tauto
    simp [h1, h2, hw a b]

theorem move_symm {w : V → V → ℕ} (hw : Symm w) (y u : V) : Symm (move w y u) := by
  intro a b
  unfold move
  by_cases ha : a = u <;> by_cases hb : b = u
  · subst ha; subst hb; rfl
  · simp [ha, hb, hw u b, hw y b]
  · simp [ha, hb, hw a u, hw a y]
  · simp [ha, hb, hw a b]

theorem deg_dec_of_ne {w : V → V → ℕ} {A : Finset V} {y u a : V} (hay : a ≠ y) (hau : a ≠ u) :
    deg (dec w y u) A a = deg w A a := by
  unfold deg dec
  refine Finset.sum_congr rfl ?_
  intro c _
  simp [hay, hau]

theorem deg_dec_self {w : V → V → ℕ} {A : Finset V} {y u : V} (hu : u ∈ A) (hyu : y ≠ u)
    (hpos : 1 ≤ w y u) : deg (dec w y u) A y + 1 = deg w A y := by
  unfold deg
  have hmem : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have h1 : dec w y u y u = w y u - 1 := by simp [dec]
  have h2 : ∑ c ∈ (A.erase y).erase u, dec w y u y c = ∑ c ∈ (A.erase y).erase u, w y c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase hc
    simp [dec, hcu, hyu]
  rw [h1, h2]
  omega

theorem deg_move {w : V → V → ℕ} {A : Finset V} {y u a : V} (hu : u ∈ A) (hyu : y ≠ u)
    (hay : a ≠ y) (hau : a ≠ u) (hy : y ∈ A) :
    deg (move w y u) (A.erase y) a = deg w A a := by
  unfold deg
  have hu1 : u ∈ (A.erase y).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hau, Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩⟩
  have hy2 : y ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hay, hy⟩
  have hu2 : u ∈ (A.erase a).erase y :=
    Finset.mem_erase.mpr ⟨Ne.symm hyu, Finset.mem_erase.mpr ⟨Ne.symm hau, hu⟩⟩
  rw [← Finset.add_sum_erase _ _ hu1, ← Finset.add_sum_erase _ _ hy2, ← Finset.add_sum_erase _ _ hu2]
  have e1 : move w y u a u = w a u + w a y := by simp [move, hau]
  have e2 : ((A.erase y).erase a).erase u = ((A.erase a).erase y).erase u := by
    ext x; simp only [Finset.mem_erase]; tauto
  have e3 : ∑ c ∈ ((A.erase a).erase y).erase u, move w y u a c =
      ∑ c ∈ ((A.erase a).erase y).erase u, w a c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase hc
    simp [move, hau, hcu]
  rw [e1, e2, e3]
  ring

theorem tau_dc {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A) (hyu : y ≠ u)
    (hpos : 1 ≤ w y u) :
    tau w A u = tau (dec w y u) A u + tau (move w y u) (A.erase y) u := by
  unfold tau
  set S := A.erase u with hS
  have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyu, hy⟩
  set M₁ := gmat (dec w y u) A S with hM₁
  have hM : gmat w A S = M₁.updateRow y (M₁ y + Pi.single y 1) := by
    ext a b
    by_cases hay : a = y
    · subst hay
      rw [updateRow_self]
      simp only [Pi.add_apply, hM₁]
      unfold gmat
      by_cases hb : b ∈ S
      · simp only [hyS, hb, and_self, if_true]
        by_cases hab : a = b
        · subst hab
          have := deg_dec_self (w := w) (A := A) hu hyu hpos
          simp only [if_true, Pi.single_eq_same]
          rw [← this]; push_cast; ring
        · have hbu : b ≠ u := Finset.ne_of_mem_erase hb
          simp [hab, Ne.symm hab, dec, hbu, hyu]
      · have hab : a ≠ b := fun e => hb (e ▸ hyS)
        simp [hb, hab, Ne.symm hab]
    · rw [updateRow_ne hay]
      simp only [hM₁]
      unfold gmat
      by_cases hab' : a ∈ S ∧ b ∈ S
      · have hau : a ≠ u := Finset.ne_of_mem_erase hab'.1
        simp only [hab', and_self, if_true]
        by_cases hab : a = b
        · simp [hab, deg_dec_of_ne (w := w) (A := A) (y := y) (u := u) (hab ▸ hay) (hab ▸ hau)]
        · simp [hab, dec, hay, hau]
      · simp [hab']
  rw [hM, det_row_add_unit]
  congr 1
  refine det_eq_of_unit_row y ?_ ?_ ?_
  · intro b
    rw [updateRow_self]
    by_cases hb : b = y
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro a b hby
    by_cases hay : a = y
    · subst hay
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hby, Pi.single_apply]
    · rw [updateRow_ne hay]
      simp only [hM₁]
      have hSS : (A.erase y).erase u = S.erase y := by
        rw [hS, Finset.erase_right_comm]
      rw [hSS]
      unfold gmat
      by_cases haS : a ∈ S
      · have hau : a ≠ u := Finset.ne_of_mem_erase haS
        have haA : a ∈ A := Finset.mem_of_mem_erase haS
        have haS' : a ∈ S.erase y := Finset.mem_erase.mpr ⟨hay, haS⟩
        by_cases hbS : b ∈ S
        · have hbS' : b ∈ S.erase y := Finset.mem_erase.mpr ⟨hby, hbS⟩
          have hbu : b ≠ u := Finset.ne_of_mem_erase hbS
          simp only [haS, hbS, haS', hbS', and_self, if_true]
          by_cases hab : a = b
          · simp [hab, deg_dec_of_ne (w := w) (A := A) (y := y) (u := u) (hab ▸ hay) (hab ▸ hau),
              deg_move (w := w) hu hyu (hab ▸ hay) (hab ▸ hau) hy]
          · simp [hab, dec, move, hay, hau, hbu]
        · have hbS' : b ∉ S.erase y := fun h => hbS (Finset.mem_of_mem_erase h)
          simp [hbS, hbS']
      · have haS' : a ∉ S.erase y := fun h => haS (Finset.mem_of_mem_erase h)
        simp [haS, haS']

theorem gmat_full_symm {w : V → V → ℕ} (hw : Symm w) (A : Finset V) :
    (gmat w A A)ᵀ = gmat w A A := by
  ext a b
  simp only [transpose_apply]
  unfold gmat
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases h : a ∈ A ∧ b ∈ A
    · have h' : b ∈ A ∧ a ∈ A := ⟨h.2, h.1⟩
      simp [h, h', hab, hba, hw b a]
    · have h' : ¬(b ∈ A ∧ a ∈ A) := fun x => h ⟨x.2, x.1⟩
      simp [h, h', hab, hba]

theorem gmat_full_mulVec {w : V → V → ℕ} (A : Finset V) :
    (gmat w A A) *ᵥ (fun a => if a ∈ A then (1 : ℤ) else 0) = 0 := by
  ext a
  simp only [mulVec, dotProduct, Pi.zero_apply]
  by_cases ha : a ∈ A
  · have h1 : ∑ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) = ∑ b ∈ A, gmat w A A a b := by
      have e : ∀ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) =
          if b ∈ A then gmat w A A a b else 0 := by
        intro b; split_ifs <;> simp
      simp_rw [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.add_sum_erase _ _ ha]
    have h2 : gmat w A A a a = (deg w A a : ℤ) := by simp [gmat, ha]
    have h3 : ∑ b ∈ A.erase a, gmat w A A a b = -(deg w A a : ℤ) := by
      unfold deg
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' : b ∈ A := Finset.mem_of_mem_erase hb
      have hne : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      simp [gmat, ha, hb', hne]
    rw [h2, h3]; ring
  · refine Finset.sum_eq_zero ?_
    intro b _
    rw [gmat_row_not_mem ha]
    by_cases hb : b = a
    · subst hb; simp [ha]
    · simp [hb]

theorem tau_eq_adjugate {w : V → V → ℕ} {A : Finset V} {g : V} :
    tau w A g = adjugate (gmat w A A) g g := by
  rw [adjugate_apply]
  unfold tau
  refine det_eq_of_unit_row g ?_ ?_ ?_
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro b
    rw [updateRow_self]
    by_cases hb : b = g
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro a b hb
    by_cases ha : a = g
    · subst ha
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hb, Pi.single_apply]
    · rw [updateRow_ne ha]
      unfold gmat
      simp [Finset.mem_erase, ha, hb]

theorem adjugate_col_const {w : V → V → ℕ} {A : Finset V} {g a : V} (hg : g ∈ A) (ha : a ∈ A) :
    adjugate (gmat w A A) a g = adjugate (gmat w A A) g g := by
  set K := gmat w A A with hK
  set one : V → ℤ := fun a => if a ∈ A then (1 : ℤ) else 0 with hone
  set K' := K.updateRow g (K g + Pi.single g 1) with hK'
  have hmul : K' *ᵥ one = Pi.single g 1 := by
    ext c
    by_cases hc : c = g
    · subst hc
      have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_self, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_eq_same]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hone, hg]
    · have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_ne hc]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hc]
  have hadj : ∀ c, adjugate K' c g = adjugate K c g := by
    intro c
    rw [adjugate_apply, adjugate_apply, hK', updateRow_idem]
  have hcol : ∀ c, c ∈ A → adjugate K' c g = K'.det := by
    intro c hc
    have h1 : (adjugate K' * K') *ᵥ one = K'.det • one := by
      rw [adjugate_mul, smul_mulVec, one_mulVec]
    rw [← mulVec_mulVec, hmul] at h1
    have h2 := congrFun h1 c
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single g] at h2
    · simpa [hone, hc] using h2
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ g) h
  rw [← hadj a, ← hadj g, hcol a ha, hcol g hg]

theorem tau_ground {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g g' : V} (hg : g ∈ A)
    (hg' : g' ∈ A) : tau w A g = tau w A g' := by
  rw [tau_eq_adjugate, tau_eq_adjugate]
  have hsymm : ∀ a b, adjugate (gmat w A A) a b = adjugate (gmat w A A) b a := by
    intro a b
    have := adjugate_transpose (gmat w A A)
    rw [gmat_full_symm hw] at this
    have h2 := congrFun (congrFun this a) b
    simpa [transpose_apply] using h2.symm
  rw [← adjugate_col_const (w := w) hg hg', hsymm g' g, adjugate_col_const (w := w) hg' hg]

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def degs (w : V → V → ℕ) (A : Finset V) : Multiset ℕ := A.val.map (deg w A)

def dsum (w : V → V → ℕ) (A : Finset V) : ℕ := ∑ a ∈ A, deg w A a

theorem degs_sum (w : V → V → ℕ) (A : Finset V) : (degs w A).sum = dsum w A := rfl

theorem degs_card (w : V → V → ℕ) (A : Finset V) : Multiset.card (degs w A) = A.card := by
  simp [degs]

def Simple (w : V → V → ℕ) (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1

theorem dec_comm (w : V → V → ℕ) (y u : V) : dec w y u = dec w u y := by
  funext a b
  unfold dec
  by_cases h : (a = y ∧ b = u) ∨ (a = u ∧ b = y)
  · have h' : (a = u ∧ b = y) ∨ (a = y ∧ b = u) := h.symm
    simp [h, h']
  · have h' : ¬((a = u ∧ b = y) ∨ (a = y ∧ b = u)) := fun x => h x.symm
    simp [h, h']

theorem le_deg {w : V → V → ℕ} {A : Finset V} {y u : V} (hu : u ∈ A) (hyu : y ≠ u) :
    w y u ≤ deg w A y := by
  unfold deg
  have hmem : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  exact Finset.single_le_sum (f := fun c => w y c) (fun _ _ => Nat.zero_le _) hmem

theorem deg_move_self {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    deg (move w y u) (A.erase y) u + w u y + w y u = deg w A u + deg w A y := by
  unfold deg
  have h1 : y ∈ A.erase u := Finset.mem_erase.mpr ⟨hyu, hy⟩
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  have e2 : (A.erase u).erase y = (A.erase y).erase u := by
    ext x; simp only [Finset.mem_erase]; tauto
  have e3 : ∑ c ∈ (A.erase y).erase u, move w y u u c =
      ∑ c ∈ (A.erase y).erase u, w u c + ∑ c ∈ (A.erase y).erase u, w y c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    simp [move]
  rw [e2, e3]
  ring

theorem val_split {A : Finset V} {y : V} (hy : y ∈ A) : A.val = y ::ₘ (A.erase y).val := by
  rw [Finset.erase_val, Multiset.cons_erase hy]

def restDegs (w : V → V → ℕ) (A : Finset V) (y u : V) : Multiset ℕ :=
  ((A.erase y).erase u).val.map (deg w A)

theorem degs_split {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) : degs w A = deg w A y ::ₘ deg w A u ::ₘ restDegs w A y u := by
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  unfold degs restDegs
  rw [val_split hy, val_split h2, Multiset.map_cons, Multiset.map_cons]

theorem degs_dec {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (h1 : 1 ≤ w y u) (h2 : 1 ≤ w u y) :
    degs (dec w y u) A = (deg w A y - 1) ::ₘ (deg w A u - 1) ::ₘ restDegs w A y u := by
  rw [degs_split (w := dec w y u) hy hu hyu]
  have e1 : deg (dec w y u) A y = deg w A y - 1 := by
    have := deg_dec_self (w := w) (A := A) hu hyu h1
    omega
  have e2 : deg (dec w y u) A u = deg w A u - 1 := by
    have := deg_dec_self (w := w) (A := A) hy (Ne.symm hyu) h2
    rw [dec_comm]
    omega
  have e3 : restDegs (dec w y u) A y u = restDegs w A y u := by
    unfold restDegs
    refine Multiset.map_congr rfl ?_
    intro a ha
    have ha' : a ∈ (A.erase y).erase u := ha
    have hau : a ≠ u := Finset.ne_of_mem_erase ha'
    have hay : a ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
    exact deg_dec_of_ne hay hau
  rw [e1, e2, e3]

theorem degs_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    degs (move w y u) (A.erase y) =
      (deg w A u + deg w A y - w u y - w y u) ::ₘ restDegs w A y u := by
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  unfold degs restDegs
  rw [val_split h2, Multiset.map_cons]
  have e1 : deg (move w y u) (A.erase y) u = deg w A u + deg w A y - w u y - w y u := by
    have := deg_move_self (w := w) hy hu hyu
    omega
  rw [e1]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro a ha
  have ha' : a ∈ (A.erase y).erase u := ha
  have hau : a ≠ u := Finset.ne_of_mem_erase ha'
  have hay : a ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
  exact deg_move hu hyu hay hau hy

theorem dsum_dec {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (h1 : 1 ≤ w y u) (h2 : 1 ≤ w u y) :
    dsum (dec w y u) A + 2 = dsum w A := by
  rw [← degs_sum, ← degs_sum, degs_dec hy hu hyu h1 h2, degs_split (w := w) hy hu hyu]
  simp only [Multiset.sum_cons]
  have a1 := le_deg (w := w) hu hyu
  have a2 := le_deg (w := w) hy (Ne.symm hyu)
  omega

theorem dsum_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    dsum (move w y u) (A.erase y) + w u y + w y u = dsum w A := by
  rw [← degs_sum, ← degs_sum, degs_move hy hu hyu, degs_split (w := w) hy hu hyu]
  simp only [Multiset.sum_cons]
  have a1 := le_deg (w := w) hu hyu
  have a2 := le_deg (w := w) hy (Ne.symm hyu)
  omega

theorem tau_nonneg : ∀ (n : ℕ) (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A →
    A.card + dsum w A ≤ n → 0 ≤ tau w A g := by
  intro n
  induction n with
  | zero =>
    intro w A g _ hg hn
    have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    intro w A g hw hg hn
    by_cases hE : A.erase g = ∅
    · rw [tau_eq_one_of_erase_empty w A g hE]; exact zero_le_one
    · obtain ⟨y, hyE⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : y ∈ A := Finset.mem_of_mem_erase hyE
      have hyg : y ≠ g := Finset.ne_of_mem_erase hyE
      by_cases hiso : ∀ b ∈ A, b ≠ y → w y b = 0
      · rw [tau_eq_zero_of_isolated hy hyg hiso]
      · push Not at hiso
        obtain ⟨u, hu, huy, hwu⟩ := hiso
        have hyu : y ≠ u := Ne.symm huy
        have h1 : 1 ≤ w y u := Nat.one_le_iff_ne_zero.mpr hwu
        have h2 : 1 ≤ w u y := by rw [hw u y]; exact h1
        rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
        have d1 := dsum_dec (w := w) hy hu hyu h1 h2
        have d2 := dsum_move (w := w) hy hu hyu
        have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
        refine add_nonneg ?_ ?_
        · exact ih (dec w y u) A u (dec_symm hw y u) hu (by omega)
        · exact ih (move w y u) (A.erase y) u (move_symm hw y u)
            (Finset.mem_erase.mpr ⟨huy, hu⟩) (by omega)

theorem tau_nonneg' {w : V → V → ℕ} {A : Finset V} {g : V} (hw : Symm w) (hg : g ∈ A) :
    0 ≤ tau w A g := tau_nonneg _ w A g hw hg le_rfl

def Adj (w : V → V → ℕ) (A : Finset V) (a b : V) : Prop := a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ 0 < w a b

def Conn (w : V → V → ℕ) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (Adj w A) a b

theorem conn_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hw : Symm w) (hy : y ∈ A)
    (hu : u ∈ A) (hyu : y ≠ u) (hc : Conn w A) : Conn (move w y u) (A.erase y) := by
  intro a ha b hb
  have hay : a ≠ y := Finset.ne_of_mem_erase ha
  have hby : b ≠ y := Finset.ne_of_mem_erase hb
  have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  have step : ∀ x x', Adj w A x x' → Relation.ReflTransGen (Adj (move w y u) (A.erase y))
      (if x = y then u else x) (if x' = y then u else x') := by
    intro x x' hxx
    obtain ⟨hx, hx', hne, hpos⟩ := hxx
    by_cases hxy : x = y
    · subst hxy
      have hx'y : x' ≠ x := Ne.symm hne
      simp only [if_true, hx'y, if_false]
      by_cases hx'u : x' = u
      · subst hx'u; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨huE, Finset.mem_erase.mpr ⟨hx'y, hx'⟩, Ne.symm hx'u, ?_⟩
        simp only [move, if_true]
        omega
    · by_cases hx'y : x' = y
      · subst hx'y
        simp only [hxy, if_false, if_true]
        by_cases hxu : x = u
        · subst hxu; exact Relation.ReflTransGen.refl
        · refine Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, huE, hxu, ?_⟩
          simp only [move, hxu, if_false, if_true]
          omega
      · simp only [hxy, hx'y, if_false]
        refine Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩,
          Finset.mem_erase.mpr ⟨hx'y, hx'⟩, hne, ?_⟩
        unfold move
        by_cases hxu : x = u
        · simp only [hxu, if_true]
          subst hxu
          omega
        · by_cases hx'u : x' = u
          · simp only [hxu, hx'u, if_false, if_true]
            subst hx'u
            omega
          · simp only [hxu, hx'u, if_false]
            exact hpos
  have key : ∀ a' b', Relation.ReflTransGen (Adj w A) a' b' →
      Relation.ReflTransGen (Adj (move w y u) (A.erase y))
        (if a' = y then u else a') (if b' = y then u else b') := by
    intro a' b' h0
    induction h0 with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxx ih => exact ih.trans (step _ _ hxx)
  simpa [hay, hby] using key a b (hc a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))

theorem tau_pos : ∀ (n : ℕ) (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A →
    Conn w A → A.card ≤ n → 0 < tau w A g := by
  intro n
  induction n with
  | zero =>
    intro w A g _ hg _ hn
    have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    intro w A g hw hg hc hn
    by_cases hE : A.erase g = ∅
    · rw [tau_eq_one_of_erase_empty w A g hE]; exact zero_lt_one
    · obtain ⟨y, hyE⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : y ∈ A := Finset.mem_of_mem_erase hyE
      have hyg : y ≠ g := Finset.ne_of_mem_erase hyE
      have hpath := hc y hy g hg
      rcases Relation.ReflTransGen.cases_head hpath with h | ⟨u, hadj, _⟩
      · exact absurd h hyg
      · obtain ⟨_, hu, hyu, hpos⟩ := hadj
        have h1 : 1 ≤ w y u := hpos
        rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
        have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
        have p1 : 0 ≤ tau (dec w y u) A u := tau_nonneg' (dec_symm hw y u) hu
        have p2 : 0 < tau (move w y u) (A.erase y) u :=
          ih (move w y u) (A.erase y) u (move_symm hw y u)
            (Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩) (conn_move hw hy hu hyu hc) (by omega)
        linarith

end A340708F

namespace A340708F.Enum

structure Cls where
  v : Nat
  P : Nat
  pairs : List (Nat × Nat)
  inc : List (List Nat)
  degs : List Nat

def pos (v i j : Nat) : Nat := i * v - i * (i + 1) / 2 + (j - i - 1)

def upos (v a b : Nat) : Nat := bif Nat.blt a b then pos v a b else pos v b a

def nb (c k : Nat) : Nat := Nat.mod (Nat.shiftRight c k) 2

def pb (p b q : Nat) : Nat := nb b (Nat.sub (Nat.sub p 1) q)

def ones (p b : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs

def decd (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs

def ovr (C : Cls) (p b i : Nat) : Bool :=
  Nat.blt (C.degs.getD i 0) (ones p b (C.inc.getD i [])) ||
    Nat.blt (Nat.sub (Nat.sub C.v 1) (C.degs.getD i 0))
      (Nat.sub (decd p (C.inc.getD i [])) (ones p b (C.inc.getD i [])))

def sg (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (Nat.mul 4 i)) 16

def permOK (C : Cls) (s : Nat) : Bool :=
  (List.range C.v).all (fun i =>
    Nat.blt (sg s i) C.v && Nat.beq (C.degs.getD (sg s i) 0) (C.degs.getD i 0)) &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    Nat.beq i j || !(Nat.beq (sg s i) (sg s j))))

def walk (v s p b : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, j) :: rest, q =>
    bif Nat.blt q p then
      bif Nat.blt (upos v (sg s i) (sg s j)) p then
        bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
          walk v s p b rest (Nat.add q 1)
        else Nat.beq (pb p b q) 1
      else false
    else false

def symCheck (C : Cls) (s p b : Nat) : Bool := permOK C s && walk C.v s p b C.pairs 0

def zipW (p ci : Nat) : List Nat → List Nat → List Nat
  | w :: ws, cj :: cs => Nat.add (Nat.mul p w) (Nat.mul ci cj) :: zipW p ci ws cs
  | _, _ => []

def elimRows (p : Nat) : List Nat → List (List Nat) → List (List Nat)
  | ci :: c', r :: rs => zipW p ci r c' :: elimRows p c' rs
  | _, _ => []

def elimMu (p mu0 : Nat) : List Nat → List Nat → List Nat
  | m :: ms, ci :: cs => Nat.add (Nat.mul p m) (Nat.mul ci mu0) :: elimMu p mu0 ms cs
  | _, _ => []

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

def detQ : Nat → List Nat → List (List Nat) → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
    match ms with
    | [] => (m0, 1)
    | _ :: _ =>
      ((detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).1,
       Nat.mul (detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).2
         (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
  | _ + 1, _, _ => (0, 0)

def rowOf (v P c i : Nat) : List Nat :=
  (List.range' (i + 1) (v - 1 - i)).map (fun j => nb c (Nat.sub (Nat.sub P 1) (pos v i j)))

def rowsOf (v P c : Nat) : List (List Nat) := (List.range v).map (rowOf v P c)

def tauLe (C : Cls) (B c : Nat) : Bool :=
  match rowsOf C.v C.P c with
  | mus :: rs =>
    Nat.blt 0 (detQ C.v mus rs).2 && Nat.ble (detQ C.v mus rs).1 (Nat.mul B (detQ C.v mus rs).2)
  | [] => false

def leafCheck (C : Cls) (B : Nat) (exc : List Nat) (c : Nat) : Bool :=
  tauLe C B c || exc.contains c

inductive Step where
  | stop (certs : List Nat)
  | fail
  | cont (certs : List Nat)

def nodeStep (C : Cls) (p b hi hj : Nat) (certs : List Nat) : Step :=
  bif ovr C p b hi || ovr C p b hj then Step.stop certs else
  match certs with
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 1048576) 0 then
      (bif symCheck C (Nat.div c 1048576) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def visit (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' => bif leafCheck C B exc b then some certs' else none
  | (i, j) :: rest, p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' =>
      match visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs' with
      | none => none
      | some c1 => visit C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1) i j c1

def visitList (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → Bool
  | [], certs => certs.isEmpty
  | (p, b, hi, hj) :: rest, certs =>
    match visit C B exc (C.pairs.drop p) p b hi hj certs with
    | some c1 => visitList C B exc rest c1
    | none => false

def chk (C : Cls) (B : Nat) (exc : List Nat) (ch : List (Nat × Nat × Nat × Nat) × List Nat) : Bool :=
  visitList C B exc ch.1 ch.2

def tiles (P : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Bool
  | [], nxt => Nat.beq nxt (Nat.pow 2 P)
  | (p, b, _, _) :: rest, nxt =>
    Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
      tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))

def wf (C : Cls) : Bool :=
  Nat.blt 1 C.v && Nat.blt C.v 16 && Nat.beq C.pairs.length C.P && Nat.beq C.degs.length C.v &&
  Nat.beq C.inc.length C.v &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    !(Nat.blt i j) || (Nat.blt (pos C.v i j) C.P && Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).1 i &&
      Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).2 j))) &&
  (List.range C.P).all (fun q =>
    Nat.blt (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 &&
    Nat.blt (C.pairs.getD q (0, 0)).2 C.v &&
    Nat.beq (pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2) q) &&
  (List.range C.v).all (fun i =>
    C.inc.getD i [] == ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j))

def lapSum (C : Cls) (c : Nat) (ys : List Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)

def degSum (C : Cls) (c : Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)

def pairOK (C : Cls) (T c a b : Nat) (cert : Nat × Nat × List Nat) : Bool :=
  Nat.blt 0 cert.1 && Nat.blt 0 cert.2.1 && Nat.ble cert.2.1 T &&
  Nat.ble (cert.2.2.getD b 0) (cert.2.2.getD a 0) &&
  Nat.beq (Nat.mod (Nat.mul cert.2.1 (Nat.sub (cert.2.2.getD a 0) (cert.2.2.getD b 0))) cert.1) 0 &&
  (List.range C.v).all (fun i => Nat.beq i b ||
    Nat.beq (Nat.mul (degSum C c i (List.range C.v)) (cert.2.2.getD i 0))
      (Nat.add (lapSum C c cert.2.2 i (List.range C.v)) (bif Nat.beq i a then cert.1 else 0)))

def pairsOK (C : Cls) (T c : Nat) : List (Nat × Nat) → List (Nat × Nat × List Nat) → Bool
  | [], [] => true
  | (a, b) :: ps, cert :: cs => pairOK C T c a b cert && pairsOK C T c ps cs
  | _, _ => false

def excOK (C : Cls) (T c : Nat) (certs : List (Nat × Nat × List Nat)) : Bool :=
  pairsOK C T c C.pairs certs

end A340708F.Enum

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def gmatW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then
      (if a = b then ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def detW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : ℤ := (gmatW μ w S).det

theorem gmatW_diag {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a : V} (ha : a ∈ S) :
    gmatW μ w S a a = ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) := by
  simp [gmatW, ha]

theorem gmatW_off {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : gmatW μ w S a b = -(w a b : ℤ) := by
  simp [gmatW, ha, hb, hab]

theorem gmatW_out {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (h : ¬(a ∈ S ∧ b ∈ S)) :
    gmatW μ w S a b = if a = b then 1 else 0 := by
  unfold gmatW
  rw [if_neg h]

theorem tau_eq_detW {w : V → V → ℕ} {A : Finset V} {g : V} (hg : g ∈ A) :
    tau w A g = detW (fun a => w a g) w (A.erase g) := by
  unfold tau detW
  congr 1
  ext a b
  unfold gmat gmatW
  by_cases h : a ∈ A.erase g ∧ b ∈ A.erase g
  · rw [if_pos h, if_pos h]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      congr 1
      unfold deg
      have hga : g ∈ A.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase h.1).symm, hg⟩
      rw [← Finset.add_sum_erase _ _ hga]
      have e : (A.erase a).erase g = (A.erase g).erase a := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [e]
    · rw [if_neg hab, if_neg hab]
  · rw [if_neg h, if_neg h]

theorem detW_empty (μ : V → ℕ) (w : V → V → ℕ) : detW μ w ∅ = 1 := by
  unfold detW
  have : gmatW μ w ∅ = 1 := by
    ext a b
    rw [gmatW_out (by simp)]
    simp [Matrix.one_apply]
  rw [this, det_one]

def pivot (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) (x : V) : ℕ := μ x + ∑ c ∈ S.erase x, w x c

def elimW (p : ℕ) (w : V → V → ℕ) (x : V) : V → V → ℕ := fun a b => p * w a b + w a x * w x b

def elimMuF (p : ℕ) (μ : V → ℕ) (w : V → V → ℕ) (x : V) : V → ℕ := fun a => p * μ a + w a x * μ x

theorem detW_eq_zero_of_pivot {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S)
    (hp : pivot μ w S x = 0) : detW μ w S = 0 := by
  unfold detW
  refine det_eq_zero_of_row_eq_zero x ?_
  intro b
  unfold pivot at hp
  by_cases hb : b ∈ S
  · by_cases hxb : x = b
    · subst hxb
      rw [gmatW_diag hx, hp]; rfl
    · rw [gmatW_off hx hb hxb]
      have hmem : b ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxb, hb⟩
      have h1 : w x b ≤ ∑ c ∈ S.erase x, w x c :=
        Finset.single_le_sum (f := fun c => w x c) (fun _ _ => Nat.zero_le _) hmem
      have : w x b = 0 := by omega
      simp [this]
  · have hxb : x ≠ b := fun e => hb (e ▸ hx)
    rw [gmatW_out (fun h => hb h.2)]
    simp [hxb]

theorem detW_elim {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S) :
    ((pivot μ w S x : ℕ) : ℤ) ^ (S.card - 1) * detW μ w S =
      ((pivot μ w S x : ℕ) : ℤ) *
        detW (elimMuF (pivot μ w S x) μ w x) (elimW (pivot μ w S x) w x) (S.erase x) := by
  generalize hp : pivot μ w S x = p
  set M := gmatW μ w S with hM
  set T := S.erase x with hT
  set M₃ := gmatW (elimMuF p μ w x) (elimW p w x) T with hM₃
  let k : V → ℤ := fun a => if a ∈ T then (p : ℤ) else 1
  let c : V → ℤ := fun a => if a ∈ T then (w a x : ℤ) else 0
  let M₁ : Matrix V V ℤ := Matrix.of fun a b => k a * M a b
  let M₂ : Matrix V V ℤ := fun a b => M₁ a b + c a * M₁ x b
  have hxT : x ∉ T := by simp [hT]
  have hMxx : M x x = (p : ℤ) := by
    rw [hM, gmatW_diag hx, ← hp]; rfl
  have d1 : M₁.det = (p : ℤ) ^ (S.card - 1) * M.det := by
    rw [show M₁.det = (∏ a, k a) * M.det from det_mul_column k M]
    congr 1
    simp only [k]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hT, Finset.card_erase_of_mem hx]
  have d2 : M₂.det = M₁.det :=
    det_eq_of_forall_row_eq_smul_add_const c x (by simp [c, hxT]) (fun _ _ => rfl)
  have hM₁x : ∀ b, M₁ x b = M x b := by
    intro b
    simp [M₁, k, hxT]

  have hrowx : ∀ b, M₂ x b = M x b := by
    intro b
    simp [M₂, c, hxT, hM₁x]
  have hout : ∀ a b, a ∉ T → a ≠ x → M₂ a b = if a = b then 1 else 0 := by
    intro a b ha hax
    have haS : a ∉ S := fun h => ha (Finset.mem_erase.mpr ⟨hax, h⟩)
    simp only [M₂, M₁, c, k, ha, if_false, Matrix.of_apply, one_mul, zero_mul, add_zero]
    rw [hM, gmatW_out (fun h => haS h.1)]
  have hin : ∀ a b, a ∈ T → M₂ a b = (p : ℤ) * M a b + (w a x : ℤ) * M x b := by
    intro a b ha
    simp only [M₂, M₁, c, k, ha, if_true, Matrix.of_apply, hxT, if_false, one_mul]
  have hcolx : ∀ a, M₂ a x = if a = x then (p : ℤ) else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax; rw [hrowx, hMxx]; simp
    · by_cases haT : a ∈ T
      · have haS : a ∈ S := Finset.mem_of_mem_erase haT
        rw [hin a x haT, hMxx, hM, gmatW_off haS hx hax, if_neg hax]
        ring
      · rw [hout a x haT hax]
        simp [hax]
  have hmain : ∀ a b, a ≠ x → b ≠ x → M₂ a b = M₃ a b := by
    intro a b hax hbx
    by_cases haT : a ∈ T
    · have haS : a ∈ S := Finset.mem_of_mem_erase haT
      rw [hin a b haT]
      by_cases hbT : b ∈ T
      · have hbS : b ∈ S := Finset.mem_of_mem_erase hbT
        by_cases hab : a = b
        · subst hab
          rw [hM, hM₃, gmatW_diag haS, gmatW_off hx haS (Ne.symm hax), gmatW_diag haT]
          have hxa : x ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, hx⟩
          have e1 : (S.erase a).erase x = T.erase a := by
            ext z; simp only [hT, Finset.mem_erase]; tauto
          have h1 : ∑ c ∈ S.erase a, w a c = w a x + ∑ c ∈ T.erase a, w a c := by
            rw [← Finset.add_sum_erase _ _ hxa, e1]
          have h2 : p = μ x + (w x a + ∑ c ∈ T.erase a, w x c) := by
            rw [← hp]; unfold pivot
            rw [← Finset.add_sum_erase _ _ haT]
          have h3 : ∑ c ∈ T.erase a, elimW p w x a c =
              p * ∑ c ∈ T.erase a, w a c + w a x * ∑ c ∈ T.erase a, w x c := by
            unfold elimW
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          rw [h1, h3]
          unfold elimMuF
          have h2' : (p : ℤ) = (μ x : ℤ) + ((w x a : ℤ) + ((∑ c ∈ T.erase a, w x c : ℕ) : ℤ)) := by
            exact_mod_cast h2
          push_cast
          push_cast at h2'
          linear_combination (w a x : ℤ) * h2'
        · rw [hM, hM₃, gmatW_off haS hbS hab, gmatW_off hx hbS (Ne.symm hbx), gmatW_off haT hbT hab]
          unfold elimW
          push_cast
          ring
      · have hbS : b ∉ S := fun h => hbT (Finset.mem_erase.mpr ⟨hbx, h⟩)
        have hab : a ≠ b := fun e => hbS (e ▸ haS)
        rw [hM, hM₃, gmatW_out (fun h => hbS h.2), gmatW_out (fun h => hbS h.2),
          gmatW_out (fun h => hbT h.2)]
        have hxb : x ≠ b := Ne.symm hbx
        simp [hab, hxb]
    · rw [hout a b haT hax, hM₃, gmatW_out (fun h => haT h.1)]
  have d3 : M₂.det = (p : ℤ) * M₃.det := by
    rw [← det_transpose M₂, ← det_transpose M₃]
    have e : M₂ᵀ = (M₂ᵀ).updateRow x ((p : ℤ) • Pi.single x (1 : ℤ)) := by
      ext i j
      by_cases hi : i = x
      · subst hi
        rw [updateRow_self, transpose_apply, hcolx]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Pi.single_apply]
      · rw [updateRow_ne hi]
    rw [e, det_updateRow_smul]
    congr 1
    refine det_eq_of_unit_row x ?_ ?_ ?_
    · intro b
      rw [updateRow_self]
      by_cases hb : b = x
      · subst hb; simp
      · simp [hb, Pi.single_apply]
    · intro b
      rw [transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
    · intro a b hb
      by_cases ha : a = x
      · subst ha
        rw [updateRow_self, transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
        simp [hb, Pi.single_apply]
      · rw [updateRow_ne ha, transpose_apply, transpose_apply]
        exact hmain b a hb ha
  show (p : ℤ) ^ (S.card - 1) * M.det = (p : ℤ) * M₃.det
  rw [← d1, ← d2, d3]

def tri (w : V → V → ℕ) : List V → List (List ℕ)
  | [] => []
  | x :: rest => rest.map (w x) :: tri w rest

theorem tri_congr {w w' : V → V → ℕ} : ∀ (l : List V), (∀ a ∈ l, ∀ b ∈ l, w a b = w' a b) →
    tri w l = tri w' l
  | [], _ => rfl
  | x :: rest, h => by
    unfold tri
    rw [tri_congr rest (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    congr 1
    exact List.map_congr_left (fun b hb => h x List.mem_cons_self b (List.mem_cons_of_mem _ hb))

theorem sumL_eq : ∀ l : List ℕ, Enum.sumL l = l.sum
  | [] => rfl
  | a :: l => by
    show Nat.add a (Enum.sumL l) = (a :: l).sum
    rw [sumL_eq l, List.sum_cons]; rfl

theorem zipW_map (p ci : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.zipW p ci (l.map f) (l.map g) = l.map (fun b => p * f b + ci * g b)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul ci (g b)) :: Enum.zipW p ci (l.map f) (l.map g) = _
    rw [zipW_map p ci f g l]; rfl

theorem elimMu_map (p mu0 : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.elimMu p mu0 (l.map f) (l.map g) = l.map (fun b => p * f b + g b * mu0)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul (g b) mu0) :: Enum.elimMu p mu0 (l.map f) (l.map g) = _
    rw [elimMu_map p mu0 f g l]; rfl

theorem elimRows_tri (p : ℕ) (w : V → V → ℕ) (x : V) : ∀ l : List V,
    Enum.elimRows p (l.map (w x)) (tri w l) = tri (fun a b => p * w a b + w x a * w x b) l
  | [] => rfl
  | a :: l => by
    show Enum.zipW p (w x a) (l.map (w a)) (l.map (w x)) ::
      Enum.elimRows p (l.map (w x)) (tri w l) = _
    rw [elimRows_tri p w x l, zipW_map]
    rfl

theorem detQ_spec : ∀ (fuel : ℕ) (vs : List V) (μ : V → ℕ) (w : V → V → ℕ), vs.Nodup → vs ≠ [] →
    vs.length ≤ fuel → (∀ a ∈ vs, ∀ b ∈ vs, w a b = w b a) →
    0 < (Enum.detQ fuel (vs.map μ) (tri w vs)).2 ∧
    detW μ w vs.toFinset * ((Enum.detQ fuel (vs.map μ) (tri w vs)).2 : ℤ) =
      ((Enum.detQ fuel (vs.map μ) (tri w vs)).1 : ℤ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vs μ w _ hne hlen _
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest => simp at hlen
  | succ fuel ih =>
    intro vs μ w hnd hne hlen hsym
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hxr : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hndr : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hS : (x :: rest).toFinset.erase x = rest.toFinset := by
        rw [List.toFinset_cons, Finset.erase_insert]
        simpa using hxr
      have hxS : x ∈ (x :: rest).toFinset := by simp
      have hcard : (x :: rest).toFinset.card = rest.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd]; rfl
      have hpiv : pivot μ w (x :: rest).toFinset x = μ x + Enum.sumL (rest.map (w x)) := by
        unfold pivot
        rw [hS, sumL_eq, List.sum_toFinset _ hndr]
      generalize hp : μ x + Enum.sumL (rest.map (w x)) = p at hpiv
      have hunf : Enum.detQ (fuel + 1) ((x :: rest).map μ) (tri w (x :: rest)) =
          bif Nat.beq p 0 then (0, 1) else
          match rest.map μ with
          | [] => (μ x, 1)
          | _ :: _ =>
            ((Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).1,
             Nat.mul (Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).2
               (Nat.pow p (Nat.sub (rest.map μ).length 1))) := by
        rw [← hp]; rfl
      rw [hunf]
      cases hb : Nat.beq p 0 with
      | true =>
        have hp0 : p = 0 := Nat.eq_of_beq_eq_true hb
        simp only [cond_true]
        refine ⟨Nat.one_pos, ?_⟩
        rw [detW_eq_zero_of_pivot hxS (by rw [hpiv, hp0])]
        simp
      | false =>
        have hp0 : p ≠ 0 := Nat.ne_of_beq_eq_false hb
        have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
        simp only [cond_false]
        have helim := detW_elim (μ := μ) (w := w) hxS
        rw [hpiv, hS, hcard, Nat.add_sub_cancel] at helim
        cases rest with
        | nil =>
          simp only [List.map_nil]
          refine ⟨Nat.one_pos, ?_⟩
          have hd : detW μ w [x].toFinset = (p : ℤ) := by
            simpa [detW_empty] using helim
          have hpx : p = μ x := by rw [← hp]; simp [Enum.sumL]
          rw [hd, hpx]; simp
        | cons y rest' =>
          simp only [List.map_cons]
          have hrest : (y :: rest') ≠ [] := by simp
          have hlen' : (y :: rest').length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hsymx : ∀ a ∈ (y :: rest'), w x a = w a x := fun a ha =>
            hsym x List.mem_cons_self a (List.mem_cons_of_mem _ ha)
          have e1 : Enum.elimMu p (μ x) ((y :: rest').map μ) ((y :: rest').map (w x)) =
              (y :: rest').map (elimMuF p μ w x) := by
            rw [elimMu_map]
            refine List.map_congr_left ?_
            intro a ha
            unfold elimMuF
            rw [hsymx a ha]
          have e2 : Enum.elimRows p ((y :: rest').map (w x)) (tri w (y :: rest')) =
              tri (elimW p w x) (y :: rest') := by
            rw [elimRows_tri]
            refine tri_congr _ ?_
            intro a ha b _
            unfold elimW
            rw [hsymx a ha]
          have hsym' : ∀ a ∈ (y :: rest'), ∀ b ∈ (y :: rest'), elimW p w x a b = elimW p w x b a := by
            intro a ha b hb
            unfold elimW
            rw [hsym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
              hsymx a ha, hsymx b hb]
            ring
          have hIH := ih (y :: rest') (elimMuF p μ w x) (elimW p w x) hndr hrest hlen' hsym'
          simp only [List.map_cons] at e1 e2 hIH
          rw [e1, e2]
          obtain ⟨hpos, hval⟩ := hIH
          refine ⟨Nat.mul_pos hpos (Nat.pow_pos (Nat.pos_of_ne_zero hp0)), ?_⟩
          have hlen2 : (List.length (μ y :: List.map μ rest')).sub 1 = rest'.length := by
            show (List.map μ rest').length + 1 - 1 = rest'.length
            simp
          have hk : (y :: rest').length = rest'.length + 1 := rfl
          rw [hk, pow_succ] at helim
          have hcancel : (p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset =
              detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
            have : (p : ℤ) * ((p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset) =
                (p : ℤ) * detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
              rw [← helim]; ring
            exact mul_left_cancel₀ hpZ this
          rw [hlen2]
          show detW μ w (x :: y :: rest').toFinset * ((_ * p ^ rest'.length : ℕ) : ℤ) = _
          rw [← hval, ← hcancel]
          push_cast
          ring

end A340708F

namespace A340708F

open Matrix Finset OMA.S_oeis_a340708

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsRes (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ) : Prop :=
  ∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A,
    (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)

theorem IsRes.swap {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hst : s ≠ t)
    (h : IsRes w A s t r) : IsRes w A t s r := by
  obtain ⟨f, hr, hf⟩ := h
  refine ⟨fun x => -f x, by rw [hr]; ring, ?_⟩
  intro x hx
  have h1 := hf x hx
  have h2 : (∑ c ∈ A, (w x c : ℚ) * (-f x - -f c)) = -(∑ c ∈ A, (w x c : ℚ) * (f x - f c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  rw [h2, h1]
  by_cases hxs : x = s
  · subst hxs
    simp [hst]
  · by_cases hxt : x = t
    · simp [hxt, Ne.symm hst]
    · simp [hxs, hxt]

theorem green {w : V → V → ℕ} (hw : Symm w) (A : Finset V) (f g : V → ℚ) :
    ∑ x ∈ A, g x * (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) =
      ∑ x ∈ A, f x * (∑ c ∈ A, (w x c : ℚ) * (g x - g c)) := by
  have key : ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) = 0 := by
    have h1 : ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) =
        ∑ x ∈ A, ∑ c ∈ A, (w c x : ℚ) * (f c * g x - g c * f x) := Finset.sum_comm
    have h2 : ∑ x ∈ A, ∑ c ∈ A, (w c x : ℚ) * (f c * g x - g c * f x) =
        -∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hw c x]; ring
    linarith
  have hdiff : ∑ x ∈ A, g x * (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) -
      ∑ x ∈ A, f x * (∑ c ∈ A, (w x c : ℚ) * (g x - g c)) =
      ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  linarith

theorem res_of_potential {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) (y : V → ℤ) (D : ℤ)
    (hy : ∀ x ∈ A, x ≠ t → (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = if x = s then D else 0)
    {r : ℚ} (hr : IsRes w A s t r) : (D : ℚ) * r = ((y s - y t : ℤ) : ℚ) := by
  obtain ⟨f, hrf, hf⟩ := hr
  have hg := green hw A (fun x => f x - f t) (fun x => (y x : ℚ))
  have hL : ∑ x ∈ A, (y x : ℚ) * (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
      (y s : ℚ) - (y t : ℚ) := by
    have e : ∀ x ∈ A, (y x : ℚ) * (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
        (if x = s then (y x : ℚ) else 0) - (if x = t then (y x : ℚ) else 0) := by
      intro x hx
      have e1 : (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
          ∑ c ∈ A, (w x c : ℚ) * (f x - f c) :=
        Finset.sum_congr rfl (fun c _ => by ring)
      rw [e1, hf x hx]
      by_cases hxs : x = s
      · have hxt : x ≠ t := fun h => hst (hxs.symm.trans h)
        simp [hxs, hst]
      · by_cases hxt : x = t
        · simp [hxt, Ne.symm hst]
        · simp [hxs, hxt]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq' A s, Finset.sum_ite_eq' A t]
    simp [hs, ht]
  have hR : ∑ x ∈ A, (f x - f t) * (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
      (f s - f t) * (D : ℚ) := by
    have e : ∀ x ∈ A, (f x - f t) * (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
        if x = s then (f s - f t) * (D : ℚ) else 0 := by
      intro x hx
      by_cases hxt : x = t
      · have hxs : x ≠ s := fun h => hst (h.symm.trans hxt)
        rw [if_neg hxs, hxt]; simp
      · have h1 := hy x hx hxt
        have h2 : (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
            ((∑ c ∈ A, (w x c : ℤ) * (y x - y c) : ℤ) : ℚ) := by push_cast; rfl
        rw [h2, h1]
        by_cases hxs : x = s
        · simp [hxs]
        · simp [hxs]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' A s]
    simp [hs]
  have hg' : (y s : ℚ) - (y t : ℚ) = (f s - f t) * (D : ℚ) := by
    rw [← hL, ← hR]; exact hg
  rw [hrf]; push_cast; linarith

theorem den_dvd_of_mul_eq_int {r : ℚ} {q : ℕ} (hq : 0 < q) {z : ℤ} (h : (q : ℚ) * r = (z : ℚ)) :
    r.den ∣ q := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hr : r = Rat.divInt z (q : ℤ) := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hq')]
    push_cast
    linarith
  have := Rat.den_dvd z (q : ℤ)
  rw [← hr] at this
  exact_mod_cast this

theorem den_dvd_tau {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) {r : ℚ} (hr : IsRes w A s t r) (hpos : 0 < tau w A t) :
    r.den ∣ (tau w A t).toNat := by
  set S := A.erase t with hS
  set M := gmat w A S with hM
  have hsS : s ∈ S := Finset.mem_erase.mpr ⟨hst, hs⟩
  have htS : t ∉ S := by simp [hS]
  let y : V → ℤ := fun x => adjugate M x s
  have hMy : ∀ x, ∑ b, M x b * y b = if x = s then tau w A t else 0 := by
    intro x
    have h1 := congrFun (congrFun (mul_adjugate M) x) s
    rw [Matrix.mul_apply] at h1
    rw [h1]
    simp [Matrix.smul_apply, Matrix.one_apply, tau, hM, hS]
  have hyt : y t = 0 := by
    have h1 := hMy t
    have h2 : ∑ b, M t b * y b = y t := by
      rw [Finset.sum_eq_single t]
      · rw [hM, gmat_row_not_mem htS]; simp
      · intro b _ hb
        rw [hM, gmat_row_not_mem htS]; simp [hb]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [h2] at h1
    rw [h1, if_neg (Ne.symm hst)]
  have hpot : ∀ x ∈ A, x ≠ t →
      (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = if x = s then tau w A t else 0 := by
    intro x hx hxt
    have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxt, hx⟩
    rw [← hMy x]

    have r1 : ∑ b, M x b * y b = ∑ b ∈ S, M x b * y b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro b _ hb
      have hxb : x ≠ b := fun e => hb (e ▸ hxS)
      have : M x b = 0 := by
        rw [hM]; unfold gmat; simp [hb, hxb]
      rw [this, zero_mul]
    have r2 : ∑ b ∈ S, M x b * y b =
        (deg w A x : ℤ) * y x - ∑ b ∈ S.erase x, (w x b : ℤ) * y b := by
      rw [← Finset.add_sum_erase _ _ hxS]
      have d : M x x = (deg w A x : ℤ) := by rw [hM]; unfold gmat; simp [hxS]
      have o : ∑ b ∈ S.erase x, M x b * y b = -∑ b ∈ S.erase x, (w x b : ℤ) * y b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hbS : b ∈ S := Finset.mem_of_mem_erase hb
        have hxb : x ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
        have : M x b = -(w x b : ℤ) := by rw [hM]; unfold gmat; simp [hxS, hbS, hxb]
        rw [this]; ring
      rw [d, o]; ring

    have l1 : (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = ∑ c ∈ A.erase x, (w x c : ℤ) * (y x - y c) := by
      symm
      refine Finset.sum_erase A ?_
      simp
    have l2 : ∑ c ∈ A.erase x, (w x c : ℤ) * (y x - y c) =
        (deg w A x : ℤ) * y x - ∑ c ∈ A.erase x, (w x c : ℤ) * y c := by
      unfold deg
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun c _ => by ring)
    have l3 : ∑ c ∈ A.erase x, (w x c : ℤ) * y c = ∑ c ∈ S.erase x, (w x c : ℤ) * y c := by
      have htx : t ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxt, ht⟩
      rw [← Finset.add_sum_erase _ _ htx, hyt, mul_zero, zero_add]
      have e : (A.erase x).erase t = S.erase x := by
        ext z; simp only [hS, Finset.mem_erase]; tauto
      rw [e]
    rw [l1, l2, l3, r1, r2]
  have hmain := res_of_potential hw hs ht hst y (tau w A t) hpot hr
  have hcast : (((tau w A t).toNat : ℕ) : ℚ) = ((tau w A t : ℤ) : ℚ) := by
    have : (((tau w A t).toNat : ℕ) : ℤ) = tau w A t := Int.toNat_of_nonneg (le_of_lt hpos)
    exact_mod_cast this
  refine den_dvd_of_mul_eq_int (z := y s - y t) ?_ ?_
  · have : (0 : ℤ) < ((tau w A t).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hpos
    exact_mod_cast this
  · rw [hcast]; exact hmain

theorem den_le_of_tau_le {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) (hc : Conn w A) {r : ℚ} (hr : IsRes w A s t r) {B : ℕ}
    (hB : tau w A t ≤ (B : ℤ)) : r.den ≤ B := by
  have hpos : 0 < tau w A t := tau_pos _ w A t hw ht hc le_rfl
  have hdvd := den_dvd_tau hw hs ht hst hr hpos
  have h1 : r.den ≤ (tau w A t).toNat :=
    Nat.le_of_dvd (by
      have : (0 : ℤ) < ((tau w A t).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hpos
      exact_mod_cast this) hdvd
  have h2 : (tau w A t).toNat ≤ B := by
    have : (((tau w A t).toNat : ℕ) : ℤ) ≤ (B : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hB
    exact_mod_cast this
  exact le_trans h1 h2

end General

section Circuit

variable {n : ℕ}

def wOf (R : Resistors n) : Vertex n → Vertex n → ℕ :=
  fun a b => (Finset.univ.filter (fun e : Fin n => R e = (a, b) ∨ R e = (b, a))).card

def AOf (R : Resistors n) : Finset (Vertex n) :=
  Finset.univ.filter (fun x => ∃ e : Fin n, (R e).1 = x ∨ (R e).2 = x)

theorem wOf_symm (R : Resistors n) : Symm (wOf R) := by
  intro a b
  unfold wOf
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem mem_AOf_fst (R : Resistors n) (e : Fin n) : (R e).1 ∈ AOf R := by
  unfold AOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, Or.inl rfl⟩

theorem mem_AOf_snd (R : Resistors n) (e : Fin n) : (R e).2 ∈ AOf R := by
  unfold AOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, Or.inr rfl⟩

theorem sum_wOf (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) (x : Vertex n)
    (h : Vertex n → ℚ) :
    ∑ c ∈ AOf R, (wOf R x c : ℚ) * h c =
      ∑ e : Fin n, ((if (R e).1 = x then h (R e).2 else 0) + (if (R e).2 = x then h (R e).1 else 0)) := by
  have e1 : ∀ c, (wOf R x c : ℚ) * h c =
      ∑ e : Fin n, if R e = (x, c) ∨ R e = (c, x) then h c else 0 := by
    intro c
    unfold wOf
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs <;> simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hl := hloop e
  have h1 := mem_AOf_fst R e
  have h2 := mem_AOf_snd R e
  rcases hRe : R e with ⟨a, b⟩
  rw [hRe] at hl h1 h2
  simp only at hl h1 h2
  simp only [Prod.mk.injEq]
  by_cases hax : a = x
  · have hbx : b ≠ x := fun hb => hl (hax.trans hb.symm)
    have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) =
        if b = c then h c else 0 := by
      intro c _
      simp [hax, hbx]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (AOf R) b]
    simp [hax, hbx, h2]
  · by_cases hbx : b = x
    · have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) =
          if a = c then h c else 0 := by
        intro c _
        simp [hax, hbx]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (AOf R) a]
      simp [hax, hbx, h1]
    · have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) = 0 := by
        intro c _
        simp [hax, hbx]
      rw [Finset.sum_congr rfl e2]
      simp [hax, hbx]

theorem wOf_self (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) (x : Vertex n) :
    wOf R x x = 0 := by
  unfold wOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  have : R e = (x, x) := by tauto
  exact hloop e (by rw [this])

theorem dsum_wOf (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) :
    dsum (wOf R) (AOf R) = 2 * n := by
  have hdeg : ∀ x ∈ AOf R, (deg (wOf R) (AOf R) x : ℚ) =
      ∑ e : Fin n, ((if (R e).1 = x then 1 else 0) + (if (R e).2 = x then 1 else 0)) := by
    intro x _
    have h1 : deg (wOf R) (AOf R) x = ∑ c ∈ AOf R, wOf R x c := by
      unfold deg
      exact Finset.sum_erase _ (wOf_self R hloop x)
    rw [h1]
    push_cast
    have := sum_wOf R hloop x (fun _ => 1)
    simpa using this
  have hq : (dsum (wOf R) (AOf R) : ℚ) = ((2 * n : ℕ) : ℚ) := by
    unfold dsum
    push_cast
    rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
    have he2 : ∀ e : Fin n, (∑ x ∈ AOf R,
        (((if (R e).1 = x then 1 else 0) + (if (R e).2 = x then 1 else 0)) : ℚ)) = 2 := by
      intro e
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq (AOf R) (R e).1, Finset.sum_ite_eq (AOf R) (R e).2]
      simp [mem_AOf_fst R e, mem_AOf_snd R e]
      norm_num
    rw [Finset.sum_congr rfl (fun e _ => he2 e)]
    simp
    ring
  exact_mod_cast hq

theorem bridge (hn : 0 < n) {r : ℚ} (h : IsResistance n r) :
    ∃ (w : Vertex n → Vertex n → ℕ) (A : Finset (Vertex n)) (s t : Vertex n),
      Symm w ∧ s ∈ A ∧ t ∈ A ∧ s ≠ t ∧ Conn w A ∧ dsum w A = 2 * n ∧ IsRes w A s t r := by
  obtain ⟨R, s, t, hst, hpaths, volt, hr, hkcl⟩ := h
  have hloop : ∀ e, (R e).1 ≠ (R e).2 := by
    intro e
    obtain ⟨len, vs, path, _, _, hinj, hsteps, j, hj⟩ := hpaths e
    have hne : vs j.castSucc ≠ vs j.succ := hinj.ne (ne_of_lt Fin.castSucc_lt_succ)
    rcases hsteps j with h1 | h1
    · rw [hj] at h1; rw [h1]; exact hne
    · rw [hj] at h1; rw [h1]; exact Ne.symm hne
  have hw := wOf_symm R

  have hadj : ∀ (len : ℕ) (vs : Fin (len + 1) → Vertex n) (path : Fin len → Fin n),
      Function.Injective vs →
      (∀ j : Fin len, R (path j) = (vs j.castSucc, vs j.succ) ∨
        R (path j) = (vs j.succ, vs j.castSucc)) →
      ∀ j : Fin len, Adj (wOf R) (AOf R) (vs j.castSucc) (vs j.succ) := by
    intro len vs path hinj hsteps j
    have hne : vs j.castSucc ≠ vs j.succ := hinj.ne (ne_of_lt Fin.castSucc_lt_succ)
    have hpos : 0 < wOf R (vs j.castSucc) (vs j.succ) := by
      unfold wOf
      rw [Finset.card_pos]
      exact ⟨path j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsteps j⟩
    rcases hsteps j with h1 | h1
    · refine ⟨?_, ?_, hne, hpos⟩
      · have := mem_AOf_fst R (path j); rw [h1] at this; exact this
      · have := mem_AOf_snd R (path j); rw [h1] at this; exact this
    · refine ⟨?_, ?_, hne, hpos⟩
      · have := mem_AOf_snd R (path j); rw [h1] at this; exact this
      · have := mem_AOf_fst R (path j); rw [h1] at this; exact this
  have hreach : ∀ (len : ℕ) (vs : Fin (len + 1) → Vertex n) (path : Fin len → Fin n),
      vs 0 = s → Function.Injective vs →
      (∀ j : Fin len, R (path j) = (vs j.castSucc, vs j.succ) ∨
        R (path j) = (vs j.succ, vs j.castSucc)) →
      ∀ i : Fin (len + 1), Relation.ReflTransGen (Adj (wOf R) (AOf R)) s (vs i) := by
    intro len vs path h0 hinj hsteps i
    induction i using Fin.induction with
    | zero => rw [h0]
    | succ j ih => exact Relation.ReflTransGen.tail ih (hadj len vs path hinj hsteps j)

  have e0 : Fin n := ⟨0, hn⟩
  obtain ⟨len, vs, path, h0, hl, hinj, hsteps, j, hj⟩ := hpaths e0
  have hsA : s ∈ AOf R := by
    cases len with
    | zero => exact j.elim0
    | succ len' =>
      have := (hadj _ vs path hinj hsteps 0).1
      rwa [Fin.castSucc_zero, h0] at this
  have htA : t ∈ AOf R := by
    cases len with
    | zero => exact j.elim0
    | succ len' =>
      have := (hadj _ vs path hinj hsteps (Fin.last len')).2.1
      rwa [Fin.succ_last, hl] at this
  have hsymm : ∀ a b, Adj (wOf R) (AOf R) a b → Adj (wOf R) (AOf R) b a := by
    intro a b hab
    exact ⟨hab.2.1, hab.1, Ne.symm hab.2.2.1, by rw [hw b a]; exact hab.2.2.2⟩
  have hrev : ∀ a b, Relation.ReflTransGen (Adj (wOf R) (AOf R)) a b →
      Relation.ReflTransGen (Adj (wOf R) (AOf R)) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  have hfrom : ∀ a ∈ AOf R, Relation.ReflTransGen (Adj (wOf R) (AOf R)) s a := by
    intro a ha
    unfold AOf at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨e, he⟩ := ha
    obtain ⟨len, vs, path, h0, _, hinj, hsteps, j, hj⟩ := hpaths e
    have hr1 := hreach len vs path h0 hinj hsteps j.castSucc
    have hr2 := hreach len vs path h0 hinj hsteps j.succ
    rcases hsteps j with h1 | h1
    · rw [hj] at h1
      rcases he with he | he
      · rw [h1] at he; rw [← he]; exact hr1
      · rw [h1] at he; rw [← he]; exact hr2
    · rw [hj] at h1
      rcases he with he | he
      · rw [h1] at he; rw [← he]; exact hr2
      · rw [h1] at he; rw [← he]; exact hr1
  have hconn : Conn (wOf R) (AOf R) := by
    intro a ha b hb
    exact Relation.ReflTransGen.trans
      (hrev _ _ (hfrom a ha)) (hfrom b hb)
  refine ⟨wOf R, AOf R, s, t, hw, hsA, htA, hst, hconn, dsum_wOf R hloop, volt, hr, ?_⟩
  intro x _
  rw [← hkcl x]
  have := sum_wOf R hloop x (fun c => volt x - volt c)
  rw [this]

end Circuit

end A340708F

namespace A340708F.Enum

theorem nb_eq (c k : ℕ) : nb c k = c / 2 ^ k % 2 := by
  show (c >>> k) % 2 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem nb_le (c k : ℕ) : nb c k ≤ 1 := by
  rw [nb_eq]; omega

theorem testBit_eq (c k : ℕ) : c.testBit k = decide (nb c k = 1) := by
  rw [nb_eq]; exact Nat.testBit_eq_decide_div_mod_eq

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem blt_false {a b : ℕ} (h : ¬a < b) : Nat.blt a b = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; exact h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

def Pre (C : Cls) (p b c : ℕ) : Prop := p ≤ C.P ∧ c >>> (C.P - p) = b

theorem pb_full (C : Cls) (c q : ℕ) : pb C.P c q = nb c (C.P - 1 - q) := rfl

theorem pb_pre {C : Cls} {p b c q : ℕ} (h : Pre C p b c) (hq : q < p) :
    pb p b q = nb c (C.P - 1 - q) := by
  obtain ⟨hp, hb⟩ := h
  show nb b (p - 1 - q) = _
  rw [← hb]
  show ((c >>> (C.P - p)) >>> (p - 1 - q)) % 2 = (c >>> (C.P - 1 - q)) % 2
  rw [← Nat.shiftRight_add]
  congr 2
  omega

theorem ones_cons (p b q : ℕ) (qs : List ℕ) :
    ones p b (q :: qs) = if q < p then pb p b q + ones p b qs else ones p b qs := by
  show (bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem decd_cons (p q : ℕ) (qs : List ℕ) :
    decd p (q :: qs) = if q < p then decd p qs + 1 else decd p qs := by
  show (bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem pb_le (p b q : ℕ) : pb p b q ≤ 1 := nb_le _ _

theorem ones_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) : ∀ L : List ℕ, ones p b L ≤ ones C.P c L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons]
    have ih := ones_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

theorem decd_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) :
    ∀ L : List ℕ, decd p L + ones C.P c L ≤ L.length + ones p b L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons, decd_cons]
    have ih := decd_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      simp only [List.length_cons]
      omega
    · rw [if_neg hq, if_neg hq]
      have := pb_le C.P c q
      simp only [List.length_cons]
      split_ifs <;> omega

structure WF (C : Cls) : Prop where
  vgt : 1 < C.v
  vlt : C.v < 16
  plen : C.pairs.length = C.P
  dlen : C.degs.length = C.v
  ilen : C.inc.length = C.v
  posOK : ∀ i j, i < j → j < C.v →
    pos C.v i j < C.P ∧ C.pairs.getD (pos C.v i j) (0, 0) = (i, j)
  pairOK : ∀ q, q < C.P → (C.pairs.getD q (0, 0)).1 < (C.pairs.getD q (0, 0)).2 ∧
    (C.pairs.getD q (0, 0)).2 < C.v ∧
    pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 = q
  incOK : ∀ i, i < C.v → C.inc.getD i [] =
    ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j)

theorem WF.of_wf {C : Cls} (h : wf C = true) : WF C := by
  unfold wf at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨lt_of_blt h1, lt_of_blt h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, ?_, ?_, ?_⟩
  · intro i j hij hj
    have := h6 i (lt_trans hij hj) j hj
    rw [blt_true hij] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨lt_of_blt a, ?_⟩
    exact Prod.ext (Nat.eq_of_beq_eq_true b) (Nat.eq_of_beq_eq_true c)
  · intro q hq
    obtain ⟨⟨a, b⟩, c⟩ := h7 q hq
    exact ⟨lt_of_blt a, lt_of_blt b, Nat.eq_of_beq_eq_true c⟩
  · intro i hi
    have := h8 i hi
    simpa using this

theorem getD_nil_of_le {α : Type} {l : List α} {i : ℕ} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem inc_len {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    (C.inc.getD i []).length ≤ C.v - 1 := by
  rw [hwf.incOK i hi, List.length_map]
  have : ((List.range C.v).filter (fun j => !(Nat.beq j i))).length < (List.range C.v).length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp
  rw [List.length_range] at this
  omega

theorem inc_lt {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    ∀ q ∈ C.inc.getD i [], q < C.P := by
  intro q hq
  rw [hwf.incOK i hi, List.mem_map] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [List.mem_filter, List.mem_range] at hj
  obtain ⟨hjv, hne⟩ := hj
  have hji : j ≠ i := by
    intro e; subst e; simp at hne
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact (hwf.posOK i j h hjv).1
  · rw [blt_false h]
    have : j < i := by omega
    exact (hwf.posOK j i this hi).1

def BadDeg (C : Cls) (c : ℕ) : Prop :=
  ∃ i, i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0

theorem over_bad {C : Cls} (hwf : WF C) {p b c i : ℕ} (h : Pre C p b c) (ho : ovr C p b i = true) :
    i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0 := by
  have hi : i < C.v := by
    by_contra hcon
    have hcon' : C.v ≤ i := not_lt.mp hcon
    have e1 : C.inc.getD i [] = [] := getD_nil_of_le (by rw [hwf.ilen]; exact hcon')
    have e2 : C.degs.getD i 0 = 0 := getD_nil_of_le (by rw [hwf.dlen]; exact hcon')
    unfold ovr at ho
    rw [e1, e2] at ho
    simp [ones, decd] at ho
  refine ⟨hi, ?_⟩
  have h1 := ones_le h (C.inc.getD i [])
  have h2 := decd_le h (C.inc.getD i [])
  have h3 := inc_len hwf hi
  unfold ovr at ho
  rw [Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · have := lt_of_blt ho
    omega
  · have := lt_of_blt ho
    change C.v - 1 - C.degs.getD i 0 <
      decd p (C.inc.getD i []) - ones p b (C.inc.getD i []) at this
    omega

def spos (C : Cls) (s k : ℕ) : ℕ :=
  upos C.v (sg s (C.pairs.getD k (0, 0)).1) (sg s (C.pairs.getD k (0, 0)).2)

theorem walk_cons (v s p b i j : ℕ) (rest : List (ℕ × ℕ)) (q : ℕ) :
    walk v s p b ((i, j) :: rest) q =
      (bif Nat.blt q p then
        bif Nat.blt (upos v (sg s i) (sg s j)) p then
          bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
            walk v s p b rest (Nat.add q 1)
          else Nat.beq (pb p b q) 1
        else false
      else false) := rfl

theorem walk_spec {C : Cls} {s p b c : ℕ} (h : Pre C p b c) :
    ∀ (rest : List (ℕ × ℕ)) (q : ℕ), walk C.v s p b rest q = true →
      ∃ k, k < rest.length ∧ q + k < p ∧
        (∀ k', k' < k → nb c (C.P - 1 - (q + k')) =
          nb c (C.P - 1 - upos C.v (sg s (rest.getD k' (0, 0)).1) (sg s (rest.getD k' (0, 0)).2))) ∧
        nb c (C.P - 1 - (q + k)) = 1 ∧
        nb c (C.P - 1 - upos C.v (sg s (rest.getD k (0, 0)).1) (sg s (rest.getD k (0, 0)).2)) = 0
  | [], q, hw => by cases hw
  | (i, j) :: rest, q, hw => by
    rw [walk_cons] at hw
    cases h1 : Nat.blt q p with
    | false => rw [h1] at hw; cases hw
    | true =>
      rw [h1] at hw
      simp only [cond_true] at hw
      have hq : q < p := lt_of_blt h1
      cases h2 : Nat.blt (upos C.v (sg s i) (sg s j)) p with
      | false => rw [h2] at hw; cases hw
      | true =>
        rw [h2] at hw
        simp only [cond_true] at hw
        have hu : upos C.v (sg s i) (sg s j) < p := lt_of_blt h2
        rw [pb_pre h hq, pb_pre h hu] at hw
        cases h3 : Nat.beq (nb c (C.P - 1 - q)) (nb c (C.P - 1 - upos C.v (sg s i) (sg s j))) with
        | true =>
          rw [h3] at hw
          simp only [cond_true] at hw
          have heq := Nat.eq_of_beq_eq_true h3
          obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h rest (q + 1) hw
          refine ⟨k + 1, by simp only [List.length_cons]; omega, by omega, ?_, ?_, ?_⟩
          · intro k' hk'
            cases k' with
            | zero => simpa using heq
            | succ k'' =>
              have := hk3 k'' (by omega)
              rw [List.getD_cons_succ]
              rw [show q + (k'' + 1) = q + 1 + k'' by omega]
              exact this
          · rw [show q + (k + 1) = q + 1 + k by omega]; exact hk4
          · rw [List.getD_cons_succ]; exact hk5
        | false =>
          rw [h3] at hw
          simp only [cond_false] at hw
          have hx : nb c (C.P - 1 - q) = 1 := Nat.eq_of_beq_eq_true hw
          have hne := Nat.ne_of_beq_eq_false h3
          have hy := nb_le c (C.P - 1 - upos C.v (sg s i) (sg s j))
          refine ⟨0, by simp, by omega, ?_, ?_, ?_⟩
          · intro k' hk'; omega
          · simpa using hx
          · simp only [List.getD_cons_zero]
            omega

def SymLt (C : Cls) (c : ℕ) : Prop :=
  ∃ s, permOK C s = true ∧ ∃ k, k < C.P ∧
    (∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k')) ∧
    nb c (C.P - 1 - k) = 1 ∧ nb c (C.P - 1 - spos C s k) = 0

theorem sym_lt {C : Cls} (hwf : WF C) {s p b c : ℕ} (h : Pre C p b c)
    (hs : symCheck C s p b = true) : SymLt C c := by
  unfold symCheck at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨hperm, hwalk⟩ := hs
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h C.pairs 0 hwalk
  refine ⟨s, hperm, k, by rw [← hwf.plen]; exact hk1, ?_, ?_, ?_⟩
  · intro k' hk'
    have := hk3 k' hk'
    simpa [spos] using this
  · simpa using hk4
  · exact hk5

def Closed (C : Cls) (B : ℕ) (exc : List ℕ) (c : ℕ) : Prop :=
  BadDeg C c ∨ SymLt C c ∨ leafCheck C B exc c = true

theorem nodeStep_stop {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} {p b c hi hj : ℕ}
    {certs r : List ℕ} (h : Pre C p b c) (hs : nodeStep C p b hi hj certs = Step.stop r) :
    Closed C B exc c := by
  unfold nodeStep at hs
  cases ho : (ovr C p b hi || ovr C p b hj) with
  | true =>
    rw [Bool.or_eq_true] at ho
    rcases ho with ho | ho
    · exact Or.inl ⟨hi, over_bad hwf h ho⟩
    · exact Or.inl ⟨hj, over_bad hwf h ho⟩
  | false =>
    rw [ho] at hs
    simp only [cond_false] at hs
    cases certs with
    | nil => cases hs
    | cons c' cs =>
      simp only at hs
      cases hm : Nat.beq (Nat.mod c' 1048576) 0 with
      | false => rw [hm] at hs; cases hs
      | true =>
        rw [hm] at hs
        simp only [cond_true] at hs
        cases hsym : symCheck C (Nat.div c' 1048576) p b with
        | false => rw [hsym] at hs; cases hs
        | true => exact Or.inr (Or.inl (sym_lt hwf h hsym))

theorem visit_sound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hi hj : ℕ) (certs certs' : List ℕ),
      visit C B exc ps p b hi hj certs = some certs' → p + ps.length = C.P →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c
  | [], p, b, hi, hj, certs, certs', hv, hlen, c, hpre => by
    have hpP : p = C.P := by simpa using hlen
    rw [visit] at hv
    cases hn : nodeStep C p b hi hj certs with
    | stop r => exact nodeStep_stop hwf ⟨by omega, hpre⟩ hn
    | fail => rw [hn] at hv; cases hv
    | cont certs1 =>
      rw [hn] at hv
      simp only at hv
      cases hl : leafCheck C B exc b with
      | false => rw [hl] at hv; cases hv
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        rw [hcb]
        exact Or.inr (Or.inr hl)
  | (i, j) :: rest, p, b, hi, hj, certs, certs', hv, hlen, c, hpre => by
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    rw [visit] at hv
    cases hn : nodeStep C p b hi hj certs with
    | stop r => exact nodeStep_stop hwf ⟨by omega, hpre⟩ hn
    | fail => rw [hn] at hv; cases hv
    | cont certs1 =>
      rw [hn] at hv
      simp only at hv
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      cases h0 : visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs1 with
      | none => rw [h0] at hv; cases hv
      | some c1 =>
        rw [h0] at hv
        simp only at hv
        rcases hd with hd | hd
        · exact visit_sound hwf rest (p + 1) (2 * b) i j certs1 c1 h0 hlen' c hd
        · exact visit_sound hwf rest (p + 1) (2 * b + 1) i j c1 certs' hv hlen' c hd

def RootOK (C : Cls) (B : ℕ) (exc : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ certs certs', visit C B exc (C.pairs.drop r.1) r.1 r.2.1 r.2.2.1 r.2.2.2 certs = some certs'

def RootsOK (C : Cls) (B : ℕ) (exc : List ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ r ∈ l, RootOK C B exc r

theorem visitList_ok {C : Cls} {B : ℕ} {exc : List ℕ} :
    ∀ (roots : List (ℕ × ℕ × ℕ × ℕ)) (certs : List ℕ),
      visitList C B exc roots certs = true → RootsOK C B exc roots
  | [], _, _, r, hr => by cases hr
  | (p, b, hi, hj) :: rest, certs, h, r, hr => by
    rw [visitList] at h
    cases hv : visit C B exc (C.pairs.drop p) p b hi hj certs with
    | none => rw [hv] at h; cases h
    | some c1 =>
      rw [hv] at h
      simp only at h
      rcases List.mem_cons.mp hr with hr' | hr'
      · subst hr'; exact ⟨certs, c1, hv⟩
      · exact visitList_ok rest c1 h r hr'

theorem RootsOK.of_chk {C : Cls} {B : ℕ} {exc : List ℕ}
    {ch : List (ℕ × ℕ × ℕ × ℕ) × List ℕ} (h : chk C B exc ch = true) : RootsOK C B exc ch.1 :=
  visitList_ok _ _ h

theorem RootsOK.append {C : Cls} {B : ℕ} {exc : List ℕ} {l1 l2 : List (ℕ × ℕ × ℕ × ℕ)}
    (h1 : RootsOK C B exc l1) (h2 : RootsOK C B exc l2) : RootsOK C B exc (l1 ++ l2) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

theorem tiles_cover (P : ℕ) : ∀ (roots : List (ℕ × ℕ × ℕ × ℕ)) (nxt : ℕ),
    tiles P roots nxt = true → ∀ c, nxt ≤ c → c < 2 ^ P →
      ∃ r ∈ roots, r.1 ≤ P ∧ c >>> (P - r.1) = r.2.1
  | [], nxt, h, c, h1, h2 => by
    have : nxt = 2 ^ P := Nat.eq_of_beq_eq_true h
    omega
  | (p, b, hi, hj) :: rest, nxt, h, c, h1, h2 => by
    have h' : (Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
        tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨ha, hb⟩, hc⟩ := h'
    have hpP : p ≤ P := Nat.le_of_ble_eq_true ha
    have hlo : b <<< (P - p) = nxt := Nat.eq_of_beq_eq_true hb
    by_cases hlt : c < (b + 1) <<< (P - p)
    · refine ⟨(p, b, hi, hj), List.mem_cons_self, hpP, ?_⟩
      show c >>> (P - p) = b
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.shiftLeft_eq] at hlo hlt
      exact Nat.div_eq_of_lt_le (by omega) hlt
    · obtain ⟨r, hr, hr2⟩ := tiles_cover P rest _ hc c (not_lt.mp hlt) h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hr2⟩

theorem allClosed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} {roots : List (ℕ × ℕ × ℕ × ℕ)}
    (ht : tiles C.P roots 0 = true) (hr : RootsOK C B exc roots) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c := by
  intro c hc
  obtain ⟨r, hrm, hrP, hpre⟩ := tiles_cover C.P roots 0 ht c (Nat.zero_le _) hc
  obtain ⟨certs, certs', hv⟩ := hr r hrm
  refine visit_sound hwf _ _ _ _ _ certs certs' hv ?_ c hpre
  rw [List.length_drop, hwf.plen]
  omega

end A340708F.Enum

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

structure Lab (C : Cls) (w : V → V → ℕ) (A : Finset V) (e : ℕ → V) : Prop where
  inj : ∀ i, i < C.v → ∀ j, j < C.v → e i = e j → i = j
  mem : ∀ x, x ∈ A ↔ ∃ i, i < C.v ∧ e i = x
  deg : ∀ i, i < C.v → deg w A (e i) = C.degs.getD i 0

def IsCode (C : Cls) (w : V → V → ℕ) (e : ℕ → V) (c : ℕ) : Prop :=
  c < 2 ^ C.P ∧ ∀ i j, i < j → j < C.v → nb c (C.P - 1 - pos C.v i j) = w (e i) (e j)

theorem nbeq_iff (j i : ℕ) : (!(Nat.beq j i)) = true ↔ j ≠ i := by
  cases h : Nat.beq j i with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem code_upos {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) {i j : ℕ} (hi : i < C.v) (hj : j < C.v) (hij : i ≠ j) :
    nb c (C.P - 1 - upos C.v i j) = w (e i) (e j) := by
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact hc.2 i j h hj
  · rw [blt_false h]
    have h' : j < i := by omega
    rw [hw (e i) (e j)]
    exact hc.2 j i h' hi

theorem Lab.memA {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) : e i ∈ A := (hl.mem _).mpr ⟨i, hi, rfl⟩

theorem erase_eq {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) :
    A.erase (e i) = (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).toFinset := by
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    nbeq_iff, hl.mem]
  constructor
  · rintro ⟨hne, k, hk, rfl⟩
    exact ⟨k, ⟨hk, fun h => hne (by rw [h])⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
    exact ⟨fun h => hji (hl.inj j hj i hi h), j, hj, rfl⟩

theorem nodup_others {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e)
    (i : ℕ) : (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro x hx y hy hxy
  rw [List.mem_filter, List.mem_range] at hx hy
  exact hl.inj x hx.1 y hy.1 hxy

theorem ones_full (C : Cls) (c : ℕ) : ∀ L : List ℕ, (∀ q ∈ L, q < C.P) →
    ones C.P c L = (L.map (fun q => nb c (C.P - 1 - q))).sum
  | [], _ => rfl
  | q :: qs, h => by
    rw [ones_cons, if_pos (h q List.mem_cons_self), pb_full,
      ones_full C c qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    simp

theorem deg_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) {i : ℕ} (hi : i < C.v) :
    deg w A (e i) = ones C.P c (C.inc.getD i []) := by
  rw [ones_full C c _ (inc_lt hwf hi), hwf.incOK i hi]
  unfold deg
  rw [erase_eq hl hi, List.sum_toFinset _ (nodup_others hl i), List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro j hj
  rw [List.mem_filter, List.mem_range, nbeq_iff] at hj
  simp only [Function.comp]
  exact (code_upos hw hc hi hj.1 (Ne.symm hj.2)).symm

theorem not_bad {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) : ¬BadDeg C c := by
  rintro ⟨i, hi, hne⟩
  exact hne (by rw [← deg_code hwf hw hl hc hi, hl.deg i hi])

theorem exists_bits : ∀ (P : ℕ) (β : ℕ → ℕ), (∀ q, q < P → β q ≤ 1) →
    ∃ c, c < 2 ^ P ∧ ∀ q, q < P → nb c (P - 1 - q) = β q := by
  intro P
  induction P with
  | zero => intro β _; exact ⟨0, by simp, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ P ih =>
    intro β hβ
    obtain ⟨c0, hc0, hb⟩ := ih β (fun q hq => hβ q (by omega))
    have hP := hβ P (by omega)
    refine ⟨2 * c0 + β P, by rw [pow_succ]; omega, ?_⟩
    intro q hq
    by_cases hqP : q = P
    · subst hqP
      rw [show q + 1 - 1 - q = 0 by omega, nb_eq]
      simp only [pow_zero, Nat.div_one]
      omega
    · have hq' : q < P := by omega
      rw [show P + 1 - 1 - q = 1 + (P - 1 - q) by omega]
      show ((2 * c0 + β P) >>> (1 + (P - 1 - q))) % 2 = β q
      rw [Nat.shiftRight_add]
      have : (2 * c0 + β P) >>> 1 = c0 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      rw [this]
      exact hb q hq'

theorem exists_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    (hs : Simple w A) (hl : Lab C w A e) : ∃ c, IsCode C w e c := by
  obtain ⟨c, hc, hb⟩ := exists_bits C.P
    (fun q => w (e (C.pairs.getD q (0, 0)).1) (e (C.pairs.getD q (0, 0)).2)) (by
      intro q hq
      obtain ⟨h1, h2, _⟩ := hwf.pairOK q hq
      refine hs _ (hl.memA (lt_trans h1 h2)) _ (hl.memA h2) ?_
      intro h
      have := hl.inj _ (lt_trans h1 h2) _ h2 h
      omega)
  refine ⟨c, hc, ?_⟩
  intro i j hij hj
  obtain ⟨h1, h2⟩ := hwf.posOK i j hij hj
  rw [hb _ h1, h2]

theorem perm_facts {C : Cls} {s : ℕ} (h : permOK C s = true) :
    (∀ i, i < C.v → sg s i < C.v ∧ C.degs.getD (sg s i) 0 = C.degs.getD i 0) ∧
    (∀ i, i < C.v → ∀ j, j < C.v → sg s i = sg s j → i = j) := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ⟨lt_of_blt (h1 i hi).1, Nat.eq_of_beq_eq_true (h1 i hi).2⟩, ?_⟩
  intro i hi j hj hij
  rcases h2 i hi j hj with h | h
  · exact Nat.eq_of_beq_eq_true h
  · rw [hij] at h
    have : Nat.beq (sg s j) (sg s j) = true := by simp
    rw [this] at h
    simp at h

theorem lab_perm {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {s : ℕ}
    (hl : Lab C w A e) (hp : permOK C s = true) : Lab C w A (fun i => e (sg s i)) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj h
    exact p2 i hi j hj (hl.inj _ (p1 i hi).1 _ (p1 j hj).1 h)
  · intro x
    rw [hl.mem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have himg : (Finset.range C.v).image (sg s) = Finset.range C.v := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          exact Finset.mem_range.mpr (p1 i (Finset.mem_range.mp hi)).1
        · rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          exact p2 a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
      have hk' : k ∈ (Finset.range C.v).image (sg s) := by
        rw [himg]; exact Finset.mem_range.mpr hk
      rw [Finset.mem_image] at hk'
      obtain ⟨i, hi, hik⟩ := hk'
      exact ⟨i, Finset.mem_range.mp hi, by rw [hik]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨sg s i, (p1 i hi).1, rfl⟩
  · intro i hi
    rw [hl.deg _ (p1 i hi).1, (p1 i hi).2]

theorem code_perm {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P) : nb c' (C.P - 1 - k) = nb c (C.P - 1 - spos C s k) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK k hk
  have hi : (C.pairs.getD k (0, 0)).1 < C.v := lt_trans h1 h2
  have := hc'.2 _ _ h1 h2
  rw [h3] at this
  rw [this]
  unfold spos
  rw [code_upos hw hc (p1 _ hi).1 (p1 _ h2).1]
  intro h
  have := p2 _ hi _ h2 h
  omega

theorem lt_of_symLt {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P)
    (h1 : ∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k'))
    (h2 : nb c (C.P - 1 - k) = 1) (h3 : nb c (C.P - 1 - spos C s k) = 0) : c' < c := by
  refine Nat.lt_of_testBit (C.P - 1 - k) ?_ ?_ ?_
  · rw [testBit_eq, code_perm hwf hw hp hc hc' hk, h3]; rfl
  · rw [testBit_eq, h2]; rfl
  · intro j hj
    by_cases hjP : j < C.P
    · have hk' : C.P - 1 - j < k := by omega
      have e1 := code_perm hwf hw hp hc hc' (k := C.P - 1 - j) (by omega)
      have e2 := h1 (C.P - 1 - j) hk'
      rw [show C.P - 1 - (C.P - 1 - j) = j by omega] at e1 e2
      rw [testBit_eq, testBit_eq, e1, ← e2]
    · have hP : 2 ^ C.P ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc'.1 hP),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc.1 hP)]

theorem class_closed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) : ∀ (c : ℕ) (e : ℕ → V), Lab C w A e → IsCode C w e c →
      ∃ e' c', Lab C w A e' ∧ IsCode C w e' c' ∧ leafCheck C B exc c' = true := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro e hl hc
    rcases hall c hc.1 with hbad | hsym | hleaf
    · exact absurd hbad (not_bad hwf hw hl hc)
    · obtain ⟨s, hp, k, hk, h1, h2, h3⟩ := hsym
      have hl' := lab_perm hl hp
      obtain ⟨c', hc'⟩ := exists_code hwf hs hl'
      exact ih c' (lt_of_symLt hwf hw hp hc hc' hk h1 h2 h3) _ hl' hc'
    · exact ⟨e, c, hl, hc, hleaf⟩

theorem tri_range' (w : V → V → ℕ) (e : ℕ → V) : ∀ (n k : ℕ),
    tri w ((List.range' k n).map e) =
      (List.range' k n).map (fun i => (List.range' (i + 1) (k + n - 1 - i)).map (fun j => w (e i) (e j)))
  | 0, k => rfl
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, List.map_cons]
    show ((List.range' (k + 1) n).map e).map (w (e k)) :: tri w ((List.range' (k + 1) n).map e) = _
    rw [tri_range' w e n (k + 1), List.map_map]
    congr 1
    · rw [show k + (n + 1) - 1 - k = n by omega]; rfl
    · refine List.map_congr_left ?_
      intro i _
      rw [show k + 1 + n - 1 - i = k + (n + 1) - 1 - i by omega]

theorem rowsOf_eq {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hc : IsCode C w e c) :
    rowsOf C.v C.P c = tri w ((List.range' 0 C.v).map e) := by
  rw [tri_range', rowsOf, List.range_eq_range']
  refine List.map_congr_left ?_
  intro i hi
  have hiv : i < C.v := by
    have := List.mem_range'_1.mp hi; omega
  unfold rowOf
  rw [show 0 + C.v - 1 - i = C.v - 1 - i by omega]
  refine List.map_congr_left ?_
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  exact hc.2 i j (by omega) (by omega)

theorem tauLe_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) :
    tau w A (e 0) ≤ (B : ℤ) := by
  have hv := hwf.vgt
  have h0 : e 0 ∈ A := hl.memA (by omega)
  set rest := (List.range' 1 (C.v - 1)).map e with hrest
  have hrange : List.range' 0 C.v = 0 :: List.range' 1 (C.v - 1) := by
    have : C.v = (C.v - 1) + 1 := by omega
    rw [this, List.range'_succ]; simp
  have hrows : rowsOf C.v C.P c = rest.map (fun a => w a (e 0)) :: tri w rest := by
    rw [rowsOf_eq hc, hrange, List.map_cons]
    show rest.map (w (e 0)) :: tri w rest = _
    congr 1
    refine List.map_congr_left ?_
    intro a _
    exact hw (e 0) a
  have hmem : ∀ x, x ∈ rest ↔ ∃ j, 1 ≤ j ∧ j < C.v ∧ e j = x := by
    intro x
    rw [hrest, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := List.mem_range'_1.mp hj
      exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨j, List.mem_range'_1.mpr (by omega), rfl⟩
  have hnd : rest.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy hxy
    have hx' := List.mem_range'_1.mp hx
    have hy' := List.mem_range'_1.mp hy
    exact hl.inj x (by omega) y (by omega) hxy
  have hne : rest ≠ [] := by
    intro h
    have : rest.length = 0 := by rw [h]; rfl
    rw [hrest, List.length_map, List.length_range'] at this
    omega
  have hlen : rest.length ≤ C.v := by
    rw [hrest, List.length_map, List.length_range']; omega
  have hfin : rest.toFinset = A.erase (e 0) := by
    ext x
    rw [List.mem_toFinset, hmem, Finset.mem_erase, hl.mem]
    constructor
    · rintro ⟨j, h1, h2, rfl⟩
      refine ⟨fun h => ?_, j, h2, rfl⟩
      have := hl.inj j h2 0 (by omega) h
      omega
    · rintro ⟨hne0, j, hj, rfl⟩
      refine ⟨j, ?_, hj, rfl⟩
      by_contra hcon
      have : j = 0 := by omega
      exact hne0 (by rw [this])
  have hspec := detQ_spec C.v rest (fun a => w a (e 0)) w hnd hne hlen
    (fun a _ b _ => hw a b)
  unfold tauLe at ht
  rw [hrows] at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨_, hle⟩ := ht
  have hle' : (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 ≤
      B * (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 := Nat.le_of_ble_eq_true hle
  obtain ⟨hpos, hval⟩ := hspec
  rw [tau_eq_detW h0, ← hfin]
  have hposZ : (0 : ℤ) < ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hpos
  have hleZ : ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 : ℤ) ≤
      (B : ℤ) * ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hle'
  rw [← hval] at hleZ
  exact le_of_mul_le_mul_right hleZ hposZ

theorem exists_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l₂ : List β) (l : List α), (l.map g).Perm l₂ → ∃ l' : List α, l'.Perm l ∧ l'.map g = l₂
  | [], l, h => by
    have h1 := h.length_eq
    simp only [List.length_map, List.length_nil] at h1
    have : l = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨[], by rw [this], rfl⟩
  | x :: l₂, l, h => by
    have hx : x ∈ l.map g := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : ((l.erase a).map g).Perm l₂ := by
      have h3 : (g a :: (l.erase a).map g).Perm (g a :: l₂) := (h1.map g).symm.trans h
      exact List.Perm.cons_inv h3
    obtain ⟨l'', hp, hm⟩ := exists_perm_map g l₂ (l.erase a) h2
    exact ⟨a :: l'', (hp.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem exists_lab {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V}
    (hd : degs w A = (C.degs : Multiset ℕ)) : ∃ e, Lab C w A e := by
  have hperm : (A.toList.map (deg w A)).Perm C.degs := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact hd
  obtain ⟨l, hlp, hlm⟩ := exists_perm_map (deg w A) C.degs A.toList hperm
  have hlen : l.length = C.v := by
    rw [← hwf.dlen, ← hlm, List.length_map]
  have hnd : l.Nodup := hlp.nodup_iff.mpr A.nodup_toList
  have hne : l ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; have := hwf.vgt; omega
  obtain ⟨x0, _⟩ := List.exists_mem_of_ne_nil l hne
  refine ⟨fun i => l.getD i x0, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  · intro x
    rw [← Finset.mem_toList, ← hlp.mem_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, List.getD_eq_getElem _ _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · intro i hi
    have hi' : i < l.length := by omega
    show deg w A (l.getD i x0) = C.degs.getD i 0
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by rw [hwf.dlen]; exact hi)]
    have : (l.map (deg w A))[i]'(by rw [List.length_map]; exact hi') = deg w A l[i] := by
      simp
    rw [← this]
    congr 1

theorem class_bound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) {g : V} (hg : g ∈ A) :
    tau w A g ≤ (B : ℤ) ∨ ∃ e c, Lab C w A e ∧ IsCode C w e c ∧ c ∈ exc := by
  obtain ⟨e, hl⟩ := exists_lab hwf hd
  obtain ⟨c, hc⟩ := exists_code hwf hs hl
  obtain ⟨e', c', hl', hc', hleaf⟩ := class_closed hwf hall hw hs c e hl hc
  unfold leafCheck at hleaf
  rw [Bool.or_eq_true] at hleaf
  rcases hleaf with h | h
  · left
    rw [tau_ground hw hg (hl'.memA (i := 0) (by have := hwf.vgt; omega))]
    exact tauLe_sound hwf hw hl' hc' h
  · right
    exact ⟨e', c', hl', hc', by simpa using h⟩

theorem exc_tau {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) {g : V}
    (hg : g ∈ A) : tau w A g ≤ (B : ℤ) := by
  rw [tau_ground hw hg (hl.memA (i := 0) (by have := hwf.vgt; omega))]
  exact tauLe_sound hwf hw hl hc ht

theorem pairsOK_get (C : Cls) (T c : ℕ) : ∀ (ps : List (ℕ × ℕ)) (cs : List (ℕ × ℕ × List ℕ)),
    pairsOK C T c ps cs = true → ∀ k, k < ps.length →
      ∃ cert, pairOK C T c (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 cert = true
  | [], _, _, k, hk => by simp at hk
  | (a, b) :: ps, [], h, _, _ => by cases h
  | (a, b) :: ps, cert :: cs, h, k, hk => by
    have h' : (pairOK C T c a b cert && pairsOK C T c ps cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact ⟨cert, by simpa using h'.1⟩
    | succ k' =>
      have := pairsOK_get C T c ps cs h'.2 k' (by simp only [List.length_cons] at hk; omega)
      simpa using this

theorem degSum_cons (C : Cls) (c i j : ℕ) (js : List ℕ) :
    degSum C c i (j :: js) = if j = i then degSum C c i js
      else nb c (C.P - 1 - upos C.v i j) + degSum C c i js := by
  show (bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)) = _
  cases h : Nat.beq j i with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl

theorem lapSum_cons (C : Cls) (c : ℕ) (ys : List ℕ) (i j : ℕ) (js : List ℕ) :
    lapSum C c ys i (j :: js) = if j = i then lapSum C c ys i js
      else nb c (C.P - 1 - upos C.v i j) * ys.getD j 0 + lapSum C c ys i js := by
  show (bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)) = _
  cases h : Nat.beq j i with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl

theorem lap_list {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) (ys : List ℕ) {i : ℕ} (hi : i < C.v) :
    ∀ J : List ℕ, (∀ k ∈ J, k < C.v) →
      ((degSum C c i J : ℕ) : ℤ) * (ys.getD i 0 : ℤ) - ((lapSum C c ys i J : ℕ) : ℤ) =
        (J.map (fun k => (w (e i) (e k) : ℤ) * ((ys.getD i 0 : ℤ) - (ys.getD k 0 : ℤ)))).sum
  | [], _ => by simp [degSum, lapSum]
  | j :: js, h => by
    have ih := lap_list hw hc ys hi js (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [degSum_cons, lapSum_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases hji : j = i
    · rw [if_pos hji, if_pos hji, hji]; ring
    · rw [if_neg hji, if_neg hji,
        code_upos hw hc hi (h j List.mem_cons_self) (Ne.symm hji)]
      push_cast
      ring

theorem pairOK_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    {c T a b : ℕ} {cert : ℕ × ℕ × List ℕ} (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c)
    (ha : a < C.v) (hb : b < C.v) (hab : a ≠ b) (hok : pairOK C T c a b cert = true) {r : ℚ}
    (hr : IsRes w A (e a) (e b) r) : r.den ≤ T := by
  obtain ⟨D, q, ys⟩ := cert
  unfold pairOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hD, hq⟩, hqT⟩, hyab⟩, hdiv⟩, hrows⟩ := hok
  have hD' : 0 < D := lt_of_blt hD
  have hq' : 0 < q := lt_of_blt hq
  have hqT' : q ≤ T := Nat.le_of_ble_eq_true hqT
  have hyab' : ys.getD b 0 ≤ ys.getD a 0 := Nat.le_of_ble_eq_true hyab
  have hdiv' : (q * (ys.getD a 0 - ys.getD b 0)) % D = 0 := Nat.eq_of_beq_eq_true hdiv

  classical
  let ι : V → ℕ := fun x => if h : ∃ k, k < C.v ∧ e k = x then Classical.choose h else 0
  have hι : ∀ k, k < C.v → ι (e k) = k := by
    intro k hk
    have hex : ∃ k', k' < C.v ∧ e k' = e k := ⟨k, hk, rfl⟩
    have hspec := Classical.choose_spec hex
    show (if h : ∃ k', k' < C.v ∧ e k' = e k then Classical.choose h else 0) = k
    rw [dif_pos hex]
    exact hl.inj _ hspec.1 _ hk hspec.2
  let y : V → ℤ := fun x => (ys.getD (ι x) 0 : ℤ)
  have hy : ∀ k, k < C.v → y (e k) = (ys.getD k 0 : ℤ) := by
    intro k hk
    show ((ys.getD (ι (e k)) 0 : ℕ) : ℤ) = _
    rw [hι k hk]
  have hA : A = (Finset.range C.v).image e := by
    ext x
    rw [hl.mem, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  have hsum : ∀ i, i < C.v → (∑ x ∈ A, (w (e i) x : ℤ) * (y (e i) - y x)) =
      ((degSum C c i (List.range C.v) : ℕ) : ℤ) * (ys.getD i 0 : ℤ) -
        ((lapSum C c ys i (List.range C.v) : ℕ) : ℤ) := by
    intro i hi
    rw [lap_list hw hc ys hi (List.range C.v) (fun k hk => List.mem_range.mp hk), hA,
      Finset.sum_image (fun x hx z hz hxz =>
        hl.inj x (Finset.mem_range.mp hx) z (Finset.mem_range.mp hz) hxz),
      ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    refine List.map_congr_left ?_
    intro k hk
    rw [hy i hi, hy k (List.mem_range.mp hk)]
  have hpot : ∀ x ∈ A, x ≠ e b →
      (∑ z ∈ A, (w x z : ℤ) * (y x - y z)) = if x = e a then (D : ℤ) else 0 := by
    intro x hx hxb
    obtain ⟨i, hi, rfl⟩ := (hl.mem x).mp hx
    have hib : i ≠ b := fun h => hxb (by rw [h])
    rw [hsum i hi]
    rcases hrows i hi with h | h
    · exact absurd (Nat.eq_of_beq_eq_true h) hib
    · have h' := Nat.eq_of_beq_eq_true h
      have h'' : degSum C c i (List.range C.v) * ys.getD i 0 =
          lapSum C c ys i (List.range C.v) + (bif Nat.beq i a then D else 0) := h'
      by_cases hia : i = a
      · subst hia
        have : Nat.beq i i = true := by simp
        rw [this] at h''
        simp only [cond_true] at h''
        rw [if_pos rfl]
        have hz : ((degSum C c i (List.range C.v) * ys.getD i 0 : ℕ) : ℤ) =
            ((lapSum C c ys i (List.range C.v) + D : ℕ) : ℤ) := by rw [h'']
        push_cast at hz
        linarith
      · have hne : e i ≠ e a := fun h => hia (hl.inj i hi a ha h)
        have hbeq : Nat.beq i a = false := by
          cases hh : Nat.beq i a with
          | true => exact absurd (Nat.eq_of_beq_eq_true hh) hia
          | false => rfl
        rw [hbeq] at h''
        simp only [cond_false, Nat.add_zero] at h''
        rw [if_neg hne]
        have hz : ((degSum C c i (List.range C.v) * ys.getD i 0 : ℕ) : ℤ) =
            ((lapSum C c ys i (List.range C.v) : ℕ) : ℤ) := by rw [h'']
        push_cast at hz
        linarith
  have hea : e a ∈ A := hl.memA ha
  have heb : e b ∈ A := hl.memA hb
  have hne : e a ≠ e b := fun h => hab (hl.inj a ha b hb h)
  have hmain := res_of_potential hw hea heb hne y (D : ℤ) hpot hr
  rw [hy a ha, hy b hb] at hmain
  obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hdiv'
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have hzq : (q : ℚ) * r = ((z : ℤ) : ℚ) := by
    have h1 : ((q * (ys.getD a 0 - ys.getD b 0) : ℕ) : ℚ) = ((D * z : ℕ) : ℚ) := by rw [hz]
    rw [Nat.cast_mul, Nat.cast_sub hyab', Nat.cast_mul] at h1
    have h2 : (D : ℚ) * r = (ys.getD a 0 : ℚ) - (ys.getD b 0 : ℚ) := by
      rw [show ((D : ℤ) : ℚ) = (D : ℚ) from by norm_cast] at hmain
      rw [hmain]; push_cast; ring
    have h3 : (D : ℚ) * ((q : ℚ) * r) = (D : ℚ) * (z : ℚ) := by
      rw [← h1, ← h2]; ring
    have := mul_left_cancel₀ hDq h3
    rw [this]; norm_cast
  have hdvd := den_dvd_of_mul_eq_int hq' hzq
  exact le_trans (Nat.le_of_dvd hq' hdvd) hqT'

theorem excOK_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    {c T : ℕ} {certs : List (ℕ × ℕ × List ℕ)} (hw : Symm w) (hl : Lab C w A e)
    (hc : IsCode C w e c) (hok : excOK C T c certs = true) {s t : V} (hs : s ∈ A) (ht : t ∈ A)
    (hst : s ≠ t) {r : ℚ} (hr : IsRes w A s t r) : r.den ≤ T := by
  obtain ⟨i, hi, rfl⟩ := (hl.mem s).mp hs
  obtain ⟨j, hj, rfl⟩ := (hl.mem t).mp ht
  have hij : i ≠ j := fun h => hst (by rw [h])
  have key : ∀ a b, a < b → b < C.v → ∀ r', IsRes w A (e a) (e b) r' → r'.den ≤ T := by
    intro a b hab hb r' hr'
    obtain ⟨h1, h2⟩ := hwf.posOK a b hab hb
    obtain ⟨cert, hcert⟩ := pairsOK_get C T c C.pairs certs hok (pos C.v a b)
      (by rw [hwf.plen]; exact h1)
    rw [h2] at hcert
    exact pairOK_sound hwf hw hl hc (lt_trans hab hb) hb (by omega) hcert hr'
  by_cases h : i < j
  · exact key i j h hj r hr
  · exact key j i (by omega) hi r (hr.swap hst)

end Enum

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

def ExcOK (C : Cls) (Bmax T c : ℕ) : Prop :=
  tauLe C Bmax c = true ∧ ∃ certs, excOK C T c certs = true

theorem excs_nil {P : ℕ → Prop} : ∀ c ∈ ([] : List ℕ), P c :=
  fun _ h => absurd h List.not_mem_nil

theorem excs_cons {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (h : P a) (ht : ∀ c ∈ l, P c) :
    ∀ c ∈ a :: l, P c :=
  List.forall_mem_cons.mpr ⟨h, ht⟩

theorem class_sb {C : Cls} (hwf : wf C = true) {B Bmax T S : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hB : B ≤ S) (hBm : Bmax ≤ S) (w : V → V → ℕ) (A : Finset V) (g : V) (hw : Symm w)
    (hs : Simple w A) (hg : g ∈ A) (hd : degs w A = (C.degs : Multiset ℕ)) :
    tau w A g ≤ (S : ℤ) := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd hg with h | ⟨e, c, hl, hc, hmem⟩
  · have : (B : ℤ) ≤ (S : ℤ) := by exact_mod_cast hB
    exact le_trans h this
  · have h := exc_tau (WF.of_wf hwf) hw hl hc (hexc c hmem).1 hg
    have : (Bmax : ℤ) ≤ (S : ℤ) := by exact_mod_cast hBm
    exact le_trans h this

theorem class_den {C : Cls} (hwf : wf C = true) {B Bmax T : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hBT : B ≤ T) {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) (hsA : s ∈ A) (htA : t ∈ A)
    (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) : r.den ≤ T := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd htA with h | ⟨e, c, hl, hcode, hmem⟩
  · exact le_trans (den_le_of_tau_le hw hsA htA hst hc hr h) hBT
  · obtain ⟨_, certs, hok⟩ := hexc c hmem
    exact excOK_sound (WF.of_wf hwf) hw hl hcode hok hsA htA hst hr

end Enum

end A340708F

namespace A340708F.Enum

def fld (x i4 : Nat) : Nat := Nat.mod (Nat.shiftRight x i4) 16

def packL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 16 (packL l))

def swp (s a4 b4 : Nat) : Nat :=
  Nat.add (Nat.sub s (Nat.add (Nat.shiftLeft (fld s a4) a4) (Nat.shiftLeft (fld s b4) b4)))
    (Nat.add (Nat.shiftLeft (fld s b4) a4) (Nat.shiftLeft (fld s a4) b4))

def expd : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | fuel + 1, sw, s =>
    bif Nat.beq sw 0 then s
    else expd fuel (Nat.shiftRight sw 8)
      (swp s (Nat.mul 4 (Nat.mod sw 16)) (Nat.mul 4 (Nat.mod (Nat.shiftRight sw 4) 16)))

def idp : Nat := 18364758544493064720

def enc (v i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 4 i) (Nat.shiftLeft (Nat.mul 4 j) 6))
    (Nat.shiftLeft (bif Nat.beq (Nat.add j 1) v then Nat.sub (Nat.sub v 1) i else 0) 12)

def fpL (v : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i, j) :: rest => enc v i j :: fpL v rest

def bitsF (c : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => nb c k :: bitsF c n (Nat.sub k 1)

def mixRow (S : Nat) : List Nat → List Nat → List Nat
  | x :: xs, a :: as => Nat.add (Nat.mul S x) a :: mixRow S xs as
  | _, _ => []

def zeros : Nat → List (List Nat)
  | 0 => []
  | n + 1 => List.replicate n 0 :: zeros n

inductive St where
  | start
  | run (fuel acc S : Nat) (mus : List Nat) (A : List (List Nat))
  | done (r : Bool)

def stepBits (v B : Nat) (bits : List Nat) : St → St
  | St.start => St.run v 1 1 bits (zeros (Nat.sub v 1))
  | St.run (fuel + 1) acc S (m0 :: ms) (a :: as) =>
    bif Nat.beq (Nat.add m0 (sumL (mixRow S bits a))) 0 then St.done (Nat.blt 0 acc) else
    match ms with
    | [] => St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))
    | _ :: _ =>
      St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S bits a))) (Nat.sub ms.length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S bits a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S bits a))) m0 ms (mixRow S bits a))
        (elimRows (Nat.add m0 (sumL (mixRow S bits a))) (mixRow S bits a) as)
  | St.run _ _ _ _ _ => St.done false
  | St.done r => St.done r

def resOf : St → Bool
  | St.done r => r
  | _ => false

def stepE (v B b' e : Nat) (st : St) : St :=
  bif Nat.beq (Nat.shiftRight e 12) 0 then st
  else stepBits v B (bitsF b' (Nat.shiftRight e 12) (Nat.sub (Nat.shiftRight e 12) 1)) st

def leafG (C : Cls) (B : Nat) (exc : List Nat) (b : Nat) (st : St) : Bool :=
  resOf (stepBits C.v B [] st) || exc.contains b

def certStep (C : Cls) (p b : Nat) : List Nat → Step
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 4096) 0 then
      (bif symCheck C (expd 16 (Nat.div c 4096) idp) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def nodeG (C : Cls) (p b : Nat) (certs : List Nat) (k : List Nat → Option (List Nat)) :
    Option (List Nat) :=
  match certStep C p b certs with
  | Step.stop r => some r
  | Step.fail => none
  | Step.cont certs' => k certs'

def kids (dl dh : Bool) (k0 k1 : List Nat → Option (List Nat)) (certs : List Nat) :
    Option (List Nat) :=
  match (bif dl then some certs else k0 certs) with
  | none => none
  | some c1 => bif dh then some c1 else k1 c1

def visitG (C : Cls) (B : Nat) (exc : List Nat) :
    List Nat → Nat → Nat → Nat → Nat → St → List Nat → Option (List Nat)
  | [], p, b, _, _, st, certs =>
    nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none)
  | e :: rest, p, b, hr, lr, st, certs =>
    nodeG C p b certs (kids
      (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
        (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        (stepE C.v B (Nat.mul 2 b) e st) cs)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
        (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs))

def stW (v B p b : Nat) : List Nat → Nat → St → St
  | [], _, st => st
  | e :: es, q, st =>
    bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
    else st

def roomH (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (C.degs.getD k 0) (ones p b (C.inc.getD k [])))

def roomL (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (Nat.sub (Nat.sub C.v 1) (C.degs.getD k 0))
    (Nat.sub (decd p (C.inc.getD k [])) (ones p b (C.inc.getD k []))))

def visitRoot (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) (p b : Nat)
    (certs : List Nat) : Option (List Nat) :=
  bif (List.range C.v).any (fun i => ovr C p b i) then some certs
  else visitG C B exc (fp.drop p) p b (packL (roomH C p b)) (packL (roomL C p b))
    (stW C.v B p b fp 0 St.start) certs

def runG (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) : List Nat → List Nat → Nat → Nat
  | [], certs, nxt => bif certs.isEmpty then nxt else 0
  | r :: rest, certs, nxt =>
    bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq (Nat.shiftLeft (Nat.sub r (Nat.pow 2 (Nat.log2 r))) (Nat.sub C.P (Nat.log2 r))) nxt then
      match visitRoot C B exc fp (Nat.log2 r) (Nat.sub r (Nat.pow 2 (Nat.log2 r))) certs with
      | some c1 => runG C B exc fp rest c1
          (Nat.shiftLeft (Nat.add (Nat.sub r (Nat.pow 2 (Nat.log2 r))) 1) (Nat.sub C.P (Nat.log2 r)))
      | none => 0
    else 0

def ckG (C : Cls) (B : Nat) (exc : List Nat) (lo : Nat) (roots certs : List Nat) : Nat :=
  bif C.degs.all (fun d => Nat.blt d 16) then runG C B exc (fpL C.v C.pairs) roots certs lo else 0

def wf2 (C : Cls) : Bool :=
  Nat.beq (C.pairs.getD 0 (Nat.sub C.v 1, 0)).1 0 &&
  (List.range C.P).all (fun q =>
    Nat.beq (C.pairs.getD (Nat.add q 1) (Nat.sub C.v 1, 0)).1
      (bif Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v then Nat.add (C.pairs.getD q (0, 0)).1 1
       else (C.pairs.getD q (0, 0)).1))

def rowPairs (i : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | n + 1, j, acc => (i, j) :: rowPairs i n (Nat.add j 1) acc

def allPairs (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => rowPairs i (Nat.sub (Nat.sub v 1) i) (Nat.add i 1) (allPairs v n (Nat.add i 1))

def mkCls (v : Nat) (degs : List Nat) : Cls where
  v := v
  P := Nat.div (Nat.mul v (Nat.sub v 1)) 2
  pairs := allPairs v v 0
  inc := (List.range v).map (fun i =>
    ((List.range v).filter (fun j => !(Nat.beq j i))).map (fun j => upos v i j))
  degs := degs

end A340708F.Enum

namespace A340708F.Enum

theorem nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  cases hb : Nat.beq a b with
  | true => rfl
  | false => exact absurd h (Nat.ne_of_beq_eq_false hb)

theorem packL_cons (a : ℕ) (l : List ℕ) : packL (a :: l) = a + 16 * packL l := rfl

theorem fld_eq (x i4 : ℕ) : fld x i4 = x / 2 ^ i4 % 16 := by
  show (x >>> i4) % 16 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem pack_add (f g h : ℕ → ℕ) : ∀ (n s : ℕ), (∀ k, s ≤ k → k < s + n → f k + g k = h k) →
    packL ((List.range' s n).map f) + packL ((List.range' s n).map g) =
      packL ((List.range' s n).map h)
  | 0, _, _ => rfl
  | n + 1, s, hk => by
    have ih := pack_add f g h n (s + 1) (fun k h1 h2 => hk k (by omega) (by omega))
    have h0 := hk s (le_refl _) (by omega)
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, packL_cons, packL_cons,
      packL_cons]
    omega

theorem pack_ind (i : ℕ) : ∀ (n s : ℕ),
    packL ((List.range' s n).map (fun k => if k = i then 1 else 0)) =
      if s ≤ i ∧ i < s + n then 16 ^ (i - s) else 0
  | 0, s => by
    have : ¬(s ≤ i ∧ i < s + 0) := by omega
    rw [if_neg this]
    rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, packL_cons, pack_ind i n (s + 1)]
    by_cases h1 : s = i
    · subst h1
      have h2 : ¬(s + 1 ≤ s ∧ s < s + 1 + n) := by omega
      have h3 : s ≤ s ∧ s < s + (n + 1) := by omega
      rw [if_pos rfl, if_neg h2, if_pos h3, Nat.sub_self]
      rfl
    · rw [if_neg h1]
      by_cases h2 : s + 1 ≤ i ∧ i < s + 1 + n
      · have h3 : s ≤ i ∧ i < s + (n + 1) := by omega
        rw [if_pos h2, if_pos h3]
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this, pow_succ]
        omega
      · have h3 : ¬(s ≤ i ∧ i < s + (n + 1)) := by omega
        rw [if_neg h2, if_neg h3]

theorem fld_pack (f : ℕ → ℕ) (hf : ∀ k, f k < 16) : ∀ (n s i : ℕ), s ≤ i → i < s + n →
    fld (packL ((List.range' s n).map f)) (4 * (i - s)) = f i
  | 0, s, i, h1, h2 => by omega
  | n + 1, s, i, h1, h2 => by
    rw [List.range'_succ, List.map_cons, packL_cons, fld_eq]
    have hs := hf s
    by_cases h : i = s
    · subst h
      rw [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one]
      omega
    · have ih := fld_pack f hf n (s + 1) i (by omega) (by omega)
      rw [fld_eq] at ih
      have e : 4 * (i - s) = 4 + 4 * (i - (s + 1)) := by omega
      rw [e, pow_add, ← Nat.div_div_eq_div_mul]
      have e2 : (f s + 16 * packL ((List.range' (s + 1) n).map f)) / 2 ^ 4 =
          packL ((List.range' (s + 1) n).map f) := by
        norm_num
        omega
      rw [e2]
      exact ih

theorem room_fld {v : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k < 16) {i : ℕ} (hi : i < v) :
    fld (packL ((List.range' 0 v).map f)) (4 * i) = f i := by
  have := fld_pack f hf v 0 i (Nat.zero_le _) (by omega)
  rwa [Nat.sub_zero] at this

theorem shl_one (i : ℕ) : 1 <<< (4 * i) = 16 ^ i := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  norm_num

theorem room_sub {v : ℕ} {f : ℕ → ℕ} {i j : ℕ} (hi : i < v) (hj : j < v) (hij : i ≠ j)
    (h1 : 1 ≤ f i) (h2 : 1 ≤ f j) :
    packL ((List.range' 0 v).map f) - (1 <<< (4 * i) + 1 <<< (4 * j)) =
      packL ((List.range' 0 v).map
        (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))) := by
  have a1 := pack_add (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) f v 0 (by
        intro k _ _
        show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
          ((if k = i then 1 else 0) + (if k = j then 1 else 0)) = f k
        by_cases e1 : k = i
        · subst e1
          rw [if_pos rfl, if_neg hij]
          omega
        · by_cases e2 : k = j
          · subst e2
            rw [if_neg e1, if_pos rfl]
            omega
          · rw [if_neg e1, if_neg e2]
            omega)
  have a2 := pack_add (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) v 0 (fun _ _ _ => rfl)
  have hi' : 0 ≤ i ∧ i < 0 + v := by omega
  have hj' : 0 ≤ j ∧ j < 0 + v := by omega
  rw [pack_ind i v 0, pack_ind j v 0, if_pos hi', if_pos hj', Nat.sub_zero, Nat.sub_zero] at a2
  rw [shl_one, shl_one]
  omega

theorem shr_two (b x m : ℕ) (hx : x < 2) : (2 * b + x) >>> (m + 1) = b >>> m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, Nat.mul_comm (2 ^ m) 2,
    ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem pb_succ (p b x q : ℕ) (hx : x < 2) (hq : q < p) :
    pb (p + 1) (2 * b + x) q = pb p b q := by
  show ((2 * b + x) >>> (p + 1 - 1 - q)) % 2 = (b >>> (p - 1 - q)) % 2
  have e : p + 1 - 1 - q = (p - 1 - q) + 1 := by omega
  rw [e, shr_two b x _ hx]

theorem pb_last (p b x : ℕ) (hx : x < 2) : pb (p + 1) (2 * b + x) p = x := by
  show ((2 * b + x) >>> (p + 1 - 1 - p)) % 2 = x
  have e : p + 1 - 1 - p = 0 := by omega
  rw [e, Nat.shiftRight_zero]
  omega

theorem ones_step (p b x : ℕ) (hx : x < 2) : ∀ L : List ℕ,
    ones (p + 1) (2 * b + x) L = ones p b L + x * L.count p
  | [] => by
    show 0 = 0 + x * 0
    omega
  | q :: qs => by
    have ih := ones_step p b x hx qs
    rw [ones_cons, ones_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, pb_succ p b x q hx h1, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, pb_last q b x hx, List.count_cons_self, Nat.mul_succ]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem decd_step (p : ℕ) : ∀ L : List ℕ, decd (p + 1) L = decd p L + L.count p
  | [] => rfl
  | q :: qs => by
    have ih := decd_step p qs
    rw [decd_cons, decd_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, List.count_cons_self]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem ones_step0 (p b : ℕ) (L : List ℕ) : ones (p + 1) (2 * b) L = ones p b L := by
  have h := ones_step p b 0 (by omega) L
  simpa using h

theorem ones_le_decd (p b : ℕ) : ∀ L : List ℕ, ones p b L ≤ decd p L
  | [] => le_rfl
  | q :: qs => by
    have ih := ones_le_decd p b qs
    have := pb_le p b q
    rw [ones_cons, decd_cons]
    split_ifs <;> omega

theorem mem_inc_left {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD i [] := by
  rw [hwf.incOK i (by omega), List.mem_map]
  refine ⟨j, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨hj, ?_⟩
    rw [nbeq_false (by omega : j ≠ i)]
    rfl
  · unfold upos
    rw [blt_true hij]
    rfl

theorem mem_inc_right {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD j [] := by
  rw [hwf.incOK j hj, List.mem_map]
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [nbeq_false (by omega : i ≠ j)]
    rfl
  · unfold upos
    rw [blt_false (by omega : ¬j < i)]
    rfl

def RoomH (C : Cls) (p b hr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ hr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.degs.getD k 0 ≤ f k + ones p b (C.inc.getD k [])

def RoomL (C : Cls) (p b lr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ lr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
      f k + decd p (C.inc.getD k [])

section step

variable {C : Cls} (hwf : WF C) {p b i j : ℕ} (hpP : p < C.P)
  (hpair : C.pairs.getD p (0, 0) = (i, j))

include hwf hpP hpair

theorem pair_facts : i < j ∧ j < C.v ∧ 1 ≤ (C.inc.getD i []).count p ∧
    1 ≤ (C.inc.getD j []).count p := by
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK p hpP
  rw [hpair] at h1 h2 h3
  have h1' : i < j := h1
  have h2' : j < C.v := h2
  have h3' : pos C.v i j = p := h3
  refine ⟨h1', h2', ?_, ?_⟩
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_left hwf h1' h2')
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_right hwf h1' h2')

theorem dead_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b + 1) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step p b 1 (by omega) (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step p b 1 (by omega) (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)

theorem dead_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step0 p b (C.inc.getD i [])
    have h3 := decd_step p (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD i 0 <
      decd (p + 1) (C.inc.getD i []) - ones (p + 1) (2 * b) (C.inc.getD i [])
    omega
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step0 p b (C.inc.getD j [])
    have h3 := decd_step p (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD j 0 <
      decd (p + 1) (C.inc.getD j []) - ones (p + 1) (2 * b) (C.inc.getD j [])
    omega

theorem roomH_non {hr : ℕ} (hH : RoomH C p b hr) : RoomH C (p + 1) (2 * b) hr := by
  obtain ⟨f, hf, he, hle⟩ := hH
  refine ⟨f, hf, he, fun k hk => ?_⟩
  rw [ones_step0]
  exact hle k hk

theorem roomL_edge {lr : ℕ} (hL : RoomL C p b lr) : RoomL C (p + 1) (2 * b + 1) lr := by
  obtain ⟨f, hf, he, hle⟩ := hL
  refine ⟨f, hf, he, fun k hk => ?_⟩
  have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
  have h3 := decd_step p (C.inc.getD k [])
  have h4 := hle k hk
  omega

theorem roomH_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = false) :
    RoomH C (p + 1) (2 * b + 1) (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
    have h4 := hle k hk
    show C.degs.getD k 0 ≤ f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
      ones (p + 1) (2 * b + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

theorem roomL_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = false) :
    RoomL C (p + 1) (2 * b) (lr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step0 p b (C.inc.getD k [])
    have h3 := decd_step p (C.inc.getD k [])
    have h4 := hle k hk
    show C.v - 1 - C.degs.getD k 0 + ones (p + 1) (2 * b) (C.inc.getD k []) ≤
      f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
        decd (p + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

end step

theorem enc_i (v i j : ℕ) (hi : i < 16) : Nat.mod (enc v i j) 64 = 4 * i := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) % 64 = 4 * i
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_j (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.mod (Nat.shiftRight (enc v i j) 6) 64 = 4 * j := by
  show ((4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 6) % 64
    = 4 * j
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_n (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.shiftRight (enc v i j) 12 = (bif Nat.beq (j + 1) v then v - 1 - i else 0) := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 12 = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem stepE_enc (v B b' i j : ℕ) (st : St) (hi : i < 16) (hj : j < 16) (hij : i < j)
    (hjv : j < v) :
    stepE v B b' (enc v i j) st =
      if j + 1 = v then stepBits v B (bitsF b' (v - 1 - i) (v - 1 - i - 1)) st else st := by
  show (bif Nat.beq (Nat.shiftRight (enc v i j) 12) 0 then st
    else stepBits v B (bitsF b' (Nat.shiftRight (enc v i j) 12)
      (Nat.sub (Nat.shiftRight (enc v i j) 12) 1)) st) = _
  rw [enc_n v i j hi hj]
  by_cases h : j + 1 = v
  · rw [if_pos h, nbeq_true h]
    simp only [cond_true]
    rw [nbeq_false (by omega : v - 1 - i ≠ 0)]
    rfl
  · rw [if_neg h, nbeq_false h]
    rfl

theorem fpL_drop (v : ℕ) : ∀ (l : List (ℕ × ℕ)) (p : ℕ), (fpL v l).drop p = fpL v (l.drop p)
  | [], p => by cases p <;> rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, p + 1 => fpL_drop v rest p

theorem drop_getD {α : Type} (d : α) : ∀ (l : List α) (p : ℕ), p < l.length →
    l.drop p = l.getD p d :: l.drop (p + 1)
  | [], p, h => by simp at h
  | a :: l, 0, _ => rfl
  | a :: l, p + 1, h => by
    have := drop_getD d l p (by simpa using h)
    show l.drop p = (a :: l).getD (p + 1) d :: l.drop (p + 1)
    rw [List.getD_cons_succ]
    exact this

theorem getD_default {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d d' : α) :
    l.getD i d = l.getD i d' := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem stW_done (v B p b : ℕ) : ∀ (es : List ℕ) (q : ℕ) (st : St), p ≤ q →
    stW v B p b es q st = st
  | [], _, _, _ => rfl
  | e :: es, q, st, h => by
    show (bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
      else st) = st
    rw [blt_false (by omega)]
    rfl

theorem stW_succ (v B p b x e : ℕ) (rest : List ℕ) (hx : x < 2) :
    ∀ (es : List ℕ) (q : ℕ) (st : St), q ≤ p → es.drop (p - q) = e :: rest →
      stW v B (p + 1) (2 * b + x) es q st = stepE v B (2 * b + x) e (stW v B p b es q st)
  | [], q, st, _, hd => by simp at hd
  | e0 :: es, q, st, hq, hd => by
    have hL : stW v B (p + 1) (2 * b + x) (e0 :: es) q st = (bif Nat.blt q (p + 1) then
        stW v B (p + 1) (2 * b + x) es (q + 1)
          (stepE v B ((2 * b + x) >>> (p + 1 - (q + 1))) e0 st) else st) := rfl
    have hR : stW v B p b (e0 :: es) q st = (bif Nat.blt q p then
        stW v B p b es (q + 1) (stepE v B (b >>> (p - (q + 1))) e0 st) else st) := rfl
    rw [hL, hR]
    by_cases h : q < p
    · have e1 : p - q = (p - (q + 1)) + 1 := by omega
      rw [e1, List.drop_succ_cons] at hd
      have ih := stW_succ v B p b x e rest hx es (q + 1)
        (stepE v B (b >>> (p - (q + 1))) e0 st) (by omega) hd
      have e2 : (2 * b + x) >>> (p + 1 - (q + 1)) = b >>> (p - (q + 1)) := by
        have : p + 1 - (q + 1) = (p - (q + 1)) + 1 := by omega
        rw [this, shr_two b x _ hx]
      rw [blt_true h, blt_true (by omega : q < p + 1), e2]
      exact ih
    · have hqp : q = p := by omega
      subst hqp
      rw [Nat.sub_self, List.drop_zero] at hd
      injection hd with h1 h2
      subst h1
      rw [blt_false h, blt_true (by omega : q < q + 1), stW_done v B (q + 1) _ es (q + 1) _ (le_refl _),
        Nat.sub_self, Nat.shiftRight_zero]
      rfl

theorem nb_shr (c s k : ℕ) : nb (c >>> s) k = nb c (s + k) := by
  show ((c >>> s) >>> k) % 2 = (c >>> (s + k)) % 2
  rw [← Nat.shiftRight_add]

theorem bitsF_row (v P c i s : ℕ) : ∀ (n j0 k : ℕ),
    (∀ m, m < n → s + (k - m) = P - 1 - pos v i (j0 + m)) →
    bitsF (c >>> s) n k = (List.range' j0 n).map (fun j => nb c (P - 1 - pos v i j))
  | 0, _, _, _ => rfl
  | n + 1, j0, k, h => by
    have h0 := h 0 (by omega)
    rw [Nat.sub_zero, Nat.add_zero] at h0
    have ih := bitsF_row v P c i s n (j0 + 1) (k - 1) (fun m hm => by
      have := h (m + 1) (by omega)
      rw [show j0 + 1 + m = j0 + (m + 1) by omega, ← this]
      omega)
    show nb (c >>> s) k :: bitsF (c >>> s) n (k - 1) = _
    rw [List.range'_succ, List.map_cons, nb_shr, h0, ih]

theorem row_bits {C : Cls} {q i j : ℕ} (hq : q < C.P) (hpos : pos C.v i j = q) (hij : i < j)
    (hjv : j + 1 = C.v) (c : ℕ) :
    bitsF (c >>> (C.P - (q + 1))) (C.v - 1 - i) (C.v - 1 - i - 1) = rowOf C.v C.P c i := by
  unfold rowOf
  apply bitsF_row
  intro m hm
  subst hpos
  unfold pos at hq ⊢
  omega

structure WF2 (C : Cls) : Prop where
  row0 : (C.pairs.getD 0 (C.v - 1, 0)).1 = 0
  rowS : ∀ q, q < C.P → (C.pairs.getD (q + 1) (C.v - 1, 0)).1 =
    if (C.pairs.getD q (0, 0)).2 + 1 = C.v then (C.pairs.getD q (0, 0)).1 + 1
    else (C.pairs.getD q (0, 0)).1

theorem WF2.of_wf2 {C : Cls} (h : wf2 C = true) : WF2 C := by
  unfold wf2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, fun q hq => ?_⟩
  have h3 := Nat.eq_of_beq_eq_true (h2 q hq)
  by_cases hc : (C.pairs.getD q (0, 0)).2 + 1 = C.v
  · rw [if_pos hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = true := nbeq_true hc
    rw [hb] at h3
    exact h3
  · rw [if_neg hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = false := nbeq_false hc
    rw [hb] at h3
    exact h3

def stF (v B : ℕ) (rows : List (List ℕ)) (st : St) : St :=
  rows.foldl (fun st x => stepBits v B x st) st

theorem path_state {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) : ∀ q, q ≤ C.P →
    stW C.v B q (c >>> (C.P - q)) (fpL C.v C.pairs) 0 St.start =
      stF C.v B ((List.range (C.pairs.getD q (C.v - 1, 0)).1).map (rowOf C.v C.P c)) St.start
  | 0, _ => by
    rw [stW_done _ _ _ _ _ _ _ (le_refl 0), hw2.row0]
    rfl
  | q + 1, hq => by
    have ih := path_state hwf hw2 B c q (by omega)
    have hqP : q < C.P := by omega
    have hpl : q < C.pairs.length := by rw [hwf.plen]; exact hqP
    obtain ⟨hij, hjv, hpos⟩ := hwf.pairOK q hqP
    have hrow := hw2.rowS q hqP
    rw [getD_default hpl (C.v - 1, 0) (0, 0)] at ih
    have hdrop : (fpL C.v C.pairs).drop (q - 0) =
        enc C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 ::
          fpL C.v (C.pairs.drop (q + 1)) := by
      rw [Nat.sub_zero, fpL_drop, drop_getD (0, 0) C.pairs q hpl]
      rfl
    generalize C.pairs.getD q (0, 0) = pr at hij hjv hpos hrow ih hdrop
    obtain ⟨i, j⟩ := pr
    have hij' : i < j := hij
    have hjv' : j < C.v := hjv
    have hpos' : pos C.v i j = q := hpos
    have hv16 := hwf.vlt
    have hx : c >>> (C.P - (q + 1)) =
        2 * (c >>> (C.P - q)) + (c >>> (C.P - (q + 1))) % 2 := by
      have e : C.P - q = (C.P - (q + 1)) + 1 := by omega
      rw [e, Nat.shiftRight_succ]
      omega
    have hs := stW_succ C.v B q (c >>> (C.P - q)) ((c >>> (C.P - (q + 1))) % 2) (enc C.v i j)
      (fpL C.v (C.pairs.drop (q + 1))) (Nat.mod_lt _ (by norm_num)) (fpL C.v C.pairs) 0 St.start
      (Nat.zero_le _) hdrop
    rw [← hx, ih, stepE_enc C.v B _ i j _ (by omega) (by omega) hij' hjv'] at hs
    rw [hs, hrow]
    show _ = stF C.v B ((List.range (if j + 1 = C.v then i + 1 else i)).map (rowOf C.v C.P c))
      St.start
    by_cases h : j + 1 = C.v
    · rw [if_pos h, if_pos h, row_bits hqP hpos' hij' h c, List.range_succ, List.map_append]
      show _ = List.foldl _ _ _
      rw [List.foldl_append]
      rfl
    · rw [if_neg h, if_neg h]

def detLe (B : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | 0, _, _, _ => false
  | fuel + 1, acc, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc else
    match ms with
    | [] => Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)
    | _ :: _ =>
      detLe B fuel (Nat.mul acc (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
        (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)
  | _ + 1, _, _, _ => false

def mixRows (S : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | x :: xs, a :: as => mixRow S x a :: mixRows S xs as
  | _, _ => []

def fin (B : ℕ) : St → List (List ℕ) → Bool
  | St.start, _ => false
  | St.run fuel acc S mus A, X => detLe B fuel acc mus (mixRows S X A)
  | St.done r, _ => r

theorem zipW_mix (p ci S : ℕ) : ∀ (x a c' : List ℕ),
    zipW p ci (mixRow S x a) c' = mixRow (p * S) x (zipW p ci a c')
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x0 :: xs, a0 :: as, cj :: cs => by
    show (p * (S * x0 + a0) + ci * cj) :: zipW p ci (mixRow S xs as) cs =
      (p * S * x0 + (p * a0 + ci * cj)) :: mixRow (p * S) xs (zipW p ci as cs)
    rw [zipW_mix p ci S xs as cs]
    congr 1
    ring

theorem elimRows_mix (p S : ℕ) : ∀ (c : List ℕ) (X A : List (List ℕ)),
    elimRows p c (mixRows S X A) = mixRows (p * S) X (elimRows p c A)
  | [], X, A => by cases X <;> cases A <;> rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | ci :: c', x :: xs, a :: as => by
    show zipW p ci (mixRow S x a) c' :: elimRows p c' (mixRows S xs as) =
      mixRow (p * S) x (zipW p ci a c') :: mixRows (p * S) xs (elimRows p c' as)
    rw [zipW_mix, elimRows_mix p S c' xs as]

theorem stepBits_ne (v B : ℕ) (x : List ℕ) : ∀ st, stepBits v B x st ≠ St.start
  | St.start => fun h => by cases h
  | St.done _ => fun h => by cases h
  | St.run 0 _ _ _ _ => fun h => by cases h
  | St.run (_ + 1) _ _ [] _ => fun h => by cases h
  | St.run (_ + 1) _ _ (_ :: _) [] => fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel _ _ _ _) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h

theorem fin_step (v B : ℕ) (x : List ℕ) (X : List (List ℕ)) : ∀ st, st ≠ St.start →
    fin B (stepBits v B x st) X = fin B st (x :: X)
  | St.start, h => absurd rfl h
  | St.done _, _ => rfl
  | St.run 0 _ _ _ _, _ => rfl
  | St.run (_ + 1) _ _ [] _, _ => rfl
  | St.run (_ + 1) _ _ (_ :: _) [], _ => rfl
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> rfl
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else detLe B fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) (mixRows S X as)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 with
    | true => rfl
    | false =>
      show detLe B fuel _ _ (mixRows (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S) X
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) = _
      rw [elimRows_mix]
      rfl

theorem detLe_nil (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ), detLe B fuel acc mus [] = false
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, _ :: _ => rfl

theorem resOf_fin (B : ℕ) : ∀ st, resOf st = fin B st []
  | St.start => rfl
  | St.done _ => rfl
  | St.run fuel acc S mus A => by
    show false = detLe B fuel acc mus (mixRows S [] A)
    rw [show mixRows S [] A = [] from rfl, detLe_nil]

theorem fin_fold (v B : ℕ) : ∀ (rows : List (List ℕ)) (st : St), st ≠ St.start →
    resOf (stF v B rows st) = fin B st rows
  | [], st, _ => resOf_fin B st
  | x :: rows, st, h => by
    show resOf (stF v B rows (stepBits v B x st)) = _
    rw [fin_fold v B rows _ (stepBits_ne v B x st), fin_step v B x rows st h]

def decr : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: decr n

theorem mixRow_zero : ∀ (x : List ℕ) (n : ℕ), x.length = n →
    mixRow 1 x (List.replicate n 0) = x
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | x0 :: xs, n + 1, h => by
    show (1 * x0 + 0) :: mixRow 1 xs (List.replicate n 0) = x0 :: xs
    rw [mixRow_zero xs n (by simpa using h)]
    simp

theorem mix_zeros : ∀ (n : ℕ) (X : List (List ℕ)), X.map List.length = decr n →
    mixRows 1 X (zeros n) = X
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [decr] at h
  | _ + 1, [], h => by simp [decr] at h
  | n + 1, x :: xs, h => by
    have h' : x.length :: xs.map List.length = n :: decr n := h
    injection h' with h1 h2
    show mixRow 1 x (List.replicate n 0) :: mixRows 1 xs (zeros n) = x :: xs
    rw [mixRow_zero x n h1, mix_zeros n xs h2]

theorem rows_len (v P c : ℕ) : ∀ (n s : ℕ), s + n = v →
    ((List.range' s n).map (rowOf v P c)).map List.length = decr n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.map_cons, rows_len v P c n (s + 1) (by omega)]
    show (rowOf v P c s).length :: decr n = n :: decr n
    congr 1
    unfold rowOf
    rw [List.length_map, List.length_range']
    omega

theorem detLe_detQ (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ) (rows : List (List ℕ)),
    detLe B fuel acc mus rows = (Nat.blt 0 (acc * (detQ fuel mus rows).2) &&
      Nat.ble (detQ fuel mus rows).1 (B * (acc * (detQ fuel mus rows).2)))
  | 0, acc, _, _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, [], _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, _ :: _, [] => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | fuel + 1, acc, m0 :: [], c :: rs => by
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      show (Nat.blt 0 acc && Nat.ble m0 (B * acc)) =
        (Nat.blt 0 (acc * 1) && Nat.ble m0 (B * (acc * 1)))
      rw [Nat.mul_one]
  | fuel + 1, acc, m0 :: m1 :: ms, c :: rs => by
    have ih := detLe_detQ B fuel
      (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
      (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else detLe B fuel (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
        (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      rw [ih]
      show _ = (Nat.blt 0 (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
          (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1))) &&
        Nat.ble (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1
          (B * (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
            (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1)))))
      rw [Nat.mul_assoc, Nat.mul_comm ((m0 + sumL c) ^ ((m1 :: ms).length - 1))]
      rfl

theorem range_last (n : ℕ) (h : 0 < n) : List.range n = List.range (n - 1) ++ [n - 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ]
  rfl

theorem range_first (n : ℕ) (h : 0 < n) : List.range n = 0 :: List.range' 1 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_eq_range', List.range'_succ]
  rfl

theorem leaf_tau {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) :
    resOf (stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start)) = tauLe C B c := by
  have hv := hwf.vgt
  have h1 := path_state hwf hw2 B c C.P (le_refl _)
  rw [Nat.sub_self, Nat.shiftRight_zero,
    getD_nil_of_le (by rw [hwf.plen] : C.pairs.length ≤ C.P)] at h1
  have hrows : rowsOf C.v C.P c =
      rowOf C.v C.P c 0 :: (List.range' 1 (C.v - 1)).map (rowOf C.v C.P c) := by
    unfold rowsOf
    rw [range_first C.v (by omega), List.map_cons]
  have hlast : rowOf C.v C.P c (C.v - 1) = [] := by
    unfold rowOf
    rw [Nat.sub_self]
    rfl
  have h2 : stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start) =
      stF C.v B (rowsOf C.v C.P c) St.start := by
    rw [h1]
    unfold rowsOf
    rw [range_last C.v (by omega), List.map_append]
    show _ = List.foldl _ _ _
    rw [List.foldl_append, List.map_cons, hlast]
    rfl
  rw [h2, hrows]
  show resOf (stF C.v B ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c))
    (St.run C.v 1 1 (rowOf C.v C.P c 0) (zeros (C.v - 1)))) = _
  rw [fin_fold C.v B _ _ (fun h => by cases h)]
  show detLe B C.v 1 (rowOf C.v C.P c 0)
    (mixRows 1 ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c)) (zeros (C.v - 1))) = _
  rw [mix_zeros (C.v - 1) _ (rows_len C.v C.P c (C.v - 1) 1 (by omega)), detLe_detQ]
  unfold tauLe
  rw [hrows, Nat.one_mul]
  rfl

theorem certStep_stop {C : Cls} (hwf : WF C) {p b c : ℕ} {certs r : List ℕ} (h : Pre C p b c)
    (hs : certStep C p b certs = Step.stop r) : SymLt C c := by
  cases certs with
  | nil => cases hs
  | cons c' cs =>
    have hs' : (bif Nat.beq (Nat.mod c' 4096) 0 then
        (bif symCheck C (expd 16 (Nat.div c' 4096) idp) p b then Step.stop cs else Step.fail)
        else Step.cont (Nat.sub c' 1 :: cs)) = Step.stop r := hs
    cases hm : Nat.beq (Nat.mod c' 4096) 0 with
    | false => rw [hm] at hs'; cases hs'
    | true =>
      rw [hm] at hs'
      cases hsym : symCheck C (expd 16 (Nat.div c' 4096) idp) p b with
      | false => rw [hsym] at hs'; cases hs'
      | true => exact sym_lt hwf h hsym

theorem visitG_nil (C : Cls) (B : ℕ) (exc : List ℕ) (p b hr lr : ℕ) (st : St) (certs : List ℕ) :
    visitG C B exc [] p b hr lr st certs =
      nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none) := rfl

theorem visitG_cons (C : Cls) (B : ℕ) (exc : List ℕ) (e : ℕ) (rest : List ℕ) (p b hr lr : ℕ)
    (st : St) (certs : List ℕ) :
    visitG C B exc (e :: rest) p b hr lr st certs =
      nodeG C p b certs (kids
        (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
          (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          (stepE C.v B (Nat.mul 2 b) e st) cs)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
          (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs)) := rfl

theorem nodeG_some {C : Cls} {p b : ℕ} {certs certs' : List ℕ}
    {k : List ℕ → Option (List ℕ)} (h : nodeG C p b certs k = some certs') :
    (∃ r, certStep C p b certs = Step.stop r) ∨
      ∃ certs1, certStep C p b certs = Step.cont certs1 ∧ k certs1 = some certs' := by
  unfold nodeG at h
  cases hn : certStep C p b certs with
  | stop r => exact Or.inl ⟨r, rfl⟩
  | fail => rw [hn] at h; cases h
  | cont c1 =>
    rw [hn] at h
    exact Or.inr ⟨c1, rfl, h⟩

theorem kids_some {dl dh : Bool} {k0 k1 : List ℕ → Option (List ℕ)} {certs certs' : List ℕ}
    (h : kids dl dh k0 k1 certs = some certs') :
    ∃ c1, (bif dl then some certs else k0 certs) = some c1 ∧
      (bif dh then some c1 else k1 c1) = some certs' := by
  unfold kids at h
  cases h0 : (bif dl then some certs else k0 certs) with
  | none => rw [h0] at h; cases h
  | some c1 =>
    rw [h0] at h
    exact ⟨c1, rfl, h⟩

theorem visitG_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hr lr : ℕ) (st : St) (certs certs' : List ℕ),
      visitG C B exc (fpL C.v ps) p b hr lr st certs = some certs' →
      C.pairs.drop p = ps → p + ps.length = C.P → RoomH C p b hr → RoomL C p b lr →
      st = stW C.v B p b (fpL C.v C.pairs) 0 St.start →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro ps
  induction ps with
  | nil =>
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hpP : p = C.P := by simpa using hlen
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    rw [show fpL C.v [] = [] from rfl, visitG_nil] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · cases hl : leafG C B exc b st with
      | false =>
        have hk' : (bif leafG C B exc b st then some certs1 else none) = some certs' := hk
        rw [hl] at hk'
        cases hk'
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        have hl' : (resOf (stepBits C.v B [] st) || exc.contains b) = true := hl
        rw [hst, hpP, ← hcb, leaf_tau hwf hw2] at hl'
        exact Or.inr (Or.inr hl')
  | cons ij rest ih =>
    obtain ⟨i, j⟩ := ij
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    have hpP : p < C.P := by omega
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    have hpl : p < C.pairs.length := by rw [hwf.plen]; exact hpP
    have hdg := drop_getD (0, 0) C.pairs p hpl
    rw [hdrop] at hdg
    injection hdg with hg1 hg2
    have hpair : C.pairs.getD p (0, 0) = (i, j) := hg1.symm
    have hdrop' : C.pairs.drop (p + 1) = rest := hg2.symm
    obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
    have hv16 := hwf.vlt
    have hi16 : i < 16 := by omega
    have hj16 : j < 16 := by omega
    rw [show fpL C.v ((i, j) :: rest) = enc C.v i j :: fpL C.v rest from rfl, visitG_cons] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · obtain ⟨c1, h0, h1⟩ := kids_some hk
      rw [enc_i C.v i j hi16, enc_j C.v i j hi16 hj16] at h0 h1
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      have hfd : (fpL C.v C.pairs).drop (p - 0) = enc C.v i j :: fpL C.v rest := by
        rw [Nat.sub_zero, fpL_drop, hdrop]
        rfl
      have hst0 : stepE C.v B (2 * b) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b) (fpL C.v C.pairs) 0 St.start := by
        have := stW_succ C.v B p b 0 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd
        simp only [Nat.add_zero] at this
        rw [hst, this]
      have hst1 : stepE C.v B (2 * b + 1) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b + 1) (fpL C.v C.pairs) 0 St.start := by
        rw [hst, stW_succ C.v B p b 1 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd]
      rcases hd with hd | hd
      · cases hdl : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_non hwf hpP hpair hL hdl
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdl] at h0
          have h0' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b) hr
              (lr - (1 <<< (4 * i) + 1 <<< (4 * j)))
              (stepE C.v B (2 * b) (enc C.v i j) st) certs1 = some c1 := h0
          exact ih (p + 1) (2 * b) _ _ _ certs1 c1 h0' hdrop' hlen'
            (roomH_non hwf hpP hpair hH) (roomL_non hwf hpP hpair hL hdl) hst0 c hd
      · cases hdh : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_edge hwf hpP hpair hH hdh
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdh] at h1
          have h1' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b + 1)
              (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) lr
              (stepE C.v B (2 * b + 1) (enc C.v i j) st) c1 = some certs' := h1
          exact ih (p + 1) (2 * b + 1) _ _ _ c1 certs' h1' hdrop' hlen'
            (roomH_edge hwf hpP hpair hH hdh) (roomL_edge hwf hpP hpair hL) hst1 c hd

theorem getD_mem_or {l : List ℕ} {d : ℕ} : ∀ {k : ℕ}, l.getD k d ∈ l ∨ l.getD k d = d := by
  induction l with
  | nil => intro k; right; rfl
  | cons a l ih =>
    intro k
    cases k with
    | zero => left; exact List.mem_cons_self
    | succ k =>
      rw [List.getD_cons_succ]
      rcases ih (k := k) with h | h
      · left; exact List.mem_cons_of_mem _ h
      · right; exact h

theorem visitRoot_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} {p b : ℕ} {certs certs' : List ℕ} (hp : p ≤ C.P)
    (hv : visitRoot C B exc (fpL C.v C.pairs) p b certs = some certs') :
    ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro c hpre
  have hv' : (bif (List.range C.v).any (fun i => ovr C p b i) then some certs
      else visitG C B exc ((fpL C.v C.pairs).drop p) p b (packL (roomH C p b))
        (packL (roomL C p b)) (stW C.v B p b (fpL C.v C.pairs) 0 St.start) certs) =
      some certs' := hv
  cases ha : (List.range C.v).any (fun i => ovr C p b i) with
  | true =>
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp ha
    exact Or.inl ⟨k, over_bad hwf ⟨hp, hpre⟩ hk⟩
  | false =>
    rw [ha, fpL_drop] at hv'
    refine visitG_sound hwf hw2 (C.pairs.drop p) p b _ _ _ certs certs' hv' rfl ?_ ?_ ?_ rfl c hpre
    · rw [List.length_drop, hwf.plen]
      omega
    · refine ⟨fun k => C.degs.getD k 0 - ones p b (C.inc.getD k []), fun k => ?_, rfl,
        fun k _ => ?_⟩
      · have := h16 k
        show C.degs.getD k 0 - ones p b (C.inc.getD k []) < 16
        omega
      · show C.degs.getD k 0 ≤ C.degs.getD k 0 - ones p b (C.inc.getD k []) +
          ones p b (C.inc.getD k [])
        omega
    · have hv16 := hwf.vlt
      refine ⟨fun k => C.v - 1 - C.degs.getD k 0 -
        (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])), fun k => ?_, rfl, fun k _ => ?_⟩
      · show C.v - 1 - C.degs.getD k 0 -
          (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) < 16
        omega
      · have := ones_le_decd p b (C.inc.getD k [])
        show C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
          C.v - 1 - C.degs.getD k 0 - (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) +
            decd p (C.inc.getD k [])
        omega

def Cov (C : Cls) (B : ℕ) (exc : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ c, lo ≤ c → c < hi → Closed C B exc c

theorem runG_cov {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} : ∀ (roots certs : List ℕ) (nxt hi : ℕ),
      runG C B exc (fpL C.v C.pairs) roots certs nxt = hi → Cov C B exc nxt hi
  | [], certs, nxt, hi, h => by
    have h' : (bif certs.isEmpty then nxt else 0) = hi := h
    intro c h1 h2
    cases he : certs.isEmpty with
    | true =>
      rw [he] at h'
      have h3 : nxt = hi := h'
      omega
    | false =>
      rw [he] at h'
      have h3 : 0 = hi := h'
      omega
  | r :: rest, certs, nxt, hi, h => by
    have h' : (bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt then
        match visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
        | some c1 => runG C B exc (fpL C.v C.pairs) rest c1
            ((r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r))
        | none => 0
        else 0) = hi := h
    intro c h1 h2
    cases hg : (Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt) with
    | false =>
      rw [hg] at h'
      rw [← h'] at h2
      exact absurd h2 (by show ¬c < 0; omega)
    | true =>
      rw [hg] at h'
      simp only [cond_true] at h'
      rw [Bool.and_eq_true] at hg
      have hpP : Nat.log2 r ≤ C.P := Nat.le_of_ble_eq_true hg.1
      have hlo : (r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r) = nxt := Nat.eq_of_beq_eq_true hg.2
      cases hv : visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
      | none =>
        rw [hv] at h'
        rw [← h'] at h2
        exact absurd h2 (by show ¬c < 0; omega)
      | some c1 =>
        rw [hv] at h'
        simp only at h'
        by_cases hlt : c < (r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r)
        · refine visitRoot_sound hwf hw2 h16 hpP hv c ?_
          rw [Nat.shiftRight_eq_div_pow]
          rw [Nat.shiftLeft_eq] at hlo hlt
          exact Nat.div_eq_of_lt_le (by omega) hlt
        · exact runG_cov hwf hw2 h16 rest c1 _ hi h' c (not_lt.mp hlt) h2

theorem ckG_cov {C : Cls} (hwf : WF C) (hw2 : wf2 C = true) {B : ℕ} {exc : List ℕ}
    {lo hi : ℕ} {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) :
    Cov C B exc lo hi := by
  have h' : (bif C.degs.all (fun d => Nat.blt d 16) then
      runG C B exc (fpL C.v C.pairs) roots certs lo else 0) = hi := h
  cases ha : C.degs.all (fun d => Nat.blt d 16) with
  | false =>
    rw [ha] at h'
    intro c _ h2
    rw [← h'] at h2
    exact absurd h2 (by show ¬c < 0; omega)
  | true =>
    rw [ha] at h'
    have h16 : ∀ k, C.degs.getD k 0 < 16 := by
      intro k
      rcases getD_mem_or (l := C.degs) (d := 0) (k := k) with hm | hm
      · exact lt_of_blt (List.all_eq_true.mp ha _ hm)
      · rw [hm]; norm_num
    exact runG_cov hwf (WF2.of_wf2 hw2) h16 roots certs lo hi h'

theorem Cov.trans {C : Cls} {B : ℕ} {exc : List ℕ} {a b c : ℕ} (h1 : Cov C B exc a b)
    (h2 : Cov C B exc b c) : Cov C B exc a c := by
  intro x hx1 hx2
  by_cases h : x < b
  · exact h1 x hx1 h
  · exact h2 x (not_lt.mp h) hx2

theorem Cov.closed {C : Cls} {B : ℕ} {exc : List ℕ} (h : Cov C B exc 0 (2 ^ C.P)) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c :=
  fun c hc => h c (Nat.zero_le c) hc

theorem cv {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi top : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) (h2 : Cov C B exc hi top) :
    Cov C B exc lo top := by
  rw [Bool.and_eq_true] at hw
  exact (ckG_cov (WF.of_wf hw.1) hw.2 h).trans h2

theorem ce {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) : Cov C B exc lo hi := by
  rw [Bool.and_eq_true] at hw
  exact ckG_cov (WF.of_wf hw.1) hw.2 h

theorem wf_left {C : Cls} (hw : (wf C && wf2 C) = true) : wf C = true := by
  rw [Bool.and_eq_true] at hw
  exact hw.1

end A340708F.Enum

namespace A340708F

open Finset

def DENH (L : List (ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → s ∈ A → t ∈ A → s ≠ t → (∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ 0 < w x y) a b) → (∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A, (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)) → ∀ p ∈ (L : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → r.den ≤ p.2

theorem denh_nil : DENH [] := by
  intro V _ _ w A s t r hw hs hsA htA hst hc hr p hp hd
  exact absurd hp List.not_mem_nil

theorem denh_cons {d : List ℕ} {T n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ),
      Symm w → Simple w A → degs w A = (d : Multiset ℕ) → s ∈ A → t ∈ A → s ≠ t → Conn w A →
      IsRes w A s t r → r.den ≤ T)
    (hn : Nat.digits 10 n = d) (ht : DENH l) : DENH ((n, T) :: l) := by
  intro V _ _ w A s t r hw hs hsA htA hst hc hr p hp hd
  rcases List.mem_cons.mp hp with rfl | hp
  · subst hn
    exact h V w A s t r hw hs hd hsA htA hst hc hr
  · exact ht V w A s t r hw hs hsA htA hst hc hr p hp hd

theorem DENH.get {L : List (ℕ × ℕ)} (h : DENH L) {V : Type} [Fintype V] [DecidableEq V]
    {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w) (hs : Simple w A) (hsA : s ∈ A)
    (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) {d : List ℕ} {n T : ℕ}
    (hmem : (n, T) ∈ L) (hn : Nat.digits 10 n = d) (hd : degs w A = (d : Multiset ℕ)) :
    r.den ≤ T := by
  subst hn
  exact h V w A s t r hw hs hsA htA hst hc hr (n, T) hmem hd

end A340708F

namespace A340708F
open Finset
namespace Enum

-- Two exceptional classes, with their voltage certificates.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1cd6c54925c4aebf36d094ff4adbc1126f1ddcb/proofs/oeis-a340708.R2.H3.lean#L3923-L4206 (via LTS Wiki)

namespace D4x10
def cls : Cls := mkCls 10 [4,4,4,4,4,4,4,4,4,4]
def bound : Nat := 39917
def exc : List Nat := [1034927321856,1037023770624]
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,526,8432] (unpack20 94 0x62a34c54c047eae8c08fd41463202e62bb91a2716240b81908664033980ee54d0f7e3467c0f7e626d87bf11dfc5ce9e61706656d514d038b06d03c058102d0383ca5e78979f4c00423c06420006f03398a8db7522c03b84f5980772b2f2f9c03b8d418e4d02e073f205f42067301dca88dd30000de0679c1bc) = 1035087118336 := by decide +kernel
def c1 : K 1035087118336 [8433] (unpack20 172 0x37819e1e00ba8170205421d951a4ea8d12f22ca75a775e1a25e5d7370dd4daa7153cc2a43d19462f979464df1f772f7ad1ecefeb2efe368bd5c61e51d158171752b2e5cfd70cf93ac81782a103b95872df89d8da2ff171779161b3b56d1a4e2df996bc5d8756d0761e5eecdd2f22cc6d15da1f19e59f967178cf3b7cc1a20798b3f4ee3b1681c3ba681c40f32652f76760b9de848546c3a8760fcbc3a301e8d5d1933bf676ccee7c3c081508760773758776b768bb56ec6938afe6ec69b5b7d6ec079d7cbba6d376dcddb75dedb8bb6e5dcca5e2a9e6ec54e2e52f2efea7eee9dd976a12aadaad61d9bacd62dac5ac9d43b1af4207777521060861dc36db4316bdc8b043b6f7fbb3b66d1039002e209c4303201c3b065) = 1039382085632 := by decide +kernel
def c2 : K 1039382085632 [4217,2109,1055,33,17,9,5,3] (unpack20 180 0x5809c00e142b08c02e04017c08e1990027c06e24000fe08706e5a904e007900e142c942300b813151a6121f0a164a19900ce603b9530c9c0613a3e3a3f5b241e4cb8f13a3e2e3cd4c3e34d4a7e33079b60de3f5719f8747986874787479859173590e8f30d067478d46f1f882702054261a3271938ca7f4a7e3b3f3b7e2edf8ecfabebe4ddbf1d9f20b905c47fc5a4f1a3f20bcba7e0ddbfa0bac1738e65ff164f3c63b3e41738fea7f8d78e243ce398cbd5938f1d05c60bae58b279cb1d9f11ef32fea7f2c1e5e9abe0f2c593997b97305e64e417d82f3e9e4df3fa0b905c4139382e6e31f263905e04f11fe0c720ba82706c9ca3d863c5b2728c82e305e04e0d93ac31e32786c9e60b882782a1993cb611de040801c4039864e174a0) = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (ce w c2)))
def e1 : tauLe cls 40960 1037023770624 = true := by decide +kernel
def q1 : List (Nat × Nat × List Nat) := [(40500,15,[21600,0,10800,10800,10800,8100,13500,10800,10800,10800]),(40500,15,[21600,10800,0,10800,10800,8100,10800,13500,10800,10800]),(40500,15,[21600,10800,10800,0,10800,8100,10800,10800,13500,10800]),(40500,15,[21600,10800,10800,10800,0,8100,10800,10800,10800,13500]),(40500,12,[23625,10125,10125,10125,10125,0,13500,13500,13500,13500]),(40500,20,[18225,10125,7425,7425,7425,8100,0,10800,10800,10800]),(40500,20,[18225,7425,10125,7425,7425,8100,10800,0,10800,10800]),(40500,20,[18225,7425,7425,10125,7425,8100,10800,10800,0,10800]),(40500,20,[18225,7425,7425,7425,10125,8100,10800,10800,10800,0]),(40500,15,[10800,21600,0,10800,10800,10800,8100,13500,10800,10800]),(40500,15,[10800,21600,10800,0,10800,10800,8100,10800,13500,10800]),(40500,15,[10800,21600,10800,10800,0,10800,8100,10800,10800,13500]),(40500,20,[10125,18225,7425,7425,7425,0,8100,10800,10800,10800]),(40500,12,[10125,23625,10125,10125,10125,13500,0,13500,13500,13500]),(40500,20,[7425,18225,10125,7425,7425,10800,8100,0,10800,10800]),(40500,20,[7425,18225,7425,10125,7425,10800,8100,10800,0,10800]),(40500,20,[7425,18225,7425,7425,10125,10800,8100,10800,10800,0]),(40500,15,[10800,10800,21600,0,10800,10800,10800,8100,13500,10800]),(40500,15,[10800,10800,21600,10800,0,10800,10800,8100,10800,13500]),(40500,20,[10125,7425,18225,7425,7425,0,10800,8100,10800,10800]),(40500,20,[7425,10125,18225,7425,7425,10800,0,8100,10800,10800]),(40500,12,[10125,10125,23625,10125,10125,13500,13500,0,13500,13500]),(40500,20,[7425,7425,18225,10125,7425,10800,10800,8100,0,10800]),(40500,20,[7425,7425,18225,7425,10125,10800,10800,8100,10800,0]),(40500,15,[10800,10800,10800,21600,0,10800,10800,10800,8100,13500]),(40500,20,[10125,7425,7425,18225,7425,0,10800,10800,8100,10800]),(40500,20,[7425,10125,7425,18225,7425,10800,0,10800,8100,10800]),(40500,20,[7425,7425,10125,18225,7425,10800,10800,0,8100,10800]),(40500,12,[10125,10125,10125,23625,10125,13500,13500,13500,0,13500]),(40500,20,[7425,7425,7425,18225,10125,10800,10800,10800,8100,0]),(40500,20,[10125,7425,7425,7425,18225,0,10800,10800,10800,8100]),(40500,20,[7425,10125,7425,7425,18225,10800,0,10800,10800,8100]),(40500,20,[7425,7425,10125,7425,18225,10800,10800,0,10800,8100]),(40500,20,[7425,7425,7425,10125,18225,10800,10800,10800,0,8100]),(40500,12,[10125,10125,10125,10125,23625,13500,13500,13500,13500,0]),(40500,15,[8100,13500,10800,10800,10800,21600,0,10800,10800,10800]),(40500,15,[8100,10800,13500,10800,10800,21600,10800,0,10800,10800]),(40500,15,[8100,10800,10800,13500,10800,21600,10800,10800,0,10800]),(40500,15,[8100,10800,10800,10800,13500,21600,10800,10800,10800,0]),(40500,15,[10800,8100,13500,10800,10800,10800,21600,0,10800,10800]),(40500,15,[10800,8100,10800,13500,10800,10800,21600,10800,0,10800]),(40500,15,[10800,8100,10800,10800,13500,10800,21600,10800,10800,0]),(40500,15,[10800,10800,8100,13500,10800,10800,10800,21600,0,10800]),(40500,15,[10800,10800,8100,10800,13500,10800,10800,21600,10800,0]),(40500,15,[10800,10800,10800,8100,13500,10800,10800,10800,21600,0])]
def p1 : excOK cls 39918 1037023770624 q1 = true := by decide +kernel
def e0 : tauLe cls 40960 1034927321856 = true := by decide +kernel
def q0 : List (Nat × Nat × List Nat) := [(40960,2,[20480,0,10240,10240,10240,10240,10240,10240,10240,10240]),(40960,20,[22528,12288,0,10240,9216,9216,13312,13312,11264,11264]),(40960,20,[22528,12288,10240,0,9216,9216,13312,13312,11264,11264]),(40960,20,[22528,12288,9216,9216,0,10240,11264,11264,13312,13312]),(40960,20,[22528,12288,9216,9216,10240,0,11264,11264,13312,13312]),(40960,20,[18432,8192,9216,9216,7168,7168,0,10240,11264,11264]),(40960,20,[18432,8192,9216,9216,7168,7168,10240,0,11264,11264]),(40960,20,[18432,8192,7168,7168,9216,9216,11264,11264,0,10240]),(40960,20,[18432,8192,7168,7168,9216,9216,11264,11264,10240,0]),(40960,20,[12288,22528,0,10240,9216,9216,13312,13312,11264,11264]),(40960,20,[12288,22528,10240,0,9216,9216,13312,13312,11264,11264]),(40960,20,[12288,22528,9216,9216,0,10240,11264,11264,13312,13312]),(40960,20,[12288,22528,9216,9216,10240,0,11264,11264,13312,13312]),(40960,20,[8192,18432,9216,9216,7168,7168,0,10240,11264,11264]),(40960,20,[8192,18432,9216,9216,7168,7168,10240,0,11264,11264]),(40960,20,[8192,18432,7168,7168,9216,9216,11264,11264,0,10240]),(40960,20,[8192,18432,7168,7168,9216,9216,11264,11264,10240,0]),(40960,2,[10240,10240,20480,0,10240,10240,10240,10240,10240,10240]),(40960,20,[9216,9216,18432,8192,0,10240,7168,7168,11264,11264]),(40960,20,[9216,9216,18432,8192,10240,0,7168,7168,11264,11264]),(40960,20,[9216,9216,22528,12288,11264,11264,0,10240,13312,13312]),(40960,20,[9216,9216,22528,12288,11264,11264,10240,0,13312,13312]),(40960,20,[7168,7168,18432,8192,11264,11264,9216,9216,0,10240]),(40960,20,[7168,7168,18432,8192,11264,11264,9216,9216,10240,0]),(40960,20,[9216,9216,8192,18432,0,10240,7168,7168,11264,11264]),(40960,20,[9216,9216,8192,18432,10240,0,7168,7168,11264,11264]),(40960,20,[9216,9216,12288,22528,11264,11264,0,10240,13312,13312]),(40960,20,[9216,9216,12288,22528,11264,11264,10240,0,13312,13312]),(40960,20,[7168,7168,8192,18432,11264,11264,9216,9216,0,10240]),(40960,20,[7168,7168,8192,18432,11264,11264,9216,9216,10240,0]),(40960,2,[10240,10240,10240,10240,20480,0,10240,10240,10240,10240]),(40960,20,[7168,7168,11264,11264,18432,8192,0,10240,9216,9216]),(40960,20,[7168,7168,11264,11264,18432,8192,10240,0,9216,9216]),(40960,20,[9216,9216,11264,11264,22528,12288,13312,13312,0,10240]),(40960,20,[9216,9216,11264,11264,22528,12288,13312,13312,10240,0]),(40960,20,[7168,7168,11264,11264,8192,18432,0,10240,9216,9216]),(40960,20,[7168,7168,11264,11264,8192,18432,10240,0,9216,9216]),(40960,20,[9216,9216,11264,11264,12288,22528,13312,13312,0,10240]),(40960,20,[9216,9216,11264,11264,12288,22528,13312,13312,10240,0]),(40960,2,[10240,10240,10240,10240,10240,10240,20480,0,10240,10240]),(40960,20,[11264,11264,9216,9216,13312,13312,22528,12288,0,10240]),(40960,20,[11264,11264,9216,9216,13312,13312,22528,12288,10240,0]),(40960,20,[11264,11264,9216,9216,13312,13312,12288,22528,0,10240]),(40960,20,[11264,11264,9216,9216,13312,13312,12288,22528,10240,0]),(40960,2,[10240,10240,10240,10240,10240,10240,10240,10240,20480,0])]
def p0 : excOK cls 39918 1034927321856 q0 = true := by decide +kernel
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 40960 39918 c :=
  excs_cons ⟨e0, q0, p0⟩ (excs_cons ⟨e1, q1, p1⟩ (excs_nil))
theorem den {V : Type*} [Fintype V] [DecidableEq V] {w' : V → V → ℕ} {A : Finset V} {s t : V}
    {r : ℚ} (hw : Symm w') (hs : Simple w' A) (hd : degs w' A = (cls.degs : Multiset ℕ))
    (hsA : s ∈ A) (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w' A) (hr : IsRes w' A s t r) :
    r.den ≤ 39918 :=
  class_den (wf_left w) closed exc_ok (by decide) hw hs hd hsA htA hst hc hr
end D4x10

namespace D3x4_4x7
def cls : Cls := mkCls 11 [3,3,3,3,4,4,4,4,4,4,4]
def bound : Nat := 39917
def exc : List Nat := [247059849714336,248020042372256]
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,131968,263938,527878,16892128,67568516,135137034,540548140] (unpack20 124 0x412f1028c71808e242b88398e6088000c0058d621c400b620005c021cc000cc0000d608d398f00480731c0cc0010598e13cc700343318e6c639128c53000b1084d1880084ba31480023480f14ac80f820371201aae2a8c6db21685136836202beb6abdcf03621a469b60090ba8b00826d0020ad378c0571a002318d0362a1e) = 246774660857856 := by decide +kernel
def c1 : K 246774660857856 [540548141,270274071,33784259,16892130,135137048] (unpack20 120 0xfa9fc05746d5480d8571769530112e3ad4342d4846a1c400114bc40a2278c0a71208895a90b44d09548198143520433a120769522f1144552b88ae8884ebda168553426695c61ad685a12b5216b1ad6a9a14b42034f89ee9500f1571a695c61ad685a12b521699a5712685a902e89a16852d08037e2ae30d6b42d095a90b58d6b54d085744d0b42c69e742) = 246778351845376 := by decide +kernel
def c2 : K 246778351845376 [540548196,1081096394] (unpack20 80 0x6bb88fabc47188f4477711ddc4715e2381afc4703af88fae23d388e4479711c1c3e2386f11c684ea7ed4c5a98a9d35314c2753553a6d16a66db298b5315306d968a653b49b4db69b45376d000408e71c0a0cd39c71716021c02e1de8671c000600a31e1a1f9e686da6d2f8dd8b0004736800080d0fcf378081) = 246778452508672 := by decide +kernel
def c3 : K 246778452508672 [1081096395,540548198] (unpack20 35 0x3ea7c436f6f857c4f7bc13e318ed06d1789b4c0bb5676e36fb6fb682ed040f68369bc619da8da2bb59e39da23b457c629da4db6da6) = 246778553171968 := by decide +kernel
def c4 : K 246778553171968 [2162192796] (unpack20 141 0x236adf7028378beeb7dcbee37de8bfa9fbee37dc1ac63beeb7dc6fb8c5fd4fdf71bef0e635df79bef4efbedf7fa9fbee37dfea7efbcdf7910f2df7317de6fb97dd6fb81413db96fb98bef37dcbef37dcbeeb7dd18dcb7de708f7dd6fb800cc13c0efbc00cc13dcefba3c0508f5bbef37dc8ba2c00762ddf7277de6fbac5adf7018e25805f2ae702834b6cb9c9ae73735e5cf2e726b9c62e5cf2e718bfa9f5ce2b9fea7d73cb9e1a01b772ae730d1738b9e5738b9e5ce051ad56d0679e5cf6d738e55cf004833368b9c9ae715ce3562e5ce000866d) = 246778569949184 := by decide +kernel
def c5 : K 246778569949184 [2162192797,1081096399,67568525,33784263] (unpack20 58 0x69137368144eeda679e19e74dcf3883639b5376c805af6c15816d45da4db20576d368eeda6d26d05db2da050077ed1a939e780200bb40a167698ed0420009ed91edbeda13b4001123b640ced36db6d) = 246780230893568 := by decide +kernel
def c6 : K 246780230893568 [4223033,2111517,16892144,135137160] (unpack20 188 0xae344801b46a1c40010ae24f7bc8f01419978938b018e25877adc4000600a39e3000208895a652902823295010246a40888000c0058d6088914800ac0853004816a0405810000d608946214c01201b100105a327848a400d00dca97806e2400dc3465c98691e6da6d41cfdf36d479634677ee2db3902bd368ed713795c43789ef1220f6f7599edf3c34884ed32e4c05736d87101e34e26f8fdf1a3cb27187b7391aae20da6f180ae93b4d6469edc1b1015e1b4c0fdbc3880f157127bde878ca86ab8e368d22a80ae4bb4081908362) = 246808416616448 := by decide +kernel
def c7 : K 246808416616448 [540548644] (unpack20 132 0xd49cf3c01005da050b3b4c768210004f6c8f6df6d09da000891db206769b686ed00010d6d06302da4c7b694ed000438f49d19fbe050abd278fdf001b704cfdf018e2587749edd2700018028c749d5b419e7f631c58c78024031c6768d0796000805da00020ad4631c68a400101c714ca40a038e256a42d4a60ac091a9020671c0006008c00e068a64c0120db642d0a41084b6500008536c1) = 246808483725312 := by decide +kernel
def c8 : K 246808483725312 [540548645,270274323,67568581,33784291] (unpack20 68 0x1a444811b4c7423a79d095a96b413a110e8e74ab9b51a7716a5b652a9b44289b69b554369340daada6db293b69342b1b65b75a86ada13b525684ed0967698ed41da53b408fda63b55b59b4db642d0a968a58da2) = 246810295664640 := by decide +kernel
def c9 : K 246810295664640 [8446073,4223037,2111519,263940,527882] (unpack20 166 0x2400da34ab9c0a0c348d36aae71b31fe03923f2b9e5ce6dbb172b9c6fd4fae7973fd4fae755cf200ae0da3a5c55739b626d03f55ce2b9e5c557391b29e706b9d1ae71a451b663fc71b3ef0d739b69bc050602b9b6ab8ec4da07e0d739ef1d89b9ae03cd787164e2a79c1ae755cf2069106ddd616d3015c87680c348aa9a3688e377ab53f6d1b29aa98aed1a2a6a3b40ae8da6d4f9c554db788a62a78e2aa633c4975314c0ae6db0e203c6978b6f11aae36da05709da05735da348aa9815fdb40ae37da9ca634884ed0283015cdb61c4078d389b9afee6ba38b2718679e40d57106d378c05739da0571a1bc40a0c05775da07426) = 247046518865920 := by decide +kernel
def c10 : K 247046518865920 [8446128,67569032,135138066] (unpack20 175 0x89d0eb9d064f6719c193d523eaa4440e875f7a8ea38b52041d73a1d705e53e394e08403ae23f457ec80eb9da338a3675cdf64800203ae74d9d790b42a4eb8a58ceb8901d0eba3eaa37d5433f451da33bb4cd33ea3ebb42ba14340d6b50d6b42d095a90b4ad53ed342148faed04fdd7d15fa2fa73f450beabe875d5f55533ae2d1b3af21685033af275c41d797d2675c3ae0fa1d787d1075cebb3af0042d9d707310804e75dd8008b675f980021275c02c6310ceb800229f694e08331bd00246f40002887d0eb9d0e3875c56f640838e1d79ecb01d703a01ce85) = 247051619139584 := by decide +kernel
def c11 : K 247051619139584 [270276134] (unpack20 67 0x744347d871229bf4e88f167d3a067f135fa2fa8fa4447ec3ec3ebcfd87115fa2fa9bf45f59f4eab8934336876ba19b4329d0f774386864d0ce9b4314c54c9f4e8862a674174300041d10e1c6df45dd8146bebb4387100041d14397d3a21c1) = 247051753357312 := by decide +kernel
def c12 : K 247051753357312 [270276135,135138068,540552276,2162209108] (unpack20 130 0xf9e9c4736f9cdbe75ddf3937ce3e7b711c1be735df3e37ce3e714ddbe700040efadc104dc42d8dd6f2247d6e0507beb787adc00102f5b8310f5b8f9c86f0df3cb86e6470791c00916e1b800080f9c86e6df38f9c08874fa287ae20506d0d5c4478eb8cbbb028dde2bb9c3f2089343d4346861ba1a30ed0cb74387100042b89343f6868d0c0a04365e24eec06389629a1913a219d2777b766eed5dd83e81403ebb4336874a70230749a1934300041d36862fa74bbaec0090afa0) = 247052239896576 := by decide +kernel
def c13 : K 247052239896576 [4324418218] (unpack20 26 0x87f9f57fcecff3b3fcf0ff3bbfce2bfe70b0ffceaff3f3fcf4ff39f9fea7ff3d3fce0e1ff9ca7fceaedb98f6dc5db7576dcb6eeedbd6dd5db7038fb6ff3db7) = 247052248285184 := by decide +kernel
def c14 : K 247052248285184 [4324418219] [] = 247052256673792 := by decide +kernel
def c15 : K 247052256673792 [1081104555,540552278] (unpack20 16 0xfa9f0153ef9e677ce6df38b7ce4df38d9fbe736f9cdbe75ddf3a37ce2bbe7a1df3e6ef9f577ce3e7) = 247052357337088 := by decide +kernel
def c16 : K 247052357337088 [8648836464] (unpack20 35 0x37cecdf39b7ce05073be7dc8e6f23cbc8e6f23817706f239cf91c77c8f0460dbe7b6f9c177ce051af9e9be73791c97c8f00485ddf3991c5e4700218) = 247052361531392 := by decide +kernel
def c17 : K 247052361531392 [8648836465,4324418233] (unpack20 36 0x9ddf383971091c08fdc02b780009f88014f8ddc0001bc006f8000e710054e00b38042371029c38e00099c00c706b8) = 247052374114304 := by decide +kernel
def c18 : K 247052374114304 [34595345872] (unpack20 20 0x75c400bb80012f8043d710006f0021e0007dc02771ab8) = 247052375162880 := by decide +kernel
def c19 : K 247052375162880 [34595345873,17297672937,8648836469,4324418235,1081104559,67569035,33784518,540552304] (unpack20 22 0x13ede04081fa9fe911ddf38001bc40107c08023f009be000bbe2002de01fbc000b3c01ff8) = 247054102167552 := by decide +kernel
def c20 : K 247054102167552 [1081104610,4324418444] (unpack20 48 0x11f7de7d21fafbf497e88f7f477e88fd29fa53f417ea6fd49faafa03f4d7e86fd043fedefd21fa63f45f4007fa2bf5df50789d23ed4c575394c375347d5532233f454ceab8b35387d14fdc4ed4f114c53) = 247054144110592 := by decide +kernel
def c21 : K 247054144110592 [4324418445,2162209223,540552306] (unpack20 27 0x7d4f857db711de3ae2133f1026f88cf119e30e283c5b788137c4378c38bcf1b7179e32e203c4c78e4f197125e2f3c5b78b8f1) = 247054236385280 := by decide +kernel
def c22 : K 247054236385280 [4324418456] (unpack20 52 0x89db729e9ca749e53c0444fdd7d1103dfa23f6420fd41fa0bf40a016ffb329c1ca700167890bbf79f41f507e80020a7e82f29f1ca7043d7101023f457edb093f59f40026057e81468fd) = 247054244773888 := by decide +kernel
def c23 : K 247054244773888 [4324418457,2162209229] (unpack20 46 0x3ec388118a71808009f8f33ef039f7c6097881402e7c64005fc5d857111e3ae2e3c79c4278800205789ae7dc0a2078c19887141e2b3c6420f105316e283c51c6430f1) = 247054269939712 := by decide +kernel
def c24 : K 247054269939712 [1081104615,135138077,67569039,8446130,135138096,270276194,1081104780] (unpack20 64 0x7d4fe4ed1a78fc78befe040fd4fa5e8af18082203f759f787d902fb2e246df69f437e8141d087f8a0e89fe394e739f7900fbce34e244c7e9d0de27577886fd00041d5de253ca781310e274678c8c717dfac3f40a11f61c5078acf111e23bca7) = 247059839975424 := by decide +kernel
def c25 : K 247059839975424 [4324419124] (unpack20 113 0x73f67ee2fdf1f67efcfb2fde27eebe98fd3a1bbf71fbabf701efe80ebb78177bf709d76f97ee53f45f6df61bf71fb8fdc5fb96fd9fba0efde7eecdfbef65fb84fd31fa2fa3f717ee23f4e7e93e8fdd5fbaefd5ed69cf2e2fcb8bf2f6472761f971cee4e9e5d7cb8bf2e79717e5ced1af9e5c7cb9e5d1f971f2e74df9732b95e8f9727e5cf2e3e5cf2eefcb9e5e5f973cbd3f2e4fcbcf9797e5c7cb83b4f5a757e5ccd3cdd17e5cc991c8bed3f2e4ed399b22f3bd37e5c9f9707d19fcb83e99333927d) = 247059848364032 := by decide +kernel
def c26 : K 247059848364032 [34595353000] [] = 247059849412608 := by decide +kernel
def c27 : K 247059849412608 [138381412004] [] = 247059849674752 := by decide +kernel
def c28 : K 247059849674752 [138381412005] [] = 247059849936896 := by decide +kernel
def c29 : K 247059849936896 [69190706003,17297676501,8648838251,2162209563] (unpack20 1 0x747fd) = 247059873529856 := by decide +kernel
def c30 : K 247059873529856 [540552391,67569049] (unpack20 65 0x1135fa1ba31d36e8e84f19d54f550efd5ec38cea89f59a100fde7d87db7da7d47d006fe8cfd137fef3e82fd15fa0fbee33aa47d5463f4428df68ce221d434afa0face33aab7d76842b9f6633895a97dd6a1ab684ed495a16b42) = 247060477509632 := by decide +kernel
def c31 : K 247060477509632 [270276200,1081104804,2162209610,34595353776] (unpack20 74 0x2d3fd4fda7ad38da777121ed3a3b4f5a75b4ebbc4a7b4f5a72769e1c75c4678cda705ef8969ddda787101e34bc69c4dda705ed3c38a0f159e223c427b4f46de67ea7f21dde437221dde46d9dde0e1bf38aa2243c37111f70de86f0ceef8eef21e1ba386e9b9dde4bc37070dc6788cf187141e2dbc51c3754446786e2886eae2cd6b86f3f3f04081) = 247060663107584 := by decide +kernel
def c32 : K 247060663107584 [34595353777,17297676889,8648838445,4324419223,1081104806] (unpack20 36 0x3ea7d2da7771ad383b4e2bc6b4e369ef78c3b4e8ed3fb8cb8e8f12d3fd4fda79b4e109f13769d075dbedda7db4e10ff141d76fa1ed3f3b4e8e21bc79c69c5b78ab886f13de2bbc65da7) = 247060712390656 := by decide +kernel
def c33 : K 247060712390656 [34595353824] (unpack20 97 0xbb39101fb384f1dece4475bc9f6723bd9c75be7b3dd9c75bd7b3dd9d1bade4475bc07ecf767230fb3fb891bb3eeec87d3ece0fb38b77beeceed90fdece0fb39377bc1f6757d9f7b3b3ecf0fb3b8fd9cd7ece83f677de23ade03f67bb38eb7c3ece03bbdf767005f75bc978ab8dd9f9c69c4896fd9db7891decf2d2ae94742153d9d7b3ca53d9c1f6701d434a3a27d9cdae7154dbc442b1c550cf139d2b8bb4a857888502f1540e21ba) = 247060713439232 := by decide +kernel
def c34 : K 247060713439232 [34595353825,17297676913,8648838457,4324419229,2162209615,135138101,67569051,16892263,2111533,33784544,135138180] (unpack20 190 0x9003ef38aa2263f4428e8cf18699f4ecb8eb50d5b4276a4ad095a57dc684291f444447e9cfd27d17d75fa2142fb0fa247d871000452f102889e3029c4891e2031c16e2dc40006008c02e0888fd000400fda538214c0beef40091bd0000a21f45200083a444ad089f8b52982b0215bd90207100040be8312fa7488914800ac0853004816a040581000015c0914800237a2adf5662f0206422407489d9ddf679ecea8ece45df675444ece7679ece76747d9c093f7b39d9c87ece767233d9d56f675444ece76721fb3d389d9cecf3d9d51d9e1f6754767d7d9d51d9c67ece2) = 247082220781568 := by decide +kernel
def c35 : K 247082220781568 [1081105448] (unpack20 134 0x40a64c01014ca40a24cd2a81b1295010256a42d13520400400056004c7302900041adc4ad0bb7aa042025685dbc5a94c15810add6f2040f5b800205eb70621eb7148002086e2568b4f2ad3cc8f8a4101625000050ee1b8002038e256994a40a038f295010246a40838e000300163180004095a64c980244a5405810018c41) = 247082254336000 := by decide +kernel
def c36 : K 247082254336000 [2162210898] (unpack20 73 0xb5c401438026e200b8850e187000dc02a703b800200000e004c3ce00039c40153802ce0108dc40a70e38002670031c16e00006300003004616700050e20091c0214b8000570000358) = 247082271113216 := by decide +kernel
def c37 : K 247082271113216 [2162210899,1081105450,34595374432] (unpack20 38 0x256a42d1342a6ada001d71002ee0004be010f5c4001bc00878001f7009dc000f800014c001ec005704b8) = 247082322493440 := by decide +kernel
def c38 : K 247082322493440 [34595374433,17297687217,8648843609,4324421805,2162210903,270276363,67569091,33784546] (unpack20 62 0x1f53fd222518969574a3a16b52d680750d3ce8c7423a79d095a96b413a110e8e740ba35d3b42b6a443a118e9dab68874256a413a2689a39d1b403a168403a923423ad6a1ab684ed495a13b42) = 247084099829760 := by decide +kernel
def c39 : K 247084099829760 [540552752] (unpack20 87 0x1d00040af135cfb81440f183310e283c5678c841e20a62dc5078a38c855e244001043c4003805c63880020a7e82f29f1ca7043d7101023f457edb093f59f40026057e8147afd00014c0002027ea31afa010748c954040a3aae2cd1bec811100827da600c1) = 247084166938624 := by decide +kernel
def c40 : K 247084166938624 [540552753,270276377,135138189,67569095,135138192] (unpack20 56 0x2402faa88dbecb093d9f451d971668e90f13a8e32d2ae94742d6a5ad00ea1a51d03ef38aa2263f4428e8cf186a1f458e2fbf587e80fd47d87141e2b3c5e788a3aae2cd1be9115afa2) = 247085442007040 := by decide +kernel
def c41 : K 247085442007040 [540552772] (unpack20 77 0x97d0014710022e00f38040e71055c03078000053c0007bc0067800014c001ec035865c4338e00083a7b9c78331bd901c711fa73f49f40a157ed338e000817d0639f51f400101bf49ca70405811fa73f41f40091afa0001443e81) = 247085509115904 := by decide +kernel
def c42 : K 247085509115904 [4324422184,34595377480] (unpack20 58 0x12fd588fafa63f488e311c37e90f11e1c4767d3a09bf11d5f71c472238c4747d22384fd31fa2fbbd11fa73f49f45f5d7e911c6238beabe83eb3b6eaa76faed4c53153e7d9b6e29ab5397dd6a70d4eda98a6ed4e5356a629d35314c47e9cfd27d27d67d) = 247085518553088 := by decide +kernel
def c43 : K 247085518553088 [69190754962,138381509926] [] = 247085519339520 := by decide +kernel
def c44 : K 247085519339520 [138381509927,17297688741,8648844371,2162211093,34595377504] (unpack20 15 0x12fa9bf417e88fd29fa8fbefa2bf45f767e88fd39fa4fa8fa767fd) = 247085543718912 := by decide +kernel
def c45 : K 247085543718912 [34595377505,17297688753,8648844377,4324422189,2162211095] (unpack20 23 0x1fbcfb0fb6fb4fa8fa00dfd19fa26ffde7d05fa2bf627eebe98fd2dfba3f55f4f7e94fdb7d51fa0a1fd) = 247085576224768 := by decide +kernel
def c46 : K 247085576224768 [270276387,67569097] (unpack20 63 0x22771ca7a729de794f01093f55f444077edbec8edfaafa73f41f4d7ec3e8140487f6653ab94e0058f120f7e80fd07de7db7da7d47d000444fdd729c0794e080097880805fa03f5d82dfba3f71f67a001316fadbf45f40a004ffa0) = 247086247313408 := by decide +kernel
def c47 : K 247086247313408 [540552784] (unpack20 64 0x2086ebbc4a7b4f02621c486e33c64638bef0dd8786e0508e1bc38a0f159e223c427b4e03c4001043749e3221c4d786e0008f7129cfb81400f184b16e36e32367881d887141e2b3c4f78c875e244001043c410c18e2081) = 247086314422272 := by decide +kernel
def c48 : K 247086314422272 [2162211140] (unpack20 43 0x154c978cb8aa984f147196a6aba9a8ea629eb5394f5a980ea70d4d575367196a62ba9ca6ed4c475357176a6aa62bc45315305e2aa60e213a98a602ff187141e2b3c5d78b8f157196a70d4c53) = 247086331199488 := by decide +kernel
def c49 : K 247086331199488 [2162211141] (unpack20 43 0x2bb6eb6dd978b3b6eb6de1c66dbcb8b3b6eae243c4b6e263f1076dd1c51db7e715b6edbc4b6ff53f6dd6dba38b3b6f36dc67892f6dcb6e11df187101e34bc6578c38a0f159e2f3c56dba38cdb757109edb8cf1) = 247086347976704 := by decide +kernel
def c50 : K 247086347976704 [34595378272,69190756546] (unpack20 29 0x283f14710de3ce34e2dbc55c43789ef1b5e3ce22bc45c4578eb89af12de210bf1871d7119e2023f1b71b71c5e30e283c5678bef1) = 247086349549568 := by decide +kernel
def c51 : K 247086349549568 [69190756547,17297689137,8648844569,4324422285,2162211143,540552786] (unpack20 16 0x40af125e32e333c4d78f38fb8893fc425fe24bc6dc79c69c5178b6f1) = 247086448640000 := by decide +kernel
def c52 : K 247086448640000 [34595378368] (unpack20 31 0x25c40011abc519f795cfb8140177c799f78131ce34e28bc5678c808bf881985710de27bc63788ef191ae26bc467892f1) = 247086449688576 := by decide +kernel
def c53 : K 247086449688576 [34595378369,17297689185,8648844593,4324422297,2162211149,1081105575,135138197,67569099,16892275,8446138] (unpack20 36 0xfa9f4efa6e20bc400c6b896f1171808019f882e7dd173ee8c238db8cb886f1005f88140757c5e73ef202b7e28c238cb894f17715712de243c407892f1) = 247093763506176 := by decide +kernel
def c54 : K 247093763506176 [270276448] (unpack20 48 0x7b8af75c5511c7d96127dbe9d35e21ba31d36e8e82f15447df444407ef3ec3edbed3ea3e8037f467e9d25e36e3ce34e28bc5b7883ef38aa2263f4428e8cf186b9f4081) = 247093897723904 := by decide +kernel
def c55 : K 247093897723904 [270276449,135138225,67569113,33784557,16892279,2111535,131971,65986,527896,4223176,16892708,67570836] (unpack20 82 0x7d4fe9fd4fbd8d34c285fa9fc0571a24023a5bc6c8e4898fd9caf75c407891c7da7de7d3b6e30e26572742ffe273aede0ed38ef69ddbf745dfbce4e82f13712203f51c4e80f13a7bc71f5dc4c991c9d61e263da7b239b713bae339236fb4fa8fa00dfd31fa74877ef6fa65720fbce34e28bc5678aef135ed3d9) = 248019865829376 := by decide +kernel
def c56 : K 248019865829376 [270283348,1081133396,4324533588] (unpack20 75 0xfa9fd336d76d613abdb36c84e6dbb84e3b63b66e1380ef278eff8eff9b793e1bbfef3925fef6e76c84e6d8ed9b76d9b600ffb66d8ed8087edabdbc7b603ffb6a3edced9cf09d9edb384ece13ced8c27a13bb84eee1384f09e84e309f9c27213d93269931cd3263909cd311e63a387ffde9931ce787fc98e69931ddc27d5e138c27a13bb84eee1396f09ed321381) = 248020041990144 := by decide +kernel
def c57 : K 248020041990144 [34596268712] (unpack20 35 0x1a669d3fef7f7e7c671dc63c6699a64bf1af1abd337c66f8d78d17d3f7fdce307c72ffbb8fc653ff7a7c66f8d77e35e334ce7d357a66f8c9f1a0fa793f1825fff7) = 248020043038720 := by decide +kernel
def c58 : K 248020043038720 [34596268713,17298134357,8649067179,2162266795,540566699,135141675,33785419,8446355,2111589,67570880,135141762] (unpack20 57 0xd698d309178182616b81d080d330db4c84e699a6699c7719bd317c623f1dc6bc769dfde1f18be311f8d47e3bfbaf1da66f4c5f18afc6a3e9da63c63a66ffb808fff79dffbcbfee7181f7f18077ff775ffbef19be3057fe3070ffee6f8d77e3) = 248043756584960 := by decide +kernel
def c59 : K 248043756584960 [2162268208] (unpack20 75 0x14f000cc5bd003304f7bc8f0141af88ba2c006dc138b018e258778000630000300518f2ba307b7ef0bd004830cf4645838b000402f4600020b47af13c4f0012c13d004801f11745800cc0000060de) = 248043773362176 := by decide +kernel
def c60 : K 248043773362176 [2162268209] (unpack20 79 0xeb88017700025f0087ae2000de0043c000fb804ee0007c0000a6000f6002b89dc001ec400738050e010001f1031c34e0008dc00070b3800016c0000c011801c189d71394fd7efac10500be27f7d60fac0011c00008189dde27) = 248043790139392 := by decide +kernel
def c61 : K 248043790139392 [1081134105,8649072848] (unpack20 49 0x578decdf13db867d0f4cf807c099f89ef791e31f73c007b1007b0051dbea71645c38b003e718e2c1c389609ef791e5df0000a6000a600a0f7c6) = 248043827888128 := by decide +kernel
def c62 : K 248043827888128 [8649072849] (unpack20 28 0x9ef780aff43c0f13dba5e15f3bd0be19f43d33ef783eff3bc5be21f1bc7be27bde47957caf2bca3e) = 248043832082432 := by decide +kernel
def c63 : K 248043832082432 [4324536425] (unpack20 42 0x77bde027fc1be5789edc43e27bde02bfd0f03c4f6e97857caf1bd9be27b763c347f89edc8f2ef847c2be278ded5f6bc4f23c8be27bde47897da3e) = 248043840471040 := by decide +kernel
def c64 : K 248043840471040 [34596291408,69192582818] [] = 248043842043904 := by decide +kernel
def c65 : K 248043842043904 [138385165638] [] = 248043842306048 := by decide +kernel
def c66 : K 248043842306048 [138385165639,17298145705,8649072853,4324536427,1081134107,540567054,34596291520] (unpack20 35 0x77b9e0031827887caf400cc2bdaf4bc050057fa1c5838b22e9c5800031e3dc58002bc4827b74bd0f02fbea7c178fe) = 248043958960128 := by decide +kernel
def c67 : K 248043958960128 [34596291521,17298145761,8649072881,4324536441,2162268221,1081134111,67570882] (unpack20 38 0xdb407c051c3e77176e2e8bc71693c5800d3c2b8b071703c5c012fc2304f5bc6279deddf13c00615e478c8f2af9de5611e323cf3e) = 248044561891328 := by decide +kernel
def c68 : K 248044561891328 [540567064] (unpack20 93 0xd3139b5b7df58dd8b00040d3139cf89d5e273735c9cd701f13c33cf211b75e07d60da6f43cc3b4000406989d9e75da6d6d0000710064e012b80400dfc40003c28e000012f0081c5ae00000ae000d6001380dc589fdb60082368af81b4de028a7a8b00881daec23c00431b40a21e0221) = 248044629000192 := by decide +kernel
def c69 : K 248044629000192 [8649073040] (unpack20 51 0x14da4f7bc057fa1e0789edd2f04f8db4de320ed06ddd6d693698576d368eeda6d26d05db2daeda073ed06ddd616d3536a36a368af81b4de878a76ab693def23c4be30ced36d96d) = 248044633194496 := by decide +kernel
def c70 : K 248044633194496 [8649073041,4324536521] (unpack20 35 0x56d07867c063fbde87817daf54fa1e19f13def015fe8781e27b74bd8f0c07e8789ea1f63c53e11f0af89e37b47c43e37867d5be) = 248044645777408 := by decide +kernel
def c71 : K 248044645777408 [34596292176,69192584354] (unpack20 28 0x86d21da2bb6db4176f368497b4576d368eeda6d26d05db2db4dbadaabb527698ed08ff6aced31da83b4d76fb6fb684ede6d) = 248044647350272 := by decide +kernel
def c72 : K 248044647350272 [69192584355,17298146089,8649073045,4324536523,1081134131] (unpack20 21 0xc253ede6db5dbeda73b45b4576c36beed66de6d25db4db0daada43b457690ed31da287ed) = 248044696109056 := by decide +kernel
def c73 : K 248044696109056 [270283533,135141767,67570884] (unpack20 88 0x6f4cdb475b68141b8768b9af03cd7f7160e2c9c5a0e79e0229b61b75b77769b6a38b1b45936b4ed46d912d1d4db696d302ed11da0500da4f5bc6279deddf13d611cf3ab6c9e71c439e7b7a00853693c2be36d3780a0c43b457690ed1a0e2c001009bed3735c079ae7bc5eb3cf206c3c0f036eeb0b6ee21da0) = 248045635633152 := by decide +kernel
def c74 : K 248045635633152 [540567080] (unpack20 91 0x1a64c734d0798fef1b9c60f8c0010229ff53e8a794f8dd78d5e3737c633f18141a673e9abd337c64f8d07d39073cc7578dcdcc73731f7798e000204c734f6798f69946080146ba355e8c10800efd1a8fb64c53a31083d1c8f747ee8c27a3e746081460960c7a3f60d3e7a66370420699cfa653e9c0463d349c23169d4e01034e5e9ae37a620c1) = 248045702742016 := by decide +kernel
def c75 : K 248045702742016 [8649073296] (unpack20 18 0x34c503f4c1e98efa68be990fa6abe988b7e9ae992fa6af4c13bf4cd339f4ca7d39df4cd306afd3) = 248045706936320 := by decide +kernel
def c76 : K 248045706936320 [34596293188,69192586378] [] = 248045708509184 := by decide +kernel
def c77 : K 248045708509184 [69192586379,17298146595] [] = 248045711130624 := by decide +kernel
def c78 : K 248045711130624 [34596293192] [] = 248045712179200 := by decide +kernel
def c79 : K 248045712179200 [69192586386] [] = 248045712703488 := by decide +kernel
def c80 : K 248045712703488 [138385172774] [] = 248045712965632 := by decide +kernel
def c81 : K 248045712965632 [138385172775,17298146597,8649073299,2162268325,1081134163,540567082] (unpack20 3 0x1f53e2d3430fd3) = 248045836959744 := by decide +kernel
def c82 : K 248045836959744 [34596293312] (unpack20 29 0x69da603e371df1b92f8dc1081a73be98efa7010a3e98037e37078dc008dc006fe3775f1b8141a663e992fa76f4c037c02efe37) = 248045838008320 := by decide +kernel
def c83 : K 248045838008320 [34596293313,17298146657,8649073329,4324536665,2162268333,1081134167,135141771,33785443,8446361,135141792,540567172,8649074768] (unpack20 56 0xd34cdedb2db6d46d11da4da69995a43e9da60dbbadad06d1a698bdf53e134cc34d39d31df4c47d3808b4f47c6e13e3749f1bcbc6e0516984fa69be9e3d38081d309f1b8227e3785f1bd3c6e0099f06f1b80c7e3791f1b876f8) = 248051880951808 := by decide +kernel
def c84 : K 248051880951808 [34596299076] (unpack20 19 0x9ef780aff43c0f13dba5e15f2bc6f66f89edc33e87a67def01dfe) = 248051882000384 := by decide +kernel
def c85 : K 248051882000384 [34596299077,17298149539,4324537385,2162268693,1081134347,8649074784] (unpack20 86 0x1a661a69af1da60f8e74d1f19c68f8d1e984fb7647369ab67ad1e3585b4dcdb75d89b46ae75a34d332b487ebbac1b772ecbd68d37964da34c8e51b4d698de1f3bd6f5827c4f5bc627a1e5791e343d1be27ade313d8f2bcef23c6778f7caf23c6a791e353c28bf807c43e) = 248051948060672 := by decide +kernel
def c86 : K 248051948060672 [34596299140] (unpack20 26 0xef1cf89e21f2bc6f0177e27b710f89e21f00fa1e004fc2be57b5e979a7c35bf89edd2f43c0be) = 248051949109248 := by decide +kernel
def c87 : K 248051949109248 [69192598282] (unpack20 18 0x27ade313cef6ef89e19f2bc8f191e55f0af91e323cebe) = 248051949633536 := by decide +kernel
def c88 : K 248051949633536 [69192598283,17298149571,4324537393,2162268697,1081134349,540567175,540567176] (unpack20 73 0x7d4f84d330db4c063f4c17d3b4cd0dbcda8da34c4f7bc6b3b68d21f199e37bc34d33536c36eb6eeedf6d96936b4edc6dd6d0dda341e99bd321f4ce7d325f4cdb51e3585b4c0bb6c4db4da6b4d1b407c0a1f89eb78c4f43caf23c6a791e34bc6) = 248052145192960 := by decide +kernel
def c89 : K 248052145192960 [4324537416] (unpack20 49 0x357c0f04fadcf7bccf13d6f189eb78a7def3bcaf2bd1be27ade313d8f2bcef23c6978497f6bc7bed7aa7d0f0cf89ef780aff43c0f13dba5e15f3bd0bed780bbf01) = 248052153581568 := by decide +kernel
def c90 : K 248052153581568 [4324537417] (unpack20 71 0x51eaf81e09f5b9ef799e27ade313d4f1a9d1c3a3d7460e8c9eb78c4f2bc6e8d1e3599d1999d1eba301e8c27a305e8c27a3075fa327bdd19464f5867a39a31dce8cc43d18af4643d19470f2bd4e8c9ef780aff43c0f13dba5ec78c2bd1d3a31de8e9d193a305e8e5d1f3a3) = 248052161970176 := by decide +kernel
def c91 : K 248052161970176 [34596299344] (unpack20 7 0x589c07c4e3be2751f138157e27313916fe27) = 248052163018752 := by decide +kernel
def c92 : K 248052163018752 [34596299345,17298149673,8649074837,4324537419,1081134355] (unpack20 10 0x18c4e1fbf89ec4e093f89cde2735f13895fe27b138617e27) = 248052212301824 := by decide +kernel
def c93 : K 248052212301824 [4324537424] (unpack20 68 0xf78cb9d5f03cb09f2ecba7968be599c9f38f2ec828fe51e5997d3e593cfbc4f1af8c9bc93d6f189e77b77c4f33c8f2af13d1be07857c64cef38f5935bc93c43e01f43c65cd4f8cbb2cc9904afc93cbdcb37966be599001fcce61e779de01f19) = 248052220690432 := by decide +kernel
def c94 : K 248052220690432 [34596299400] (unpack20 45 0xaf6e76c763dbb6ccef6e76c710fb76f5b6657b6ef1cf89e15f1bdb378cbb6063f8e317c66ddb6087fb7bc66f8c97e327b68f6c143f6cdf1d0fc7af6e76fde8781e27b723c73e) = 248052221739008 := by decide +kernel
def c95 : K 248052221739008 [34596299401,17298149701,8649074851] (unpack20 51 0x1bdb1d6f6ccbb79be5e317c6dbf18f183db01f6edbedf6c5f18027f193e341f6edb092fdb07c6cf8d1f19c601bfc68f6e76c1e09f5adecdf1b73b6ef5bd6d7bb7c6ddb9ed93d6f189e77b77c4f5847db) = 248052229079040 := by decide +kernel
def c96 : K 248052229079040 [69192598816] (unpack20 8 0xdfd7afaf67eb00dfeb75fae97eb07efeb05cfeb) = 248052229603328 := by decide +kernel
def c97 : K 248052229603328 [69192598817] (unpack20 40 0x75dd603f58cfd675dd7f53fd6759d7bd6759afd675c3eb3aceb9eb3ae57eb3ac67eb3ad7ad07eb01fac77eb25faceb25faceb007feb9dfac77eb9dfaceb00dfebc1facd7eb25fac67eb) = 248052230127616 := by decide +kernel
def c98 : K 248052230127616 [138385197636] (unpack20 7 0x4fd6089fd70bf58717f59beb018feb13bfeb) = 248052230389760 := by decide +kernel
def c99 : K 248052230389760 [138385197637,69192598819,17298149705,8649074853,4324537427,1081134357] (unpack20 45 0x63acebbacebbac27eb49facebdeb9eb1dfac47ebbacebc5faceb9ebb9fac7ac27eb4dfad27eb3ad7af17ebe1fafd7eb37d643f583ebd1fac27eb49fae5f5fd4ff5eefd7bd601ffd7afae27eb9eb029feb0dfafc7eb) = 248052279410688 := by decide +kernel
def c100 : K 248052279410688 [69192598912] (unpack20 8 0x4f5bc6279deddf13c33e) = 248052279934976 := by decide +kernel
def c101 : K 248052279934976 [69192598913] (unpack20 42 0x15e0df044fe07827d6979deb7ac13e27ade313c33ef78117f7bccf13d6f189ec795ef7807c0a1f89eb78c4f43caf23c6a791e34bc6) = 248052280459264 := by decide +kernel
def c102 : K 248052280459264 [34596299457,17298149729,8649074865,4324537433,2162268717,1081134359,135141795,33785449,16892725,8446363] (unpack20 40 0xd698db5f2bc13e31bc4beb78cef5bc0be31bdaf176fe9df5847c4f189ef7ac7d601f189ef78d6f2af8c4f6bc4f1b9e) = 248060131147776 := by decide +kernel
def c103 : K 248060131147776 [2111591,263949,131975,32994,65990,1055856,67574848,135149698,2162395184,17299161480] (unpack20 170 0x114746a8de12b52d69543c2144f6e51b36827ca8d2e8e5281d1ee86c4289d1836247462be07466f43c53d1aba327bde47897c63747216854d18a423d1aa37842b1c551127b728d9b56f4c5523c226a48d6e13340d895c49ef791e55f2bcaf1bc215d0362b039a6b303850b17ea7c6fea7d0d226b4c6da71bc8f8dcd629cf399dea7a41ad3d698def7ad335adb4d330d34e9af69ccd79d309e6b935c5cd729e6ba3d34679de73cf01169cd9c6e3a9b4d605da695db637b5b681403682f8c6f43c02ffb9e37313def1ac6cf39847c07420) = 250174079238144 := by decide +kernel
def c104 : K 250174079238144 [34598322962] (unpack20 5 0x5534226a9a) = 250174080286720 := by decide +kernel
def c105 : K 250174080286720 [34598322963,8649580741] (unpack20 56 0x44274bba61d0a922e844ba59d18eb5a31d0a96b4229d02e837423a168514e8403a31d08e9e74256a5ad04e8443a39d02e8d74ed0ada910e852d10ea9ab6844d4b1a13b42) = 250174085529600 := by decide +kernel
def c106 : K 250174085529600 [4324790371] (unpack20 60 0x234a85788ee1278a22aa5c59a57121e244274bba61d0a922e844ba5dd238cb4aba51d0b5a96b403a869e746d738aa6de22158e2a867892e8411df187101e34bc6578c38a0f159e2f3c451154ae213a222b9a) = 250174093918208 := by decide +kernel
def c107 : K 250174093918208 [1081197593,540598797] (unpack20 48 0x3623c39e1cc44e7f0e2fc38f879f0e8fc3f3f0e3e1e7c3ef8717e1cf0e23f8737e1e9f8701eff0e003fe1e9f871dae26f2b886f13de2449edd2f73c7bc7e7c4f08f89c4ccbc61e37a1c4078d2f185e26) = 250174194581504 := by decide +kernel
def c108 : K 250174194581504 [4324790384] (unpack20 87 0x131546f09da93b46d13d6f0370d8b52bc8f1946d1a478d2f0368d3bc73e27887caf1bc05df89edc43e27887c03e878013f0af95ed7a5e69f1bc256a5ad04e8443a11d084ad081a01d0ada910e854d0840ba11352c6844d0850d08d889a1d294610b5a) = 250174202970112 := by decide +kernel
def c109 : K 250174202970112 [4324790385,69196646176] (unpack20 101 0x44549174225d26ea428574288aa21e3ed11142ba10ac715433c44748e22068774a81e10a0de2a88bbd6f4362366d0e971171c781b16a5c51c5def78c83c55c447884f1471778e7c4f10f95e3780bbf13dba5e31116b52d680750d22e85214b413a10ac715433c44748e2206b1a10a224f6e54622206b9a) = 250174211883008 := by decide +kernel
def c110 : K 250174211883008 [69196646177] (unpack20 16 0x1dc4778eaf1471e7119e243c55c48788677c4627e28e38e243c6578f6f1) = 250174212407296 := by decide +kernel
def c111 : K 250174212407296 [34598323089,17299161545,8649580773,4324790387,1081197597,540598799,33787425,135149704] (unpack20 43 0x571a235346e2a95788a22a897882e127b353149e20d6b8aa3de27b849e2141bc554af13691c65c4578cc527473a65d09da93b52ba12ee97742) = 250175670976512 := by decide +kernel
def c112 : K 250175670976512 [1081197640] (unpack20 75 0x6d54439c78671d506e71cd9c786867427680741c709d2ee98742a48ba112e9675ad2338ea89738e2838ea88738e23a1004f9c78dce3c338e039c7a5ce3b8e71d19c715d0d303aa46d13bce07dc0e2f03ab4ada781c6c950aed10a49da36c0e2f6d25da8daad1df0398ed96d66dd6f3688563681) = 250175704530944 := by decide +kernel
def c113 : K 250175704530944 [1081197641,540598821,17299162304] (unpack20 44 0x2c0e2b038d303981ea4e8baf5f8d7af26bd780ebd792ebd7935ebf1af5e0baf5fc3af5e02bebd79cf81c5e071c0f381d1e07e781c703ce07dc0e2f03981c47c0e6f03d3c0e03df81c007f03d3c0e53d2702bfa4e93d27e749c237e9393a4f5bd278749c24fe938e07) = 250175807291392 := by decide +kernel
def c114 : K 250175807291392 [34598324610] (unpack20 46 0xccf686edc6d76dd6ab6daede6da6d86d26d49da2bb61b4f76d36a368277b46c950aed10a41db21aad3b68d1453a11350d4b6ca5536885336885276d) = 250175808339968 := by decide +kernel
def c115 : K 250175808339968 [34598324611,69196649224] (unpack20 79 0x54b9a134e8f752140ba15245d089749ba90a15d0a96b4229d7b52142ba12b52d68274221d08e84256840d6b4aa5bcd3b8b50da364aa9b61b4429176cb527473a65d09da93b52ba12ee9874aa1b55a77168db652bdb65a2146da2) = 250175809912832 := by decide +kernel
def c116 : K 250175809912832 [138393298450] [] = 250175810174976 := by decide +kernel
def c117 : K 250175810174976 [138393298451] [] = 250175810437120 := by decide +kernel
def c118 : K 250175810437120 [34598324613,17299162307,4324790577,2162395289,1081197645,540598823,67574853,33787427,8446857,4223429,135149760,270299522] (unpack20 54 0x7d4f841b1581cc348887038e071a4ba21d30e854927429dd5ee8974dbaf1d0ada908e9e7429dd0027a49d7352ba11352a687742c1d26e927473a65d09da93b52ba12ee97742) = 250190837579776 := by decide +kernel
def c119 : K 250190837579776 [8649584736] (unpack20 71 0x1b123684f9db4d4db0db6da63b4db51e3599b4c6da276a4ed4ae84bba69d084cd099a19d1b6ca57b6cb4429db44292b68d13b93c237291b6ee544f085296d55676d5688d88da17a5291e10b1a) = 250190841774080 := by decide +kernel
def c120 : K 250190841774080 [8649584737,4324792369] (unpack20 76 0x6836ed0e01ce3a338e03e300079c7938e4b9c71d2ce38b38f8f03c2141b9c7552b9c736919c79671c2738f0ce38855b38ea8d738e6ce389da93b52ba12ee9a742133426688741c711b11344f08dca52bdb9513c213342b69502f846c42859c747951999c7103403a) = 250190854356992 := by decide +kernel
def c121 : K 250190854356992 [2162396185,1081198093,540599047,67574881,33787441,16893721,8446861,4223431,527929,263965,131983,8249,264000,528002,1056006] (unpack20 98 0x3ea7ca0371201187038d22235e1c578786dbc38bf0ecfc384fe1f1f8777e1ce7f0f0fc3de1c7c3ef87df0f7873c390fe1c5f87df0f3e1d1f8701fc3cf87a5fc3e3f0e7bf87060ff0e3e1c68a924e853ba85d48532e86c955368d9f0f3e1c42a5b71f8790d66a5b65b652a6d54cdbada2153bb4174ee2148376ab413b4db44ed49da95d09774d3a1099a133473a) = 255327215812608 := by decide +kernel
def c122 : K 255327215812608 [16896112,135168904] (unpack20 179 0x880460eb8327895a64c980212cebca520506cebca4eceb9342904208ceb89da92b4226a4434000200b9d702302cebc814bd9d70eb89148002046c429802023622691d294814036200012246b8000c01463c1d7064f11348e932600900daa11ae00020a75e5e008de12290004238889a652902847113b5256852983b0246a40b9c40006008c04e048a400104446c44d23a52902806c4b191ae00030051af11106e245200130236214c01201b100000629e) = 255329631731712 := by decide +kernel
def c123 : K 255329631731712 [1081351240] (unpack20 174 0x2900040a64c01014ca40cc095a96b413a12290405815b5221d0a53066044d4b1a113521da00018c000ec00871202742452002b0256993260016056d3294814095a904e89a148210100ea48d4a60cc09da92b4226a44340003580003700d62408a742452002b0214c00ac089a652903302a695020ac09da92b4294c1d812352040003d80001802303381229001981134c99300430276a4ad09148202c634000398) = 255329665286144 := by decide +kernel
def c124 : K 255329665286144 [1081351241,540675621,270337811,67584453] (unpack20 33 0x4412ba000007c4019b80020f804004bc43d70129e000030f0000af0065e000022e00021c00b70c38) = 255330437038080 := by decide +kernel
def c125 : K 255330437038080 [1081351264] (unpack20 131 0xa4001044532552050445ad4b5a54acfbc34aa60ac085638aa19e223a902c71000404f102865e32088a11d000208895a43ef2d6954814138c9da550102140bc55038eb52044400107bc410c0314d1112290015812b4c993000b02b6994a40a04ad482744d0a410808075246a5306604ed495a1135221a0001ac0001b806b12041ba) = 255330470592512 := by decide +kernel
def c126 : K 255330470592512 [1081351265,540675633,270337817,135168909,67584455,16896114] (unpack20 45 0x3ea7f005a97100046af1467de573ee05005df1e67de04c738d38a2f159e32022fe206615c43789ef18de23bc646b89af119e24bc51c4d73ee0008a1e205113c6458f1) = 255333658263552 := by decide +kernel
def c127 : K 255333658263552 [2162702720] (unpack20 95 0x12e20008471778e7c38673eeaf1bc0506046f8ab8bf71606615c43789ef149e30e2c778c8d71224f6e478c4bc51c4373ee4f000215c49ef78de028354f147177b9e0031827887caf400cc2bdaf4bc050057fa1c5838b22e9c5800031e3dc58002bc4827b74bd0f16fa9e0000cc13c6f0012c33c0509be) = 255333675040768 := by decide +kernel
def c128 : K 255333675040768 [2162702721,1081351361] (unpack20 43 0xf3b880020f7880e7dc0a0143e3ccfbbce7de18c238e3890f195e32022be2051ce30e303c59c5d85710de27bc6378b0f137131cfb80020c788140007c6450f1) = 255333725372416 := by decide +kernel
def c129 : K 255333725372416 [34603243584] (unpack20 24 0x471778e7c4f10f95e3780bbf13db887c3b1c55c61e34af1c78de5710de27bc6378b0f1) = 255333726420992 := by decide +kernel
def c130 : K 255333726420992 [34603243585,17301621793,8650810897,4325405449,2162702725,1081351363,270337841,135168921,67584461,33792231,4224029,2112015,132001,528008,1056018,16896304] (unpack20 60 0x7d4f97ea7ca0571a2400d89d81c0bc41e471b71871e1e245deb7ac13e1d2e22e36f23880f8143f13d6f189e8795e478d4f23c6978c305f19892f147197101e27bc4a78db8a8f11d2e22e2ef1887880f1223be) = 255741680156672 := by decide +kernel
def c131 : K 255741680156672 [67585220] (unpack20 152 0x869ce79e0085b68145aede6da6d86d26d042003bed9073b45b4576c36b8ed00047aed9083b69b75acda4daedbeda000201bb410c4b68b6b31ad01da34100281b2542bb448a41080d1453a1135204080d02b1ad16dd6068a400102993004053290330256a5ad04e848a41016056d48874294c19811352c6844d48768000630003b0021c4801d0d14c980244b6ca55368914821096935ad00010f6d) = 255742217027584 := by decide +kernel
def c132 : K 255742217027584 [1081363536] (unpack20 122 0x10598141662a4cd2b8ae457112e954c040a2cd510f67ed481166010050bbd980e05200082cc532552050598b5a96b4a95c5786954c15810ac766a867b311d48163b3000404f66050cbd9c82cc506e8b3148002053260080a65206604ad4b5a09d09148202c0ada910e85298330226a58d089a90ed0000c60007600438901ba) = 255742250582016 := by decide +kernel
def c133 : K 255742250582016 [1081363537,540681769,270340885,135170443,33792611,135170448] (unpack20 45 0x1a0069dd980020f7b301e2b8140287d9f38aef3c5786308ecf1d990f672bd9c808afb3028e7670ece07b36766ec2bb30deccf7b38decd87b3376663c57000418f66050001f672297b3) = 255744096075776 := by decide +kernel
def c134 : K 255744096075776 [2162727184] (unpack20 76 0x11b5da1f34300318268643a1ab43801985687ad0e5a1814015fa1c3bb07765dd3bb000063c7bbb000578904d0f50e5a1c3432dd0e9a180006609a19b430025866860508ba19369b3cfad0d9a1c01204341da0dbb775deb469bbb26d00046b68368b4300010569b43) = 255744112852992 := by decide +kernel
def c135 : K 255744112852992 [2162727185,1081363593] (unpack20 48 0x10c69ce79e0085b68145aede6da6d86d26d042003bed9073b45b4576c36b8ed00047aed9083b69b75acda4daedbeda000201bb410c4b68b6b31adf6d) = 255744163184640 := by decide +kernel
def c136 : K 255744163184640 [540681797,270340899] (unpack20 73 0x46d01d0c143d0c9a1db4310c9a1c34356868d0c43a6868d0c43b686eda219aed36d46863643d69368874db0dbadbbbb7db65a4dad3b71b75b4376833fb4db51a18d90c5b44305db21936a36d36934315d0cdb4da18862bb61b4f76836ea1c868daadaad0f5a1cb4369d0c4341db4dbad66d26dd6d) = 255744364511232 := by decide +kernel
def c137 : K 255744364511232 [4325454400] (unpack20 31 0x12bcb7000007c4019b80020f804004bc43d70129e000030f0000af0065e000022e00021c00b70b38) = 255744372899840 := by decide +kernel
def c138 : K 255744372899840 [4325454401,34603635216] (unpack20 40 0x3ce00081c00093c78e01796e0008d5e5be4e70f814011fcb715ce1f0670f8000abe3d9c3e0073f1239c3e4b835e5b9cf2ddf796e000871e5b9b96e051c3cb7) = 255744382337024 := by decide +kernel
def c139 : K 255744382337024 [69207270434] (unpack20 6 0x233c0011bc060f8) = 255744382861312 := by decide +kernel
def c140 : K 255744382861312 [69207270435,17301817609,8650908805,4325454403,1081363601] (unpack20 15 0xcf2dc0051c40143800347804029fc401ebc48) = 255744431620096 := by decide +kernel
def c141 : K 255744431620096 [34603635264] (unpack20 6 0x313f2dc9796e43cb7004f96f8e5b85f7cb7) = 255744432668672 := by decide +kernel
def c142 : K 255744432668672 [69207270530] (unpack20 5 0x18f2dc9cb7772df7796e43cb7) = 255744433192960 := by decide +kernel
def c143 : K 255744433192960 [69207270531,17301817633,8650908817,4325454409,2162727205,1081363603,270340901,135170451,33792613] (unpack20 11 0x35d8372dc9796e113f2dfb796e63cb7272dedcb71b0f96e4b7) = 255745975123968 := by decide +kernel
def c144 : K 255745975123968 [8650909184,34603636740] (unpack20 57 0x3ce00081c00093c6ae069ce79e0085b68145aede6da6d86d26d042003bed9073b45b4576c36b8ed00047aed9083b69b75acda4daedbeda000201bb410c4b68b6b31add6d) = 255745980366848 := by decide +kernel
def c145 : K 255745980366848 [69207273482] (unpack20 6 0x233c0011bc060f8) = 255745980891136 := by decide +kernel
def c146 : K 255745980891136 [69207273483,17301818371,4325454593,2162727297] (unpack20 52 0x68200502bb4976b36e36821002af6b8e79d1866d21da22576c839da2da2bb61b5c76cb6db6820340a3db4b76e36b31ada33b40051c40143800347804029fc401ebc48) = 255746008678400 := by decide +kernel
def c147 : K 255746008678400 [1081363649] (unpack20 54 0x6b6c01086d028f6de6d66d04219bb4073cf2057692ed66dc6db9dacda000808ef6f33cf22d76f36d36c36936a4ed15db0da7bb69b45768000812ed028c6d09daadb23db4b7688edd6d) = 255746042232832 := by decide +kernel
def c148 : K 255746042232832 [34603636800] (unpack20 28 0x2bb4976b36e36dced66d1dda2bb75b433bdb6bb79b69b61b49b52768aed86d3ddb4daeda73b45b4576c36b8ed96db6d) = 255746043281408 := by decide +kernel
def c149 : K 255746043281408 [69207273602] (unpack20 20 0x436e6eda6d86de6d2dda03b5676868fb69b61b75b7776fb6cb49b5a76e36eb68ced) = 255746043805696 := by decide +kernel
def c150 : K 255746043805696 [69207273603,17301818401,8650909201,4325454601,2162727301,1081363651,270340913,135170457,67585229,33792615,8448154] (unpack20 27 0x7d4fa00b47b51b5676c368aed16da6d86db6d6ddb6db6db6bb5db4176ab6e6eda6d86dd6d66dd6d76df1da363ed) = 255752417574912 := by decide +kernel
def c151 : K 255752417574912 [8650910720,69207285768] (unpack20 96 0x12b52d68274221d08e84256840d6b52d49d1ce9974276a4ed4ae84bba61d2a86d569dc5a36d94af6d96885136bb6aa25da6d036b368d11d3bca54daaa1b49b4428d7693680eb5af685ed48574276856bb79b69b61b49b52768aed86d3ddb4da8da09bed5dda0da4db2da6dd6b36cb6ca5536885336885296d) = 255752422293504 := by decide +kernel
def c152 : K 255752422293504 [69207285769,69207285770] (unpack20 1 0x2c9fa) = 255752423342080 := by decide +kernel
def c153 : K 255752423342080 [138414571542] (unpack20 33 0x6eb1a8dd0a5a934eb1a120e9e741ba31d2ee8463a912e8e7420dd36e89750d34e850d48175cd085741ba) = 255752423604224 := by decide +kernel
def c154 : K 255752423604224 [138414571543,17301821443,4325455361] (unpack20 34 0x8da4ba6dd78e856d48474f3a14ee8013d24eb9a95d089a95343ba160e937493a39d32e84ed49da95d09774b3a) = 255752434352128 := by decide +kernel
def c155 : K 255752434352128 [34603642896] (unpack20 32 0xaed25dacdb8db73b59b47768aedd6d0cef6daede6da6d86d26d49da2bb61b4f76d36bb68d92a15da21483b64355ab6d) = 255752435400704 := by decide +kernel
def c156 : K 255752435400704 [34603642897,17301821449,8650910725,4325455363] (unpack20 54 0xd25d10e98742a493a14eea374aa5bcd3b8b50da364aa9b61b4429b76aa01db8d3baa76d05daadb2db29536aa66dd6d10a9ddbad3bcb527473a65d09da93b52ba12ee97742) = 255752451129344 := by decide +kernel
def c157 : K 255752451129344 [34603642912] (unpack20 31 0xf6de6d66d35dacdb8db3bb69b61b5db42e7da2bb4076ab6d36c36936aced06da6db5dbcdb4db0da4da93b4576c369eeda6d86d) = 255752452177920 := by decide +kernel
def c158 : K 255752452177920 [69207285826] (unpack20 29 0x2db6db6d76bb682ed56dcddb4db0dbadacdbadaedbe3b46c3daeda0bb51b5776836b36eeedf6d968b6c369368b6a0ed) = 255752452702208 := by decide +kernel
def c159 : K 255752452702208 [69207285827,17301821457,8650910729,4325455365,2162727683,540681921] (unpack20 19 0x8523da33b5676bb6bb682ed26d5ddb0da33b6d76bb682ed76d46d96d59da1a5ed) = 255752551792640 := by decide +kernel
def c160 : K 255752551792640 [69207286016,138414572034] (unpack20 64 0xb5daeda0bb5db51b65b5476b36eb6bb6f2ed86d26d66d161f6cb6ca54daa99b75b442a77682e9dc42906ed5682769b689da93b52ba12ee9a7421334266887434474ef29536aa86d26d10a4dda214a5b41aa6d) = 255752552579072 := by decide +kernel
def c161 : K 255752552579072 [138414572035] (unpack20 14 0x847dab3b5db5db41769369aeda6d86db6d31dbedb2d66d) = 255752552841216 := by decide +kernel
def c162 : K 255752552841216 [34603643009,17301821505,8650910753,4325455377,2162727689,1081363845,540681923,135170481,67585241,33792621,16896311,2112039,264005,132003,66002,1056048,8448392,16896786] (unpack20 53 0x1f53e5fa9f2fd4f97ea7f0d222642aa6dd69dc9a09daadb29036aab6da6d26d10a8dda03a7746d31d0aea67420dd48d74f3a154ea574a8676ab4cda379a77948db5502ed86d10a4dda2) = 256776767275008 := by decide +kernel
def c163 : K 256776767275008 [540697184] (unpack20 95 0x1869102802bbb69389125cf3c802b8d3de26e320691e6d02bd36a38f38815c6fb88d57102b82ed02b8d02802bc368da7190345788d23adb00421b40a0c2bb4976cb462f1b468b8b66d00040157b41cd76735f5cd775e2f99e7914da4f0af8db4de30aed86d3dda0dbbac2bb4000409768141bdb4b76836e38be6d) = 256776834383872 := by decide +kernel
def c164 : K 256776834383872 [540697185,270348593,135174297,67587149,33793575,16896788,17302311936] (unpack20 62 0xfa9f7b00d27135b6f369b68e96d46d15f180ae6dbee26e203c557880f105e2001f198a4f11a46db4c348d36c36eb6815c1b474b88b8f3c05776d27131ef109e23827898691e6d02bd36a38f38815c6fb88d57102b8eed) = 256781064339456 := by decide +kernel
def c165 : K 256781064339456 [34604623874] (unpack20 32 0x57692ed66dc6db9dacda3bb4576eb68677b6d76f36d36c36936a4ed15db0da7bb69b5db46cf6af62bb468bda0ed9ec6ab7bb6d) = 256781065388032 := by decide +kernel
def c166 : K 256781065388032 [34604623875,8651155969,4325577985,2162788993] (unpack20 101 0x69156d57be6d1a2f633b40ae369bd9b8abdaaf117b22af64bc41784ecdee624bc47b02b8d3de26e223c4691e6d02bd36a38f38815c6fb88d57102b80ed02b8d65e23488d25dec877b61dec5ee7b49dec7b9ddee377b57b96f3a8e2dee1b46cf6af74db0da345edb76abd80edc751d5eddb4176ab6cb6cf73dd36abdb36eb68d17b9ddbaea3cb5277b39ded977b1eddbdcf6edee577b1ed777b5ddec7b) = 256781095796736 := by decide +kernel
def c167 : K 256781095796736 [1081394497,540697249] (unpack20 85 0x1ec693880edb6de6db6d96d65da05786dd7125e26e203c5478f6f1771c7102b9b6fb89b880f155e203c41788007c66293c4691b6d1a45db4176ab68d234db0dbada05706d47197121e205776d2713de27bc4278a3884f11a46db40ae375c40af4da8e3ae2355c46ec69b4691e6d02bd36a38f38815c6fb88d57102b8ced) = 256781196460032 := by decide +kernel
def c168 : K 256781196460032 [270348625,135174313,67587157,33793579,8448395,4224198] (unpack20 90 0xfa9f0657b1b31c6d1a455ec0ae6db31224bd471b3157ba6dd751c9bd84ed56d9ee7b06d57bb6da6d26d1a2f71bb417a8e3d8d236dbcdb6db2daf3b59b4176d36c3684ed02bbb69b880f151e3dbc5dc5dc4003e33125e28e32e23bc40ae345ec8abd92f105e13b37b9888f1222f6af683c4691a6d57b02b836a38cb8ec6dd4702b8db7157b02b9aed) = 256796094627840 := by decide +kernel
def c169 : K 256796094627840 [2162789888] (unpack20 156 0x3662ab5c0a0cadb2d755ae0e6ba39af2d796b9b5ae2e2e5af2d718bfa9f5ae2b5fea7d6bcb5e0201b556b98ed96b9b6cad71bf53eb5e5aff53eb5d56bc836d1cedaab5cd2d15ae2d716bcb5e1b468b5d56bd868b5e5ae0500db8f2ad7e7819c9e8ce4f55ae03ad746727eb5aeab5cc0f07278e16baad706b5cd653ce2b5cc0f235ae8da2cf3cb5e5ad717956bc01046d09f3b6814187768ad716b8ad7a6d86d1b2b5e5a3174db458d15ae345c5a36cb5c0010bbb419c9e8ce4f4dd6b80af9c9e1c9ea7278b5f56b839aece6ba39ae4d7b735d1c591673c5a35aea79d9ad755af201b49eb78c4f2bc6da8f1ac2da4f336ead701db6f6d) = 256796111405056 := by decide +kernel
def c170 : K 256796111405056 [2162789889,1081394945,540697473,270348737,135174369,67587185,33793593,16896797,8448399,528025,264013,132007,16501,8251,4126,528256,1056514] (unpack20 90 0x7d4f97ea7c22400d8812d730d2710281b31b6d46d967df99f709db206938936d0ed06d56d76d09db200ae6db3135e26e3ae38e36e3bbc4378c38a0f1230cf3f33ce6cf3a2f11a44db419f746d02802bbb69b880f151e245d9e705cf3eb3ceee2ee3200ae3407882f1000f8cc447886f190348d36c36eb6815c1b51c65c4278815c696f102b94ed) = 272781962903552 := by decide +kernel
def c171 : K 272781962903552 [16904240] (unpack20 212 0x340207848a400106ecc4ad245793b4aa40a15d988c75225d334ee2b915c41ba55302611d988500f66a837b3f6a408dd9ab8af2bc5700043ef6605193d9c847662068974519665183778e22bca49ba3dca902806c4599465983dbdd667b6ef01418b39a311d1660c201186879c4ed3264c01036d94a40a0688e9de52a6d550da4da245208421b45ed48574226a408576c368000824ed028a6dd68b6b30214bdb46883712290009811b11348e93260090236236917a52902806c50f035c46b8000813db9748d700098a780a0c2100e86879c46d22f4993004806c40dbbac3446b800082b69e) = 272784110387200 := by decide +kernel
def c172 : K 272784110387200 [1081871424] (unpack20 57 0x68a64c0101b25520512db29536aa66dd6d122904206da276a4ed4ae842bd9e793ce1e749d480699b400040e76f33ce0502bb61b4f76d36936c890d56847681) = 272784143941632 := by decide +kernel
def c173 : K 272784143941632 [1081871425,540935713,270467857,135233929,67616965,33808483,8452121,4226061,2113031,264129,132065] (unpack20 87 0xd2201180246d3679c4638ae79f58c780208da138c776d028063e6eda6d86dd6d968e5d36d96eda345e580ed000404bfb41f1b3e347c671dbe3479665caf96239e7900da4c63db18e0c72631d58c736d4631c6c31c5b498c7d6d01db0c719db2d118f8da000214da4c638ae31cd9e7d631e18c70280638aed86d3dda0dbb9765d3680ed) = 273228639502336 := by decide +kernel
def c174 : K 273228639502336 [66033,33017,16509,8255,129,65,33,17,576,1154,4620] (unpack20 179 0xfa9f0301b890021c1b10037819cc011e0772a01180200d98aa9886adb29ca60daaa66da2874da36431a2a60da0ba18862d0c1bbf5a188629815ddb450c078a3880e86218007c6624bc450e5c45c71a1886348d36aa9815c1b51c65c7636c6ef02b8db7155302b98ed10c184021a44db419f746d02802bbb69b880f151e245d9e705cf3eb3ceee2ee3200ae3407882f1000f8cc447886f190348d36c36eb6815c1b51c65c4278815c696f102b8ced02b8d22339e727102802bd36a38eb88d5711bb156d900571bee2355c40aeabb469102802b8d1445511a679c3ce6c24f0f3b353111e32040571a0500571bee2355c40af6da4380601d4aa5) = 4617948836659200 := by decide +kernel
def c175 : K 4617948836659200 [147872,591492,1182986] (unpack20 120 0x3ea7c00f12006c406707848a40010555c440ba078f1681a27113b34ecfb87dc41ba55302611c4428a86f1368dd6408dc4a90e7dedd400105577884e89e423888518f52a4441b89148004c08d889a474993004811b11b48bd29481403628781ae235c000409edcba46b8004c53c0506108e7420dc48a4001008706c40e2386b235c00100671c2bd4400f) = 4618326793781248 := by decide +kernel
def c176 : K 4618326793781248 [9463896] (unpack20 123 0x336e245200086725c42bd9cbe1cbf8d0914820cc081741cbf2d2a49e73a106e954c01702156e4b885746d1b92f2046e4bdae72f800234792e139cbf211c9710a2de4b86dcab0db840faba0e5079541cd9b7548fc48a41080336e0eac42add5ccf711352041b727570cdb8000806dcaba66df4db8b36ecc08520db86f561b72cc36e103e388af2926cdbee5481403622cc36e59831bff75998dfeef01418b3936e53a0dbc5) = 4618331088748544 := by decide +kernel
def c177 : K 4618331088748544 [9463897,4731949,2365975,295747] (unpack20 86 0x444801b12336e6c6ff1c2b8dffaf4010466dc27cecdb8141b3736f4cdbc336facdbc9b718ba66de8b766dc8b1716039b7000404bf9b707d1d9f4747d1ce8f6fa3a38b22e578b11c6ff900cdb93d6f189e578d9b7478d6166dc9ed66dc0736f619cdbc9b71d8cdb800085336e4f0af8d8dffaf43c050615cdbc336e7b9b7066df62e8ba66dc6736e6) = 4618498592473088 := by decide +kernel
def c178 : K 4618498592473088 [73937,36969,18485,9243,295808,591618,37863616,151454468,1211635752] (unpack20 287 0x48a4005604ad3264c002c0ada652902812b5209d134290420201d491a94c19813b5256844d488680006b00006e01ac48114e848a400106f5b89da176f54082b027685dbd5a14a60ec0856eb790237adc9aede000817adc18e7adc48a400108e1b89da2d3cb6d3cc8f89148202c1b40e1b800050ee1b8914800201c7c46c44d23a52902806c4a38fc8d700018028c7819bc3fbc44d23a4c98024036a846b8000828cde4f429c4801b1019cde122900041547113b40f1ead0a53076042b6b2046e24ea00081750625d4a91106e245200130236214c01201b100000621e106e24520008043836280cf0f0900362033984801abca945c4441abd6ab45c68b91fa9fa2e0e8b838aba2e8e8b8d173745c5d172710745ea2e0e8b8b8b3a2eae21bc75d17a8b9ba2ece8ba38cb894f1771c7106af2a4798d5f0c6af3691c4a84f1220d5e55c7888ac357c860d5e154a200795) = 4626952463843328 := by decide +kernel
def c179 : K 4626952463843328 [1211635753,605817877,302908939,75727235,37863618] (unpack20 54 0x1f53f5222400da34ef73c006304f10f95e8019857b5e9780a00aff438b071645d38b000063c7b8b000578904f6e97a1e2df53c000198278de002586780a137c6) = 4626954309337088 := by decide +kernel
def c180 : K 4626954309337088 [605817904] (unpack20 84 0x5d65c400108e2ed639ceb1c5638ce7dd5ac736b1c0a058e08df15755fdd570330ae21bc4f78a4f18755c778c8d71224d63eac746b1c58e4bc51c4373ee4d63800215c49ac7f6b1cdac7028163d4f19639bdca9137b9bdc1e3e56f7567dd5a6deea9808181f10a2a33c61a375902226f72a4e34d81fc689e41137b80f52b0a7) = 4626954376445952 := by decide +kernel
def c181 : K 4626954376445952 [605817905,302908953,151454477,75727239,9465905,4732953,2366477] (unpack20 71 0x4801b1019cc240b55cce399d5112751ccea1278e679cceb58799c428a86f14799c5859f6671cce6d2389515e254cce2236eb4ea8ea00df531ea83d6dd517a83aae671cce47ea7f3383cce2e28f33ce672799c5c41e673799e5e6705e33be6710a2a33c61a37547110a01ea2) = 4626985447849984 := by decide +kernel
def c182 : K 4626985447849984 [1183239,591620,37863744,151454980] (unpack20 183 0x3ea7ca0118a8040f09148002086eae2205d0bb78b40ed3969d9a767dc3ee20dd2a981308e22144370de26d1b86f2046e243721cfbdb86e000821baef109ed3c847110a19e1b891480020888d889a4707de52957b72a40a01b111567dc58d7dca35c0010449edd2f3bc05062220684740c5391008c5441b89148004c08d889a474993004811b11b48bd29481403628781ae235c000409edcba46b8004c53c050610877420dc48a4001008706c40c71f1c3591ae00080338eb75106e245200080438360d0e2a0d711ae00014019f9e) = 4627089869242368 := by decide +kernel
def c183 : K 4627089869242368 [151454981] (unpack20 211 0x12006d1a67800661de39f13daf4000c2bdaf2bc8f014013fee71645c38b0032706e2c0069e0d85789edcaf12fa5e0000ec1bc003b04f33c0508be3035f835f931afe4c980206c6bf92351ffeaa08c4a50d7f010201d491a26a4081afc98d7e0cfff53ffc04c7302452002b0256993260016056d3294814095a904e89a148210100ea48d4a60cc09da92b4226a44340003580003700d62408074051e051fa147c99300420a3c403a94a493f925f148202c1340c28f00010a6147c16fc16fc16fc993004042927846e52902806c405be004300512f101c80e68711348e932600900daa11ae00020b01dde) = 4627090137677824 := by decide +kernel
def c184 : K 4627090137677824 [75727491,151454984,1211639880] (unpack20 148 0x86bf2ac80e2400d8b52ecc00108ecdde39f0e19e2babc6f0141811becd5c5fb8b0330aecc37b33decd27b387163bd9c8d7665993db91e312f668ecc378ae4f000215d993def1bc0506adeccc00082cc4ad245796b4aa40a09d9c9da550102140bd9aa0767ad48116600083decc10c0314d1662452002b0256993260016056d3294814095a904e89a148210100ea48d4a60cc09da92b4226a44340003580003700d6240827459901c1c07) = 4627090976538624 := by decide +kernel
def c185 : K 4627090976538624 [4846559524] (unpack20 68 0x2dd5d3ab4756000889eaf5d0701e83820025e202017ab01eadd82deaf47abc757356001316eadb7ab175605001bf560bd5800080af56000821eadd827574eacb8e55971d47cfb757b566fee5fd9f6cfef6ac0091b57b566ee38bb8e000205c72ac9dc7) = 4627090984927232 := by decide +kernel
def c186 : K 4627090984927232 [4846559525,2423279763] (unpack20 31 0xdeac00022f10068e00073e010c9c4005fc04478003e700034f0053e000004e00055c00970a38) = 4627091010093056 := by decide +kernel
def c187 : K 4627091010093056 [605819941,302909971] (unpack20 78 0x120b756ab1d5bbab54aeaf5d58855bab473dcdcf7110e8da075613d5ebab0dd18e9774231d4897473a106e99752d08e9da10eea41ba12b4b570e7baa2756ed03ab10ab75733dc4ed0add5d3ab475600df5663d5a0f576ead07ab6756aeada7abc7562eac12beac42b9d5ccf71534212a97562) = 4627091211419648 := by decide +kernel
def c188 : K 4627091211419648 [605819944,1211639890] (unpack20 79 0x7d4fa24bc3b8e2fee87fb80216bdc70771d9dc73771c0a00c7ee39f62fec00043f1bf66fed07fb00287837f7ebfdc831ee39bb8f6ee3c4f71c00041b7b8e6fecb7fb028e1ee3925c6e3901c92e4070e5f203872fbb42904204070fff10af725c42a9e87343c346e4bc81125c80f0e4b9b80f8ce5f9049720380f25c92f407) = 4627091312082944 := by decide +kernel
def c189 : K 4627091312082944 [38772476512] (unpack20 13 0x5e7e4b86efc9710af725c443a868dc974725c42adc97) = 4627091313131520 := by decide +kernel
def c190 : K 4627091313131520 [38772476513,19386238257,9693119129,4846559565,2423279783,302909973,151454987,1211639904] (unpack20 92 0x407203877f901c3bfd520504070eff203ab3bfdda148210203cc978854d37cb5a09d08553d0e68711d481077f901c9b25f0f4382d821e03c80eff20384ea80e40712019e4baae5e4b8853392e1ba4de29dd04e8e792fae4b86eb1a8dd0a5a934eb1a120e9e741ba31d2ee8463a912e8e7420dd22e86792ea97792e2156e4b885746d4392e2) = 4627091781844992 := by decide +kernel
def c191 : K 4627091781844992 [2423279810] (unpack20 42 0xb8f0ee38bfba1fee0085af71c1dc76771cddc7028031fb8e7d8bfb00010fc6fd9bfb41fec00a1e0dfdfaff720c7b8e6ee3dbb8f13dc7000106dee39bfb2dfec0a377b8f5c7) = 4627091798622208 := by decide +kernel
def c192 : K 4627091798622208 [2423279811,1211639906,77544954048] (unpack20 50 0x2d6a5ad00ea1a45d0a4296adafa9f4707383dc1ce0e7071df8382103838bdfc35efd375efe275efd275efe40cebdf813faf7e00083839c1c77e0eb3f07028076f5efc2cbc1c1ce0e70701f8380c7133af7fa38) = 4627091849478144 := by decide +kernel
def c193 : K 4627091849478144 [77544954049,77544954050] (unpack20 1 0x2ae7a) = 4627091850526720 := by decide +kernel
def c194 : K 4627091850526720 [155089908102] (unpack20 31 0xed0ce9674211d499754d53543a468b742ba116ea40bab68da89d06e8c74bba118ea44ba39d0837493a) = 4627091850788864 := by decide +kernel
def c195 : K 4627091850788864 [155089908103,19386238513,9693119257,4846559629,2423279815,302909977,151454989,75727495,18931874,605820000,2423280004] (unpack20 39 0xfa9fbae2fd79880ff53f84e8469a74eba15b52c68475ad003fa25d36ebc742b6a423a79d0a774009eb9a8dd2ce85ad4a1a8dd0887523a) = 4627095053402112 := by decide +kernel
def c196 : K 4627095053402112 [38772480080] (unpack20 29 0x2aebc78b5e3c578f95e3c5af1f2f1e23af1e1baf1e6d78f01cf5e3ee7f6e3ede7dbefb717edcf6e23fb737edfdfb71f5ff6e375ebae8bdd72eb90f75d67baf5d71bae43dd7) = 4627095054450688 := by decide +kernel
def c197 : K 4627095054450688 [38772480081,19386240041,9693120021,4846560011,1211640003,605820002] (unpack20 39 0x7d4f83175d1fb71775d5fb72ebdedcbaf3edf6ebc3f6f7b72ebefb7df6e03dd717edf7dbcfb747edef6eaeeb9bbaf5d7b775ebae23dd715eebafb7b6bc7975e37bafb75f07bafaeeb975ef6e5d7) = 4627095170842624 := by decide +kernel
def c198 : K 4627095170842624 [38772480192] (unpack20 87 0x1e60fcc74f9800cc1e6af0e97e62f2f9c002c3bc13e0df4bc05033e1f33ccb7f31f33cda7f33cf7cc1c584f17459e6be64588f17798003b83cc1f9bcfe66fcca7f39dfcf7ccf307e6ae2f62e8b07e623c5abf31f3034e01f9c4fe602bfe679dcfe68e2c8b39e2e5f9b3f35f390ef5bd609f13d6f189e8795e478c8f72fb9e) = 4627095171891200 := by decide +kernel
def c199 : K 4627095171891200 [38772480193,19386240097,9693120049,4846560025,2423280013,1211640007,151455001,75727501,37863751,4732969,2366485] (unpack20 113 0x2400dca5f3028313f3bcd7ccf307e6317798f9d17f53fe63e60862f35f307e6cfcc5a7fbccdf98b8bbcef318bfa9ff31f3fa9ff3bce0cc22fe673f98f9ab8b9f3fa9ff31f3fa9ff3bcfea7fcd7cc5857bde5f35c3e679de60fcc7ccf3bcfdf99e779af9d8f3bcef30487795e5f3478f307e73e603f99bf39f387e6be6be76df33ce7cef3b2f98f9a318f2f9f3c0fcf1f980fe68fcf5f9af9981e3ccde07e660787ccc0f23f3) = 4627122886803456 := by decide +kernel
def c200 : K 4627122886803456 [75727552] (unpack20 174 0x29c2452002b02769932600d0256994a410c08c75225d1ce848a41016043ba906e852985302f6a42ba1135226740000f700028e00bb86604209d09148002046c44d24f0837932600808d8b52af08dca520500d89de11ae000018dd235c00104f6e7780a0c205d083712290009811b11348e93260090236236917a52902806c50f035c46b8000813db9748d700098a780a0c2100e880e68711b48bd264c01201b10380fbac0d711ae00020b01e1e) = 4627123423674368 := by decide +kernel
def c201 : K 4627123423674368 [75727553] (unpack20 156 0x81e1229001981134c99300230276993b4aa412c0a5a934eb1a122904198118ea44ba39d08374aa600b81435205d734215d7b520874000002bc000001e00025e24084ad081a25d101cd0e20691d264c010203975c9e11b9493701f72a40a01b46846b80008101e1e0781e87dd667a1dde02830a5301c47420dc48a40006046c4298005811b11348e9134a3ca902806c4000210f0e11ae4f6e5ca35c002621e0281c2c681c07) = 4627123960545280 := by decide +kernel
def c202 : K 4627123960545280 [37863777,1211640896] (unpack20 167 0x40714c9802040792a90289701e52a701d53380fae03891482103701c4ed49da95d0857bd0f3a1cd0e93a900d3380e0002073c07e7a1c0a05780f0e039ef01e9c072701e44880ead08f01c80e011848a40026056d3264c01a05ad328695481408475265d53429042022dd481756d1b4aa60ec08c75225d1ce841ba39d4819d000055c000061e00015e240a429686744072039a1c40d23a4c980204072eb93c2372926e03ee548140368d08d700010203c3c0f03d0fbaccf43bbc050614a60386e85c07) = 4627125067841536 := by decide +kernel
def c203 : K 4627125067841536 [38772508704] (unpack20 15 0x1771c47b8e000216bdc707f6cfed07fb028033fb8e6fed77fb) = 4627125068890112 := by decide +kernel
def c204 : K 4627125068890112 [38772508705,19386254353,9693127177,4846563589,2423281795,605820449,302910225,151455113,75727557,37863779,9465945,4732973,2366487,295811,147906,18932096,37864194] (unpack20 48 0xfa9f2fd4f97ea7ea440230048ee383fb67f74bfdc010adee38140467dc717f6dbfd9f68bfd800131e0fb07f6cfed1fd9f763fd8026bc03fb67f68fecfb025ffb91bbdc70771d9dc74771cb8eaee3807fdc7) = 4627572784627712 := by decide +kernel
def c205 : K 4627572784627712 [605827120] (unpack20 90 0x2b3f7e444ae544aea89c174af0d13ca27d695c108095c4ae5752b9ee95c4ae1bd6d819ea6c7cf41ea000812b9514af6d2b895d52b88f502800cfac4e93feee3e7a4e89c000404ae54374ae25729d13cb4ae03839ea5e72a44bce5e72a44bce5e7078f9579d59f7569af3aa6020fae21454678c346eb20444bce549c69fd7c689e4112f386f5) = 4627572851736576 := by decide +kernel
def c206 : K 4627572851736576 [605827121,302913561,151456781,75728391,37864196] (unpack20 57 0xfa9f4312006cf2a441b3d6bae2a8893a931b3c093d18d9f0d9fcea21454c78c947f30b3cda4712a3bc44ee28eabb8d9f6eb5518d9f0d9e63d4c7a8bacb8ccf135e3ce38e283c55c447888f114565c59a2a2bc488a15ea2) = 4627574932111360 := by decide +kernel
def c207 : K 4627574932111360 [302913576,605827154] (unpack20 99 0x3ea7c0863ddeeee44eef7773bb8c37e287bddc433bb9ddeeee7773bb9b64fcd99dfbddeeee7773bba364fc9f77f7ddf5f77bbbd0df8a19b86fc1a9790eeee4e1bfbbb8386fc50ddc37f2184e864d0eda18864d0e9a1dddc4347ddc6743068673a1bb43f686043e861ba1ca5e52e2872a5e52e297d52e286aa5e52e29706a5c50f54b887267792ea5d0752e23a1bb4339d0c9a190e86ad0cda18177a19343d439686219dde5f7727ddeeee77787ddcdf7747ddc077fbb92fddc6f38875e7) = 4627575133437952 := by decide +kernel
def c208 : K 4627575133437952 [38772937920] (unpack20 52 0x8e20008d8ab431dd0c50c19f7d71dc9a1a9bff2d0c0a04302ef8c3783cf7387f1dd86f7603611c6dc61c4dc799bfea6ffa337fcdbc1f6de0fb71a1cdff1bb22ee3b8b8c3bb45e244978ef203789176876d0e43d68621cb8b4f1) = 4627575134486528 := by decide +kernel
def c209 : K 4627575134486528 [38772937921,19386468961,9693234481,4846617241,2423308621,1211654311,151456789,75728395,18932099,4733025,2366513,151456896] (unpack20 99 0x4805517beb945c5b79c40ea287459c77028943d89b8c38f38b3bb02898cb37fd4dff164a78b597e565f0de3bace6ffcb8eea70fc9bfe1c3e0e3bcc77571dc19c3e6ce1f1387d63bcb8ee37726ffac775776a6ff977376376ebc770fb8b8ef0e3b87dd5c77f66ffc38ef208ab43768721a343771dd674358ee6e3ba38ef6cdffe71dfdc7716050c1c55c77271143234e3b8876e244dc77571dc1c563ba38ee6e3bbb8ef2e3b9190c50f1c7723b1dc3743) = 4627604191576064 := by decide +kernel
def c210 : K 4627604191576064 [1211655176] (unpack20 165 0x54bce5e7dbcf264c010af3df5ddbcbf2973faf7d7a68520840bcfcef3ca52ef3834d79d530107d7118ea52b6ca79ce841ba39d481179cbce4feb96ff5cf7fae041c44ff5e4179c9de75eee5ba1229000433a8a5a113cb513c4178914820cc08c7521681a271139ce841ba55302615d44291d60b3c42ba368dd640b4eea00011841eb6ea0008d1ea13a2790212b421443d448a40010aea22695a27113cb5a27520bc48a41016043ba906e852981300ea2156eb2167889a906d14f500002c63a8002147ab30212ad75) = 4627604225130496 := by decide +kernel
def c211 : K 4627604225130496 [38772965664] (unpack20 21 0x87ac3a800085bad3a9bab3aaba8002001beaeba2776107adbab0f5875) = 4627604226179072 := by decide +kernel
def c212 : K 4627604226179072 [38772965665,19386482833,9693241417,4846620709,2423310355,605827589,302913795,75728449] (unpack20 45 0x440247505ea0008b5ea2ba27b689d0744e0800ff85689f4744f0118eb4eaceb73d69d51819eb2ea085f557569eacea0003003d51d4073ea0ea6bd79d41d40a048bea3ba27) = 4627604996882432 := by decide +kernel
def c213 : K 4627604996882432 [1211655200,38772966432] (unpack20 77 0x17145cfb80023578a38eb88141af1e7115e26e321078ab888f155e2379ebce44bce5e7dbcf264c010af3df5ddbcbf2973faf7d7a68520840bcfcef3ca52ef3834d79d530107d7118ea52b6ca79ce841ba39d481179cbce4feb96ff5cf7fae041c44ff5e4179c9de75eee3ba) = 4627605031485440 := by decide +kernel
def c214 : K 4627605031485440 [38772966433,19386483217,9693241609,4846620805,2423310403,605827601,302913801,151456901,75728451,18932113] (unpack20 44 0x541a91c400110bc4d9f7b1cfb81401f7c4073ef0d1ae203c7278a2f105e2ae320383e203611c6dc61c7878f6f147197109e28bc4b78c80de3b3c4878bb8bb8cb8b4f1) = 4627608218107904 := by decide +kernel
def c215 : K 4627608218107904 [605827648] (unpack20 43 0x5e72a4427bce0bde7808d712a23c64112f3ad75c4078e4f145e20bc55c48f3fae73fd747111394f1771d71225e72a03c4b78c8225e7075e71c712f39541e25e7) = 4627608285216768 := by decide +kernel
def c216 : K 4627608285216768 [605827649,302913825,151456913,75728457,37864229,18932115,4733029,2366515,591629,295815,36977,18489,9245] (unpack20 91 0x900362033980201ddca91bbbf3eefbddc7bba6fdde87eee7773bbdddceee03f77b7ddeeee777f7ddedf77c7ddf1f7745fbbbbeee03ffddca86f1871223bd4dc4ae38db895c5e2ee2579c4eee451d417a80d7d71d69d79d467ae3a80f5475e9eab5d7101e393c517882f1571ede28e32e253c5dc71c4eee54883eef0e2548fbeee7bbf9e8e254278913bb9dde1d4aacf1) = 4635541022703616 := by decide +kernel
def c217 : K 4635541022703616 [4623,289,145,73,37,19,10,1408,2818,5638] (unpack20 263 0xfa9f03fa9f03fa9f08900362033980ee540ae340231500a7091480020ab07117341cbead141d9ad67dc3ee245d2a986837110a2ad07880f3dd53b89572e32040e255db3ef6cfb80f568eac001055f6f147128394f1771771910e221455d4f1122900041111b16a4707de4297795e54814036222ccfb8b1ae6f28d700041177adeb1bccc6b8e9711717780a0c444280789cea4a25220118a88371229003408d88da45e93260010236226947a429579520500d881e09f581ae235c00041deb7ac3846babdb9728d70009827ade313c381ae4c6babc8f1a9e478c8f01413c213342b69526f1620dc48a4001008706c40ecc715d8ae0d71da35c76d4cb946b800200ce6676621463d441b89148002010e0d83438a9ac0d711ae000240eda99748d70004019d1e10950ef5165) = 13572371533266944 := by decide +kernel
def c218 : K 13572371533266944 [360896] (unpack20 181 0xfe08706c40775a9ac3446b800080037819cc366b24af885203bed46d1693b4023151a0118a9466d88da45e93260081460dde8f4a49ba35481403629a31d4e8ec0d711ae000200e8c9eb78c0f081f8e06be8d737b68f1acef6d1e323c0504f08529746aa8b25e8c41b89148002010e0d881907e38aea53e0d71da35c76d4cb946b800200ce66641f88508f5061008c566883712290004021c1b0687153581ae235c000481db532e91ae0008033a3c212aa75007f043836203bed4d61a235c0004001bc0ce03e) = 13572508972220416 := by decide +kernel
def c219 : K 13572508972220416 [360897,180449,90225,45113,22557,11279,705,353,177,89,45,23,3] (unpack20 217 0x1fc10e0d8802bc01bc0ce6008f03b9502b8d87176fef8d3de22c00f00c581801c280462a34880462b3441b89148002010e0d895238e2ba3ef835c728d71db534e1ca35c001006730348f2e7383a885151691e378b008c540231bdc40e24737b9bdc5dbe56f79a8fd63ef83ef88536f7b83deea9808181f10a103a0e91c0718fd53b48e2079691e40848e6f7103891f9b03e73b03e8d2394dca748eed23bb48f2048e6f7103c6e91e4b3c18448e0118a833787f788da45e93260080337895fa3d2926c66f548140362919bc75319bec0d711ae000200c66f27ade303c7a71c0d7d1ae6cfef478d6767f7a3c64780a09e10a52c66f554592e337883712290004021c1b1031c7c715d4abc1ae3b46b8eda99728d70004019cccc71f10a11eb0c0bf) = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (cv w c12 (cv w c13 (cv w c14 (cv w c15 (cv w c16 (cv w c17 (cv w c18 (cv w c19 (cv w c20 (cv w c21 (cv w c22 (cv w c23 (cv w c24 (cv w c25 (cv w c26 (cv w c27 (cv w c28 (cv w c29 (cv w c30 (cv w c31 (cv w c32 (cv w c33 (cv w c34 (cv w c35 (cv w c36 (cv w c37 (cv w c38 (cv w c39 (cv w c40 (cv w c41 (cv w c42 (cv w c43 (cv w c44 (cv w c45 (cv w c46 (cv w c47 (cv w c48 (cv w c49 (cv w c50 (cv w c51 (cv w c52 (cv w c53 (cv w c54 (cv w c55 (cv w c56 (cv w c57 (cv w c58 (cv w c59 (cv w c60 (cv w c61 (cv w c62 (cv w c63 (cv w c64 (cv w c65 (cv w c66 (cv w c67 (cv w c68 (cv w c69 (cv w c70 (cv w c71 (cv w c72 (cv w c73 (cv w c74 (cv w c75 (cv w c76 (cv w c77 (cv w c78 (cv w c79 (cv w c80 (cv w c81 (cv w c82 (cv w c83 (cv w c84 (cv w c85 (cv w c86 (cv w c87 (cv w c88 (cv w c89 (cv w c90 (cv w c91 (cv w c92 (cv w c93 (cv w c94 (cv w c95 (cv w c96 (cv w c97 (cv w c98 (cv w c99 (cv w c100 (cv w c101 (cv w c102 (cv w c103 (cv w c104 (cv w c105 (cv w c106 (cv w c107 (cv w c108 (cv w c109 (cv w c110 (cv w c111 (cv w c112 (cv w c113 (cv w c114 (cv w c115 (cv w c116 (cv w c117 (cv w c118 (cv w c119 (cv w c120 (cv w c121 (cv w c122 (cv w c123 (cv w c124 (cv w c125 (cv w c126 (cv w c127 (cv w c128 (cv w c129 (cv w c130 (cv w c131 (cv w c132 (cv w c133 (cv w c134 (cv w c135 (cv w c136 (cv w c137 (cv w c138 (cv w c139 (cv w c140 (cv w c141 (cv w c142 (cv w c143 (cv w c144 (cv w c145 (cv w c146 (cv w c147 (cv w c148 (cv w c149 (cv w c150 (cv w c151 (cv w c152 (cv w c153 (cv w c154 (cv w c155 (cv w c156 (cv w c157 (cv w c158 (cv w c159 (cv w c160 (cv w c161 (cv w c162 (cv w c163 (cv w c164 (cv w c165 (cv w c166 (cv w c167 (cv w c168 (cv w c169 (cv w c170 (cv w c171 (cv w c172 (cv w c173 (cv w c174 (cv w c175 (cv w c176 (cv w c177 (cv w c178 (cv w c179 (cv w c180 (cv w c181 (cv w c182 (cv w c183 (cv w c184 (cv w c185 (cv w c186 (cv w c187 (cv w c188 (cv w c189 (cv w c190 (cv w c191 (cv w c192 (cv w c193 (cv w c194 (cv w c195 (cv w c196 (cv w c197 (cv w c198 (cv w c199 (cv w c200 (cv w c201 (cv w c202 (cv w c203 (cv w c204 (cv w c205 (cv w c206 (cv w c207 (cv w c208 (cv w c209 (cv w c210 (cv w c211 (cv w c212 (cv w c213 (cv w c214 (cv w c215 (cv w c216 (cv w c217 (cv w c218 (ce w c219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def e1 : tauLe cls 40365 248020042372256 = true := by decide +kernel
def q1 : List (Nat × Nat × List Nat) := [(40365,13,[31050,0,15525,15525,15525,15525,12420,12420,18630,18630,15525]),(40365,1495,[30753,15228,0,16146,15561,12870,14886,12195,17991,15300,18603]),(40365,1495,[30753,15228,16146,0,12870,15561,12195,14886,15300,17991,18603]),(40365,13455,[25878,10353,10686,7995,0,11661,10440,8646,13545,11751,11973]),(40365,13455,[25878,10353,7995,10686,11661,0,8646,10440,11751,13545,11973]),(40365,13455,[27363,8733,11496,8805,11925,10131,0,11661,14490,12696,14538]),(40365,13455,[27363,8733,8805,11496,10131,11925,11661,0,12696,14490,14538]),(40365,13455,[21153,8733,8391,5700,8820,7026,8280,6486,0,11661,11433]),(40365,13455,[21153,8733,5700,8391,7026,8820,6486,8280,11661,0,11433]),(40365,299,[20925,5400,8775,8775,7020,7020,8100,8100,11205,11205,0]),(40365,1495,[15228,30753,0,16146,15561,12870,17991,15300,14886,12195,18603]),(40365,1495,[15228,30753,16146,0,12870,15561,15300,17991,12195,14886,18603]),(40365,13455,[10353,25878,10686,7995,0,11661,13545,11751,10440,8646,11973]),(40365,13455,[10353,25878,7995,10686,11661,0,11751,13545,8646,10440,11973]),(40365,13455,[8733,21153,8391,5700,8820,7026,0,11661,8280,6486,11433]),(40365,13455,[8733,21153,5700,8391,7026,8820,11661,0,6486,8280,11433]),(40365,13455,[8733,27363,11496,8805,11925,10131,14490,12696,0,11661,14538]),(40365,13455,[8733,27363,8805,11496,10131,11925,12696,14490,11661,0,14538]),(40365,299,[5400,20925,8775,8775,7020,7020,11205,11205,8100,8100,0]),(40365,5,[16146,16146,32292,0,13455,18837,13455,18837,13455,18837,16146]),(40365,1035,[10686,10686,26247,7410,0,14352,11115,12012,11115,12012,8931]),(40365,207,[7995,7995,20865,7410,8970,0,6630,11115,6630,11115,6240]),(40365,13455,[11496,8391,26382,7545,11250,12147,0,14352,11385,12282,10821]),(40365,2691,[8805,5700,21000,7545,6765,11250,8970,0,6900,11385,8130]),(40365,13455,[8391,11496,26382,7545,11250,12147,11385,12282,0,14352,10821]),(40365,2691,[5700,8805,21000,7545,6765,11250,6900,11385,8970,0,8130]),(40365,115,[8775,8775,27378,11232,10062,12753,11817,14508,11817,14508,0]),(40365,207,[7995,7995,7410,20865,0,8970,11115,6630,11115,6630,6240]),(40365,1035,[10686,10686,7410,26247,14352,0,12012,11115,12012,11115,8931]),(40365,2691,[8805,5700,7545,21000,11250,6765,0,8970,11385,6900,8130]),(40365,13455,[11496,8391,7545,26382,12147,11250,14352,0,12282,11385,10821]),(40365,2691,[5700,8805,7545,21000,11250,6765,11385,6900,0,8970,8130]),(40365,13455,[8391,11496,7545,26382,12147,11250,12282,11385,14352,0,10821]),(40365,115,[8775,8775,11232,27378,12753,10062,14508,11817,14508,11817,0]),(40365,45,[11661,11661,8970,14352,23322,0,9867,13455,9867,13455,11661]),(40365,897,[11925,8820,11250,11250,22365,8910,0,13455,11385,11385,13005]),(40365,13455,[10131,7026,6765,12147,18777,8910,9867,0,7797,11385,11211]),(40365,897,[8820,11925,11250,11250,22365,8910,11385,11385,0,13455,13005]),(40365,13455,[7026,10131,6765,12147,18777,8910,7797,11385,9867,0,11211]),(40365,1035,[7020,7020,10062,12753,18993,7332,9633,11427,9633,11427,0]),(40365,13455,[10131,7026,12147,6765,8910,18777,0,9867,11385,7797,11211]),(40365,897,[11925,8820,11250,11250,8910,22365,13455,0,11385,11385,13005]),(40365,13455,[7026,10131,12147,6765,8910,18777,11385,7797,0,9867,11211]),(40365,897,[8820,11925,11250,11250,8910,22365,11385,11385,13455,0,13005]),(40365,1035,[7020,7020,12753,10062,7332,18993,11427,9633,11427,9633,0]),(40365,45,[11661,11661,8970,14352,9867,13455,23322,0,9867,13455,11661]),(40365,39,[8280,14490,11385,11385,11385,11385,22770,9315,0,13455,11385]),(40365,585,[6486,12696,6900,12282,7797,11385,19182,9315,9867,0,9591]),(40365,13455,[8100,11205,11817,14508,9633,11427,22638,10977,11253,13047,0]),(40365,585,[6486,12696,12282,6900,11385,7797,9315,19182,0,9867,9591]),(40365,39,[8280,14490,11385,11385,11385,11385,9315,22770,13455,0,11385]),(40365,13455,[8100,11205,14508,11817,11427,9633,10977,22638,13047,11253,0]),(40365,45,[11661,11661,8970,14352,9867,13455,9867,13455,23322,0,11661]),(40365,13455,[11205,8100,11817,14508,9633,11427,11253,13047,22638,10977,0]),(40365,13455,[11205,8100,14508,11817,11427,9633,13047,11253,10977,22638,0])]
def p1 : excOK cls 39918 248020042372256 q1 = true := by decide +kernel
def e0 : tauLe cls 40365 247059849714336 = true := by decide +kernel
def q0 : List (Nat × Nat × List Nat) := [(39918,6653,[28686,0,14352,15072,13914,15042,13776,11304,17526,14376,14238]),(39918,6653,[30432,16098,0,14946,14526,12660,11994,15234,18318,17796,15264]),(39918,6653,[31200,17586,15714,0,12300,15624,12318,14376,15300,19182,19200]),(39918,19959,[27058,12286,11152,8158,0,9946,10886,9190,13588,15044,12624]),(39918,13306,[25647,12003,7875,10071,8535,0,10110,10554,11568,11940,13515]),(39918,39918,[27397,12487,8959,8515,11225,11860,0,9508,14320,12936,15017]),(39918,13306,[26943,9561,11745,10119,9075,11850,9054,0,12228,14352,14331]),(39918,13306,[21153,9993,9039,5253,7683,7074,8076,6438,0,11574,11967]),(39918,39918,[20599,6289,7963,8581,8585,6892,6138,8008,11020,0,10859]),(39918,19959,[20992,6544,5824,8992,6558,8860,8612,8380,11806,11252,0]),(39918,6653,[16098,30450,0,14226,14964,11970,12570,18282,15144,17772,15378]),(39918,6653,[17586,32658,16434,0,13458,15654,13614,18144,12846,19878,20034]),(39918,19959,[12286,26200,10714,7000,0,8818,11024,11800,9976,14582,12300]),(39918,13306,[12003,27045,8565,10041,9663,0,11376,14292,9084,12606,14319]),(39918,39918,[12487,26263,8383,7219,11087,10594,0,11980,10570,12336,14555]),(39918,13306,[9561,20865,8697,6351,6465,8112,6582,0,6006,11280,11397]),(39918,13306,[9993,27519,12213,7707,11295,9558,11826,12660,0,14724,15255]),(39918,39918,[6289,20665,7987,7885,9047,6226,6738,11080,7870,0,10997]),(39918,19959,[6544,20782,5710,8158,6882,8056,9074,11314,8518,11114,0]),(39918,6653,[15714,16434,30660,0,12720,17910,15270,14088,11928,16332,18882]),(39918,19959,[11152,10714,25678,7738,0,11812,13418,8482,9796,11774,11886]),(39918,13306,[7875,8565,20535,7785,6669,0,10776,7980,5910,6804,10911]),(39918,39918,[8959,8383,20953,5563,8693,11194,0,6268,7996,7134,11747]),(39918,13306,[11745,8697,26979,10407,9783,14424,12294,0,9144,11790,14301]),(39918,13306,[9039,12213,27357,8625,11475,12732,14400,9522,0,12096,15021]),(39918,39918,[7963,7987,25759,11431,11855,12028,11940,10570,10498,0,13391]),(39918,19959,[5824,5710,21088,9310,7296,11464,11882,8410,8752,8720,0]),(39918,19959,[8158,7000,7738,20458,0,6622,10868,7114,10588,8162,5724]),(39918,13306,[10071,10041,7785,25695,11859,0,13416,11802,11892,8382,9939]),(39918,39918,[8515,7219,5563,20833,11243,8554,0,7450,11338,6072,8135]),(39918,13306,[10119,6351,10407,24495,11151,10602,11112,0,11304,9546,9507]),(39918,13306,[5253,7707,8625,20553,10683,6750,11058,7362,0,7692,8067]),(39918,39918,[8581,7885,11431,27763,15467,10450,13002,12814,14902,0,10841]),(39918,19959,[8992,8158,9310,28192,13458,12436,15494,13204,15706,11270,0]),(39918,39918,[8535,9663,6669,11859,18481,0,9170,11310,7926,6842,10837]),(39918,39918,[11225,11087,8693,11243,22111,12800,0,11204,11618,8778,13279]),(39918,39918,[9075,6465,9783,11151,18265,11094,7358,0,7830,8498,10897]),(39918,39918,[7683,11295,11475,10683,21271,10716,10778,10836,0,10118,12931]),(39918,39918,[8585,9047,11855,15467,23629,11990,10296,13862,12476,0,13279]),(39918,6653,[6558,6882,7296,13458,19182,11538,10350,11814,10842,8832,0]),(39918,19959,[11860,10594,11194,8554,12800,21970,0,9064,12862,11106,11612]),(39918,6653,[11850,8112,14424,10602,11094,22404,9498,0,11214,12966,11370]),(39918,6653,[7074,9558,12732,6750,10716,18642,9534,7452,0,11202,10020]),(39918,19959,[6892,6226,12028,10450,11990,18832,7968,9394,11392,0,9284]),(39918,39918,[8860,8056,11464,12436,11538,22375,12017,11341,13753,12827,0]),(39918,19959,[9054,6582,12294,11112,7358,9498,18562,0,7416,10924,8822]),(39918,19959,[8076,11826,14400,11058,10778,9534,22396,11250,0,12958,11270]),(39918,6653,[6138,6738,11940,13002,10296,7968,19074,11436,9636,0,8778]),(39918,39918,[8612,9074,11882,15494,10350,12017,23629,13889,12503,13333,0]),(39918,6653,[6438,12660,9522,7362,10836,7452,11250,18666,0,9450,9864]),(39918,19959,[8008,11080,10570,12814,13862,9394,11436,22360,13144,0,10880]),(39918,39918,[8380,11314,8410,13204,11814,11341,13889,22711,13909,11231,0]),(39918,19959,[11020,7870,10498,14902,12476,11392,9636,13144,22594,0,10466]),(39918,39918,[11806,8518,8752,15706,10842,13753,12503,13909,23773,11645,0]),(39918,39918,[11252,11114,8720,11270,8832,12827,13333,11231,11645,22111,0])]
def p0 : excOK cls 39918 247059849714336 q0 = true := by decide +kernel
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 40365 39918 c :=
  excs_cons ⟨e0, q0, p0⟩ (excs_cons ⟨e1, q1, p1⟩ (excs_nil))
theorem den {V : Type*} [Fintype V] [DecidableEq V] {w' : V → V → ℕ} {A : Finset V} {s t : V}
    {r : ℚ} (hw : Symm w') (hs : Simple w' A) (hd : degs w' A = (cls.degs : Multiset ℕ))
    (hsA : s ∈ A) (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w' A) (hr : IsRes w' A s t r) :
    r.den ≤ 39918 :=
  class_den (wf_left w) closed exc_ok (by decide) hw hs hd hsA htA hst hc hr
end D3x4_4x7

theorem den20 : DENH [(4444444444, 39918), (44444443333, 39918)] :=
  denh_cons (d := [4,4,4,4,4,4,4,4,4,4]) (T := 39918) (n := 4444444444)
    (fun V _ _ w A s t r hw hs hd hsA htA hst hc hr =>
      @D4x10.den V _ _ w A s t r hw hs hd hsA htA hst hc hr) (by norm_num) (
  denh_cons (d := [3,3,3,3,4,4,4,4,4,4,4]) (T := 39918) (n := 44444443333)
    (fun V _ _ w A s t r hw hs hd hsA htA hst hc hr =>
      @D3x4_4x7.den V _ _ w A s t r hw hs hd hsA htA hst hc hr) (by norm_num) (
  denh_nil))
end Enum
end A340708F

-- Simple graph certificates adapted from grigiq.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1cd6c54925c4aebf36d094ff4adbc1126f1ddcb/proofs/oeis-a340708.R2.H2.lean#L2726-L3297 (via LTS Wiki)

namespace A340708F
open Finset
namespace Enum

namespace G43333333333
def cls : Cls := mkCls 11 [3,3,3,3,3,3,3,3,3,3,4]
def K := ckG cls 6020 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,65984,263940,527882,4223064,4223065,2111533,1055767,131971,32993,16497,8249,4125,2063,129,65,33,17,9,5,3] (unpack20 1693 0x4e0070a11805c0811c33200dc48010e0d8801bc0ce608c02e0408e19904826cfc5347207f120d2890151a28ebf2a2b33d99f60840e1e9f2c57881f633427a7cb15f441e441f1e9e27a7ab15fb1422e628ebf2aed4cde6b3a847e2cde66e0eb3aa99b8d67d9219ce59b903afc4541ffc18fe1ffcd8c7fb037c4efc9cfcb193c58c7e2d5d5ab8beaf0ffe0c9e218ebf9d3950ebf1294538f101dcacd1273c6ab13d4b06b986645639ace68f26b1d60c1c1cd97c1028468c6302fd1ff8b33e082b1f781db1d160d16376f4f9b7a7d651604f06d9cac7bf30cd9997f02064231bb6926039ef2e72fd9cbc753915c77f73f63a9e48e8b11d579db27b8ad1f309ee39673dcb8e4182b1c9ee21937f18c7b26c60e72fb0f48c93063a03f5cd1e7908b0631ec42345ec68c6559363903052d656f015631cc1e830ab136f10cfc4b9f58558150c4df8c7251b135e0470cc8291a1df890484480abb68a608ab3db9db1935dba2c1cce5d9d682182110845b1f101dcac82334b91454b595bc0422c17a3e4d7c54e267e0a8469b4d3e4838a52c4805e8f14d87c840ee574a0772a0c0c0ee542300b81023866401b89008c2063ed67063ec10cde6b3ec10ab989a3e406c4614e5af5d0f83af1ad4269d3836283ef9868b3f580d8a420d8b4a0d886817fce1d09a334fa960d730cc80f4d7f8687b333fd58c75830707ecd3c8d8382050986bbc02130667820aad7053d4586f53573c11fcdab9e3066ea6ae7c99f9b573d651999beef33955bbe61ac916180c84d54786e6f9265ba8e2d67f8e3f24394f2e72cdb9bea71fce5a9c7f39745965951cc8e48458547863951f430dcdf24c36f62d67fb0c90e0a01f8d00f933fc1a01e6dcdf5c3d403c70e48e23523a2c7796af62dadf1ec41bf523132fe6591c9098e099790608c71ec433dc1af9a45152c3aeaf4836ab9f216496a66f808b0c1d7d73fc4cbd29067f17fe1d7026909a45152d5e906d573e40c14b5337c04586d73fe32f419067f17ff2bfeb20994314d259b279f8e76d4669f52c1ae61990d1e7e36dcf13a334f6271c4e6fac5a2de28b78b30feeb463cf89e3e221f8b30fd4d38c18b839a31c51bb99fd19a7b03663e68c62c5987f331f20a31785c77eecd389a75830706278f8e3678fa334e2f09e3e3162cc3f534f22de7669c4d3c8d835082098333c1a10079f986da63a66d04f2698fca09ecd30fb68278b34e30dc13c7f4f1f662cf86e69c59a7594b4ed3d79fc113c5889faf3fc2279b113dde9a3113f61a769da643ff7068af92fc78e66f062c7cf1da76983263d436f07017a86dfa1b7abd35e3561b7a3d3b8d78e8b074d9cf1e1bedc69d9ed8b15fc4d3bbdbd0dbc436f836fe61b78edbbdb843fb6c4cbf980be989a79cda621b7fb0dbec8e6d3596472699a64c720cb4c27a3115be86e438ebed3a520c110c79fc1af8d0f3f30329808e199052343bf120908900b69cabe29829cd264986672e412c022908d025f760178a67b58c9b892fe0c9bd26a5dc932dede97df3b6326bb745839a6e5c82e7282182116846bb00bc53044ddcf9683773f5b2ddcf664278b6ac99326f49a97724c9693773c1805e04bf6c02fc700faae6bf9326f4c02f525be52ff264dd64d4bb897718307cbce5c65fc825834627c589f16844364125a5c8a534bb6240c06966d84f5601ce1ecc039c3d4ac1700e70f52b8ad595c568caf52c0427394214f28e7c61cf25b8ae71f06ef1929ca72270e459040a8641352d9909f228a972d572af88e19836d67a95c85925936ab803e4136839c3e46b6839c3dd95895cb08da0e70f52b66d5657a96021164ced184a0b57eeda6e71f17ffe949fef94c6888fcf9c39064c1f81d08862b7b6245152c9a1839c3e4ae423431656acaf52ed821163b434738f8ccbf4c9f4582a6a043a63f170f471e49821a846c343920e294b12020a9c2651c61cf14c10c6ff4992642af81908d0ba51a0470cc8291a1df8904844817bec25f14c173b4e24df49bd26a5dc93007cc97df391935cd16599cb90dc820de504320882708a60847e96e4dd9ec75d8e13937593d26e326a5dc4bbd160e672e73f6821821108437e8a6095f4074bbcf7097c47d8f0f6380fb1e1ec72dc9bac9eb55f0e4c993719352ee25de8b097efefd264dd64ce8977183273bd3cb93f2e5a727e5c9f975f2e2fcbce4f2e4fcb83eaf9727e5cde4e8e773b272e0fa8b8cbf410cd7d182a0b13e2d08a41252f1f43712067b4b900bf54ae42c16976fb2017e9b613d4ae44be9b613ce8562572067e9d0ad595856acaf52c03bf6841843f46128bbf4a7e8c39e46de04ea6298c14e538489c39160103213b2080ba588e2451da58ae24ae40cc6963b836c2785725613887ef92b3dc43f78572570fdeecaf52c8704218f284dde0c39e4002f84a0cadb8a62a6a244d4f8b87211650dc0c1508f9ccae7b891454b1f3a33c3db71257211e5792b90b24ba6f9cde47e791e4ae420ef9c595a959b1a96029df3908b1977ce63e571cae4a3af0d7caf6f2b932ba529cbdb7876ddddb72dbac39df38f9c52df1941f38a98f9d408d6398903cde2e1c45083086ecdf38e47510e1b8f9eb4ea07ce2e1c7ce43724c1f3c84433a21832febbb065f914d0e40c14b10ce9b43a729cd8d4b01d10ce9aeadc4756e4a0c3a93a198e8732de0e1d10ebb510faa864c0821161d10c370c90714a58903bee947a0864bebb44ca38c39e2992d48a4c8b0e83d826240c9814501c0206421d7b7d920e294b1203a1d797d55a51c60a876d9d747d36861cf14c1075ce83d8916c7193865fa0c0ebc3ec118500fa0103d842f372483aa581d703a13b1408e199006e2400d8a9e9cc1f7ae4d30dedcb8362580d8a420d8869832eac0306be45152c9e9657d595f903052d573ab00d66f31163bc0d66f8cb83778c94e0ebd41a70f17be432c826509832f20276c8a2a58d47862c59adea09fc8479413f90b24b57a4b7f52dfe40d37a5cea5bfcb9c4b7f36352c053b4c45863dda8c3ff09c74f361ffdb32e2c3ffa52dc36d56a76daed4dda98a6b20ebc6a83517cc488bdf11430c183f33b6c7e788983f8bdf1a307e6986d0989809f241c529625d8928e41638ed1328f8c04f66853040f60989149814126431c0c869b64838a52c4cb1251c82c7156947a0b5c7689750d0a6081ec4824e93211602d882300c5260d04c700a1663ec9931c1c00b20e0d101c06101b8901954899e0d8960370d1942e90fbcd331e) = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6020 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6020 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G43333333333

namespace G433333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,4]
def K := ckG cls 1200 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 272 0x9c00e142300b81023866401b892625cc9225c02e0446105a79228989e406c5a02a126c70bc35c316ceb87044325d7aad9372c3ea130ad83c3d818306be4d894d06fe232a58219cc560f2036283af8304d16bf2b5e2106c4a506c52060d882300b8102c90f3c33229433223c05080dab788bcab7b22adc0a84dada89beab63915b822196e68e218102b0c10418a01295dc069939b64e2f2c9e58322f32712af1578221abbcd1cc57704940b00ab983cae2c108b9835a7d64e9b0e216b374d873049c18598985cb9915e82060ebd2b7e055849b97e35c134d6b262e044260aa530762a7a71641173c676b04339833b95ef2ec3ac4676b0373b973d7008110fb3b953818304b7bbd54e6eecddd976210eedb587635c846233b070081108861dcbdc61b433677410c0a843ba6554b02b9866427a60e0820a3c4c1b8306adf83c6c01428c2cb20442624380e0384982c2a96238) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1200 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1200 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G433333333

namespace G44433333333
def cls : Cls := mkCls 11 [3,3,3,3,3,3,3,3,4,4,4]
def K := ckG cls 11760 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,65984,263940,527882,8446128,16892258,16892259,4223065,2111533,1055767,131971,32993,16497,8249,4125,2063,516,1034,66240,264964,529930,8478896,33915588] (unpack20 1581 0x12088d2e4531a5bb06e3cc238f3890f15710de32060a5838bb1fb849c1b1a9602129c2de30e20bc68419fbc4833c87111e2e3c6833678d160897c464380ba9fb5386a629ec104642af11dc1161111ac011824c22a0414e2d87dc0118112145162846207c607b31a0103f6484dc64838a52c4cb0aa4a3d0423c6684a382e51d54947182e731a1dd1b4ed0a63b5096040ce24739302824c64c108128ce4037020f70211c1a21c9820a296e4198101380230080b1b15864838a52c484e154947a0866b89b5ec75f76853050e3066044302c68f068193041451dc85b1b01842fd4f81846017020470cc803712011840c7dace0c7d8219bcd67d8215731347c80d88c29cb5eba1f075e35a84d3a706c507df30d167eb01b14841b16941b10d22eda8cd3ea5835cc3324e1a371eecd0f3631d60c1c1eb34f2360e0814234c36fe08260ccf068410f5160d31f01178817c311fe463c40bcd88feb28696d96c8c78817bb11fc6c340bf66b6ce7db661ac916180c84dcda4985bc27b3b931ce7c62f8e5e775ceeaf8e9abccee4a3e6770728fef18e779e377c771af1d15c879633e592e83fc83fc83f8e58388bc5a2bf3972f3bbbcef445e8f3bae77990be6dbc5e5b30dbf1e5996ef2ecb1cb1832de5ced909dded8edd3db843fb6c4cbf98427b2392100784c720c21388c7213db09260f7cdb6192610ed008f407f19c7eece3f0e3f0e3f3734fc338fc38fc501f901f901f5671f83947d47947dde1d34fbf5e19cf86b8724613845e43918918c4721e5ce59eed07c6cf8f5f1b3cb37973976db6583cbd98daaf7483e415e8deddc13e83bd92e47ac8c443fd10fd9c9c8f76da39dcec1c908b1db44f7c90e031c9307b90c1af8d348a2a5cbd201ef767b662c11f903052cb337a422f874daf84378e165178b047e41bd8c72f906f1c6c72f1608f8397c809f48379bc10decf483780fb52c04588f63b38cbd0640f667ba0bf45917ff2bfeb0b3826509a45152c69bd20dcc22f022f903be8a1f27887caf4859259bd20684f8d9e7d799e36352c045861b238e9e265e9415db45917fe3657fc64affcc3684c0ca602b8d0238664148d0efc48242279814c14e69324c3339720960114848fb097c532da771f64dc49be937a4d4bb9260bcfb8c97de23e564e72326b91cd1659e6e5c82070f78d0432089420bc4533874b270e1e4c9bd26a5dc82bc117f9612f8387a3097c033d17f3dca0f36387bb26e2b84bf2e4cc79301c70f264dc64d4bb8977a2c19dfb937ee013efdf9bf7a6fdf9bf7a727b207d393264dd64d5fb8bf79fb8c185be4043f2023f93795c8e773b21b9720897813ffcc25fa0bdc01ce3871c60a5782982d08a4135a5c8a034b9714625c558b7152b903052c27898e2b70a5615895f308d33f34ceccac2b12b133b2e0d95856ccac2b5657a960211dc21e3ce3420c034f8c34cfc3a6725380bc65c79a992ea6298c14e53104644e1c8b0081909190476972282ba598e2b718cac4ae40cb696138b1c332b5614f89594e3595895c8590d2fd865c7b2b12b35c7b2b5657159b1a96021008fe50807ff061009fe1027fe50478cbc4771e23911f9cc6a63ba99b5376a629ac94c44244e1c8b04071e44e1c8304689c392601d0911f3995cc71228a97af9d99e1f6384614fc95c819f2ba30a7e4accaf6c49e1e7b9e1e3b95a95c85925937ce0f23b3c8fef23c95c8e6f9f4f0f4dcf0f36566f23a3c8facac4acd8d4b00eef9c8458009ef9ccae53e576df2b9bcaecf2b80f95c4ac99592800ff0a7caedbe573795c06ff2b9af95d9958958853e8395e958b2ba5036fe3b2b51caf4ad595d160f9d623eb7ce1bc11e6df3c37ce3e7223d07ce2a63e750220bb819c0ee37700503cde2e1c4428418a07ceef238e4711c0e47e61877ce0503e7170e3e7904983e7908862b7760dc645152e9a18ddf38fb8c83686ae223c75c640c14b22ad0c77bb907ba19343d43368720174366866c6a5bb0ee2422c09d0e1c45789b56e1bc61c55c49ab776add1ab71de3ee24a0c048f888e82f8077a0bf45844b7432687ed0e5a18257a1ccb78c10e9a98a1ab5310c53d8a1da1d76a0578c897169d0e581dd0c4108b08a886875dbb03774c63430230224126087a1238cebc90714a5890104b259d713d3e28e0ca3fb217d56b217c4a382e51c074aa4a38c14392cebab5cceb84ebda7685304ecebc25810338914990602e75c468a4c9300a0573ae2298c675e410e75c4633af23dc9ac9a824c64c3ae0801409e7928303ae029c4067020f700386dc01180080730277ea210bf6075c38e6ceb8b5241c41c713af2dff216075c0f30c90714a58901058e09475651e9c5da55251e8219ae2a8771d7c275ed7b1d7fda768531da80815e3229322c871833023452649844053880ce041ee0071a1d8d1e2c68fd1a3c1a064c0201cc020a28b003b8806e1980231b08aa82b20ea84690710202c3b8aa00c83ead80c21408e199006e2400d8a5e9cc1f7ae4d30dcdcb8362580d8a420d886913065e47b6c8a2a58d47a582f560be41808bcbeeac178117c8a79582fa21f221f5bee2c17c8592593d25bfa96ff206cbd2e752dfc19e7973cb9c996fe3a5cf16fe6c6a580776988b0d2db369e73c47461ff83a7ac47d63a7c4f7fb4ebcd8e9f07fe6c3ff2238997223c392daad4f9b42753f6a6ed4c5359075e3543bd45a815ce3c88bdf101c7a18628302ed18bd117be3641a61b42602b8dd71920e294b132c4947208dca717684a390e51d54947a08673884e91a41c75f86b5a19c75fd69da14c102d880865e3229c5412749804108b0880a71019c083dc3302c68fd1498040241264b881410f31c78c06b81e3508f0961468f598ea098e326ee63c012098f0e01414e31c1e5803700068063ec220520e51bb4a8469071146016210174620a324c02907769540190710218d80c203712032a9133c1b12c06c4365c4ca0c35d8d1ea3478c588d1f0d107deedb034834c3015c6aa03b20eaa00c8388008625c5033cca41c1b5413e) = 387789375930368 := by decide +kernel
def c1 : K 387789375930368 [33915589,16957795,4239449,2119725,1059863,529932,8478928,33915716,33915717,16957859,4239465,2119733,1059867,264967,264968,529938,4239512,33916104,135664420,271328842,2170630744] (unpack20 1068 0x29b196ebbffb7ef2fdce763b6737eb7ef2fde9b18b39be1b1b339be9b19eec64d8f58e1a85e6bb18fdd5fbd4ec70d77f1fbe0efdca75dff477ee73aeff0dfbe36355d8d5fb92613639f4ebe9e72319bf4f7a727e9c58ef4e3e9e732d8ef4ebe9c9b18b1de9c9fa7163bd3de9fde4cae46337e9edfa71aaf3e9eaae3e9cce3cfbf4e6fd38b77f6fd38d575f4e355c7d3de9ecd3c936336c6ad8e9fa787e9ccee763bc908b1676376c1c3760e6d83f339bc9400ff94d83b8ec1e9403df9459375e04631ee5b1ae1bb8d876e24992d8f5bda38abd9cf176f66e2fbc4db0787101e2ae24d83fb60eed83a360eaf60bc51c65bd926038fb7b01dec0f3dece7467cdbd8b7b1eedbddb7bd8446326f6d3b1db6318c277bf6f62dec5ee9bd8f6adefdbd8b7b01ded5ecdb18f70def60c7af6657231d37b1aaeaf755717b323be48458318f6a118e45152e5b1c806c7ee32e32060a59136c721176376c7cd8e41b6309d338b1e34ce267902bb1ab63d6c603b1ea5808b11b1e38cc1e8320789ee8cfd1628f109af63a24f971dc42763578e23c478f3c7d803c6414f158040c8488c7228a966d8e422ec6ed8f9b1c8182960d8e41aec64d8f9b1c8c6c6cd8e42c92c1b1c815d8d5b1936391ad8c176336352c04589bb1cc1e8d3c160f45de50d780c3ec7447e23c019f63a24fe72676366797cf1edc06301b858ace3cb0ae01189807423185220470cc8291a1df8904844c3029823339702290f336e299ad0b26f499266bd0e33e8759357a1cd0e24df49b8c9a97712ef458ef2abe6997deed41f92fbe9e417935939cac9ae4736460c1cce5c8201e101e8289e0c150422b6114c17336f4992600e79b7264df19c5eece2f0e2f86717c338bc4738bc3738bc1726e63c9eb9311e4c993759352ee25de2ee3063bcce4f736ecbe873795c86df73b272e412c766dd0719fc60a1cd66dc5305a1106de4135a598e04ae40c569663812bd604ae42c469663812b09c095c57ec095ab2bd4b4dc50953c18400cf8499298150c824a59b36f23d8cfe0cfe13812b8ae42c469722d9b712b8acd8d4b006de4719fc61282b9b724c94c0e864135a5c8a2a584e6dcc712c3319fc5719fc2b92b067f51c057ecac2b52b90b24bc66de47b36f230736e15c958ae37f857acac2b12b6608736e15c958ce6dc2b6657a960211646e6de98cff938cfe30941dcdb80179b711cdb92604bf9b7a50043cdb8ee6de9ae0b36eaa6339b7d66dd5a9a6ea7ecdbaa9eb36f0d4c1736e29d0531530db88810e00a070e2e1c83036f090939b70281c38b8724c140f0305421b790476972282ba598e3370bb90ff2065b4b09c016f8a69ffece242c8697ec0077800ef06c6a58084023f94201ffc184027f8409ff94064f9401bf941aff804fe43f911f9064386eebebbaeaeeb80d7dd72ebfb86d4c975309d4fda980ea7ed4dda98a7b044237005dc46e08b0440770061c0ee0830430e008c12628767b7cdcf8ce077120027cf6f960773dbc407b7a80f6f18a0103c1780e2607f30081e53c07028d80e40790081eb2103f5864838a52c48036e59cb36f417eaa58e5feca3cb36ecd0a608b3766de02057b3904ecdd9c5eece2f7631c9b3b3067f808970fd9210db850a0470cc8291a1df8904844ab029823339702209c2298ed0326f499266bc8bccb8a3935939c8c9ae4734596672e4106f31c68219044a157114cf6a932007fc870f29c9b84f27ae4d18e1e138e1e4c9b8c9a97712ef4588dfbc0efdd1bf7c6fdd1bf7d7278e4d64d5fb8bf79fb8c188f3a3e637c9bcae473b9d93972095794110f038e3048bc14c16845209ad2d1897112b903052cdc4c70256ec1b4ce256267f604ad595ea5a318e3420c81e27ba6724c94c0c848c823b4b31c095c8184d2c270256ec095c8582d2fd812b7604ae2b36352d3714234f06117784992981d09190476972282ba598e3971acad4ae40cb696138b1c230a7ca72b4614fa95a0e0972b52b90b21a5fb12382dcad4ad4706395c32b12b36352c042011fca100ffe0c2013fc204ffca0327ca00dfca0af20788f4e23bb88fc3c47019f88e447e731a992ea68d4cc75321d4c2753f6a6ed4c53182a62211b802ee240b8722c1101dc01871205c39060861c0340b8724c502038f6c5338ea05738f20027ce3c8170e2038ea038e4a0c501ebeed8bf162fc4702c5ff30c39ebe0501ebe2e1c3d7e407afac8321) = 388343846141952 := by decide +kernel
def c2 : K 388343846141952 [2170630745,1085315373,542657687,67832211,33916106,33916107,8479027,2119757,1059879,529940,4239528,16958116,67832468] (unpack20 688 0x204f2963c51c4c9898cade5ce26d3898b135893c3dc4cd7136626127f0843df0b723523a108fc4dc8c8723123188e43fb35fec9fd83fb67f62fed47fb07f6cfece7fb37f72468feefbe6477d8323015f96c4cd89bce27ec4dd8994e270c4ca71356fbd372312347f1c7e3e918137c513468d78898a35ec3899b1336266b89a31371c4c9723d6463f1f48d9c1df2a2653e5189889dbcd9d791cee760e48439e5092bc184870b8e4f9e5397945de5164110921c84fee43bbceec3e77879dc23d2324c590f2e13a384e23c270709d2784e63c2789e13847a472f6b8027ed708d48c76b94f09e48c93028fe1383d2eba5d1e971d2e3a5f5e979517c1e97d7a5c97d2e8f4bf3d2e3a5c9e9755e43f1d2e03e971d2fef4b8e97e9f4b8460bbe46118307918472c8e67dae6f6b8bdae11eee463a5c237646fbe771cee11b4e463a5c74b847a47b084e6407c908b090e42710921c7b2439252e45152f58004f12060a5bb003fe2c71216496ec00f78025f0035e352c04584184a100abe5002fe50033e51778ce26f31d44f007f89bc273cbda73cbe3cbe8419ecc33f0282e38973eb00a0897c4b9f19040a8490f228a9648776240efb5cdae04be242c92cdc87907bc8707d1d9f4739fa39b1a96022c2439b5c57dae3b5e83247dae3b5e8fbca2c1de4380dfc87016f3cbe3cbe848710cfd9c87028225f12e7e5c0282438973f300e8490e8ca13c752c1ae61990076306b1d60c1c1fb8c8d83820509b6398c0f1760dc6d81317c27882f158337062c7ae3b18a3f1630de2ed8c434f09e20bc640363471b719710de32360c42010913dd8dd803df1cc131b7c371b7e9c182ec6319b63f6c68d8d870d3e470ec6ed8edb1cc78d8e446ec62c72c6df1636fb36351b7cf76356c68d8c6336c7ce0f59c7a6c64ce3c836c7271c9738e2c72ce38b38ecd8e4071c176346c631fb63e7074d8c1763907bb1ab6346c6319b63900bb1a36318fdb1cb00d0815b1d161b6311e22c62bc460c220bb1d4ec78e4e4078cc33648b008190f36323b90e34a70dc477898f1471b71d711830147e3299ef74cf8e1af17712de3bbc498e73aae2eabfb8fb8cb8cd5702af8a6ebbfabaaf4eabc32308d48e8b29d5747919e33991e303bf7b239968f9864724200f058e4182d63e38c6c7d060182a15712639404bf830067e2c00af80b9f08425f13723523a138ad77f81d77f25d77f024f5dfed918bbfcb23123182e2baaeb3d575755c9d578deab9baaf2c8caaeec8eaae0c8c43fe53239bdf764718bfa468e04efdf9bf7f9dfbcfde5bf756fdc4c5f97ee6e20f925f3cf3659e473b9d83921157942338287e457058e4ede515c6671e19c7a1cf28b20a848a36389d83d162eec61b9cdeed8edb1cc6039cde30608ec60b9cde4d8edb18c73180e7379b6346737aca28ec6ad8d1b18c7ed8d1b18c78d8f66aec68bb1bb6339d8c9b190ec6ad8ddb19aec64d8c876301d8edb18aec6ad8f5b1aeec7a4649826dec7dbafde0cbebf7a4ebf784afafde63857fac8fa760e1b857e4d83c918027b07923208d7c49d7ef0bcf5fbfd857e081e467b857ecc8d7760e4d83a91e8ec1e9857eb391a91d05bbe01a791802f919b6f3ef72369c8c191ec) = 388482476277760 := by decide +kernel
def c3 : K 388482476277760 [67832469,33916235,8479059,2119765,1059883,264971,529944,4239560,8479122,8479123,2119781,1059891,264973,132487,33122,529968] (unpack20 1022 0x5409a313d4b06b98674e6c1810130cb8c807070410c203c618a6060c5c1f3132611c560d1c182603899308e26c338a89c8d8310804283c5d8f5c6b0ac6df4707ac4c470226138b636fc38304c471311c34e144c13113cdc1b1304c44db71b7c589826227ae0c130dc4dd83671ed83671c2738e6c4c1311390ab9c7662609ab1304e13870609f313d61c702c4c1311365c331304d5898270990e05898266c4c13b6260d08080bc7711831a7894e99f619b2040c849ae50279ae32e230600afc4da67e1d33bb8ee273c663bcce407898efdd659b2458419040a848931ca005fc18099f16025fc00bf813df167b7eeedfb98efdf877ee3057cb0f959f3b2c916106128498079849309bd86f1c711c3523a2c02df8bbcef23e77e7862be1a91891e91ec979a1062ef124c1ed423dcf6494b86240c14b222b80dc3b4ce267fdc6a5808308926419f8190850ba598a313d4b06b9866ce6c18106b0c807070409b85d8e6060c5c1eb1311c2c182f06238988e1a70ec4c44e46c18840138518013f08c5064e0e98984e044dd8183a707285c371309c66e0d89a342e226c3876268d0b889ac1a383a626ec30e1d89a342e2276c3b1311391b06a10630a31938c9c2308e0e989eb0226ec089c26ec7383e627ac38e3989889b2e0671356272847c26438a6262270e0e989bb0cb819c4c44f98662723b7831384f1896260c4e1387074c4dd821c5313113c62589831384e5806840455e0c65e2c89e6c336408190931ca005fc18099f16025fc00bf93017ccef9b9f2b2cd922c20c82054249728043f060007c5802ff367812ff1618f9d793df23073648b083094108110925ca0007c18009f166af2f780cff00d7e0c09f20be4de765922c20c2509300eb0909782c4c60af0589831359ee0b1306268c4c353e291d0327e2918918c090f8a46247a47b25e68425e0c222f09320c3092640f09dde775df3b8e77523a0057c979dc27ceea462463006be46f9dd48c48f48f673cd08309784e49842776124c51def9e184f86386a47401bf9cf0d70d48c48c6009fc5230647b25e68401e0c206f09307b908f6494b15c4818296cb87dc48592598e2470fb8d4b0106128499067e0642494b0dc3bb3903052cb34dc6b02c72f072f4dc6a580830b324c833f02a124a598e240c14b4dc18e242c92c7704b836352c04184a126419f81d0850a0bc442e4879721d589ea5835cc33220f21cddc7583c707cc4e46c1c102851c87030f5785c5e179785d071211fc707f1d9fc70dfe3efc73785e8305e0f1a1711c4c2710c03f8ecfe388ff1cda179135dfe39b42f2263062e0c1dc76771fddc710b8f0fa3b8eac4d1dc707f6cfec47fb3685e44e46bb8e3c3e6f0bae171e1f3df0bfb42e2c4c5fd84ff66d0ba89ac1a2f07a85c1e1776266f0bb0e0da1791305c113f9bc2eb85c89fcf7c2fed0b8b1317f1c27f8e6d0ba89ab1385c97c2e4389ce1751391b06a104135e43fb13d628707b89a89d0e0771386847e31386847889a0e244d1c198f21c1dbd5e17dc2f4c4cde17a1c4898ce25e175785d47c2e0b8edf4b89a89eb00f0bce1709f0bc31dbdd713d1dbf70b80e27385c44f181785cf7c2f2260fe3b3f8fbf1c1ebcf8f3f1c3713dc2e2262bc183d7921e643ab1331e43c89c88721c5e173df0bc8983e8ecfa3ef4707af3a3cf470dc4f70b889cb00d0821c87a2c81e4383daecf6be6fb5d6535c87dde43ecd721e73ee43cc33648b008190fb90e425e52779ac4c9898cd9e1b42e6389ab42e5b89fb42e2c4d654f1471345c4c17293cd71356261a9f09321fdf3fb8dfee1fd8bfb11fef27fb17f743fd830ffd83fb67f74fee48e1bb5e118918c18cfef5e4c7ca899b42e22623e6d899b1356263b5eefe38e6c8bb5f30c8e48459aee3971c941b8e53b0be2c2fd0601820b8483bca6ef0da1731c4d5a17262631b786d0b98e27ed0b90e262c4d636f05a1731c4e1a1705c4e1a17d626285d589865fc2639cfee37fb87f62fec47fbc9fec5fdd0ff60c3ff60fed9fdd3fb92377f711a91d07fbe0ae4711bb2388c48c60c033ffb5133685c44c1a1741c4cda1766262268d0b9ee260d0ba89a342e226285d589bbf8e3f1c4723151fc48c5daf770c7c9b42ea2633e544c27ca342e6c4c44c50b86e27659e473645daf5964724200f0b8e49725a8de3094b5ee38b0bf479e0b0bf4a418221) = 390395347337216 := by decide +kernel
def c4 : K 390395347337216 [2119876,2119877,1059939,264985,132493,66247,8281,4141,2071,259,130,1048,16784,67140,268564,268565,134283,33571,8393,4197,2099,525,263,33,17,9,5,3] (unpack20 1727 0x13801c2846017020470cc80371305033cccd73f06e640625c02e0446105a7914a2627901b9535cbc0e849b57b1e1ee18b67dc38321765d7ead9372c3fa130addbc3d8150c1af93725341bf88ccd6c10ab98ac1e406c5075f054268b5f95af908362d2836206060d8869108c02e041b01879e19934a1990753073c1a105b56ea45c1ab7b32adc0e871ade89bfab63995b832196e68e2181000e182050c5049468c7780d219f2d0cf57970f2c9953f1172645e433e4aba957832198ef9a39863bc0252bb80d32796c9d5e5ce5836ac9de4e4df4645e64f255d4abc190d5de68e62bb801941b00eb9bbdb25b760855ce6a3857f603c0d87f90bd8647460d87f3049d42ca3d84f0361fcc127561661616682f64845cd1ad3fb01e0761e42f60d2781d873049d585985859a0bd80f03b0e6093a85eb4c0c2cccc2c1b990c1bb6081508d57a75fd0761be7afc0c1578676cadf81d0b36ac99e30eff372fc68c3becdcbf1ad4269ac6d364c5c0c84c174a61a4e737396f36419734739c273e7f42f60855cd1ce753e7f5eef9c4f36f778b09fe0bd0bd84e71634f8927d0bd86e73c34f849c493c13fd37fb392fe0bd0b869f9edf6739c493c85ace71634fcf6f939e53bc9ce0c12f124f04ff4e782d42f62845ce673a3e4e0bc570feb0f8ec3c17a170e0f27b93e3b0e249f42cdc90bf17cf16097af2747257961ee4f4ec3c34f849c493c13fd24f8e17ab9df05e85a31a7c1af9e249e42e42fcdaf9eac69f90bf17cf9a0f08cf060978927827fb93c16a17b37739342bc24eac9390a7cb9df3247c170c2cdee7124f216ef7388df9b9d51bf17b9e537c493b3dce249c773db9e0b50b373d382f93cf2707c9ee4eeec3c34f849c493884fe8dcef82cd85bb5f3c493930b26be7e8d3f3c5e249c5f3c5b41e249e09fee4f05cb0b768578be79b42bc5bc5e249c793dc9e0b01c2c5af9e2de2f124e3c9ee4f05bb0b06e60bcb739c08190b39ce23ca1f8e1df76e5fdb9c0c150caf91e943e637d9b1be3afeaebfe375fe763ddbb1e6e1dfa6cef935f7ddafbe2647b372fcc8e3b9cc8e215deee943cdb1be23bafe2dd8f19e1df46befd372ff19d9f0eec07bb8ecf86767d287cbbb8ecf87377c7678ec7ab3fe2cdaf21df21eee5c35e2fbe1d9eabefccff93707c9afbf1d9f0e58f5323d5b97e6e7ddceaeef5ddaee7a50f9bbc7b9ddcf5e48ffabef8b84fe1b97e5dc11bb273c3193c193c193d9ce7d193cdce726f67bb7b3c4c8f76e5f939c193c424e79ac5ae63b9ce27cfcb8ccf9f1826cf8b170206423e7273c7cfcc96f9c9ce6570df2b8e57984e798b8b17583e702a12738a1939d4a1d8a9d1c96dd9065cc19deb6e85ec10ab98d06776d7bcaf72dd87fd0bd94cef42f6133b6746a49cdd1838a7ca32714fe85aba353b574721651ecf6766b92786178cee42dd9dd322fc59dccf7c3233c59dccf782e49c4ee3b53b50b1676cc8bf1dcec4ee3b53b10bd9219cc19daaf736d4761c9b742f60766dba17b06d33b21c939b0bc677216a772117f338bc59dc308bc08be3b53b50b0dcec873b13b8ed4ec42f669d8b69b6e85a36c858d96778cec4ee4ee185837347037681032166778dbcdb2a70305429bb40dbe6df033f75fe47bae4eebcbbae03dd759eebd3673e9cfcc79cfe763c763e658fa6cefb0f36793bae5d75775c9dd7e775fddd796647eaa713abe3abc273abcf754eed53cebf8b54f1d5e2757a9d5e2d53d3cf94e7578b54f339e6ceaf3dd538b54eee12f41d5386ea9d42c42d1858e07c182eeee1b5476f3680ed577663ddbbbb877793ddd6f77aa9d5ddcdd836cb54f0d53cbbb2ee4234873b9d7f8676739d90e763b9d8ee77ee46f0dc2d54cf25c2c370b3616423ea2d7cdffc10ee5ac1b4193cd9da36bf6d0ec6b508b5cc0ef9b557b8ce6dd82c5c081908d981dcbdce782bdd178abdd779ae002f9dcb9839dc394b9dec162eb052fc0884430ee5ef304356d0ece7cae2ade1c0ef9b760b17582181d0876a5fa9f123edb752c1ae619919e0707040a19d2d23c30b060e0e843c42010891e5e762953d182684fc3834707f9bd20c4fd3efa7a54f90af4bf4e7a71c213f3e9d509fe789e089f8795c1a356fc1e906f4979f4a9f201c7d9ea45f01f0b52bd1c1a979e0d0bb030614e91f6590321310178ed238c18d3a4729c8af77272ce748eb2cb1c906431e0a8448e455e0c65e2c89e005fca715aefe43aefe8e43cb09f2f60e48309424c83218c7f0eb891dd9d708af91ecebea58258fe422478a6c65d4b06b986646781c1c102846cbcec1b1e7c60d5c184f466f4828c77c2f6c227c753db58317068debf07a41bd0d86f079f561be433d0f5e381761be46c1a84105de900db2cf3a308e0edb41e91cf3bd0f48c78c7d219e05c79f57068d5bf07a40d67819e7965e7cb00d0839b56539b7659032130d22af0632f1644f3633e309f8cb7e3a721e588f963072c724184a08c7822124c56d0dc22f58ce536eca9da311b4de5ec1c8d2509320c8631fc9b640c96970c48586d2e1809c6a58258fd423408be1890b24b46d36352c12c7fa130329803fa9fc0571a11805c0811c332090335ab739795b168458da38904844834a240214d1c0607fec832e60d6d679acfb042ae62cdd1c07d5c40642cd03eaf298d6a11ae74f3043178b3f022908516944298ef0581ffb20cb9a34b2718de2c0ff930fb09a82e4c3ec10ab9db5b59e6b3ec36866f359c66eb59f67b53379ace4d0b3799b93aceaa66e359f62845cd59b98f05f571019084ea189dead5c5f5726a74c4ef56ae0fab9b531607f8b5707d5c0c135c21bb5cb5e3eaead71f86d7cdacd883e2d5e5ac1f5714e9b5aa9fb6b55396bdeae2a6358866b9d3cc15265bc193593178b3f5804521990d5266bc193593178b3f5832089431452522214d079b20cb98356e4d64c66fcd98df261f6535261f60855cf5a87268e0ef59319bf36637c987d8b3a2661d9a02afc694c3ec96a1b35e055e53a87930f0d5346c2af02af6dd1330e8d035ac2af02afe6866bc2750e261f62845cc1ad5e7e579fd9a8383e579f0e0f55e7f64341c1f0ca8f8e0f95e7dda1383e383ddaf3e4ba551c1e2bcfece6819c1f2bcf86e954707c9c1e2d79f01d135fa395fd523383c383c5caffa707aaf3fcd5352f3fb24339835b59e6b3ecd43379ace3375acfb04753379ace4d0b3799b93acfcd2a99b8d67d813a166f359c3752a66e2cdc5d6701d0c67ab29fdda76a4f8b37166eb59c974a829bc59bd59f602ea6b3cb58d0bacfcd10e85a5ace13ac69dd6706e6fbc10190c0e83e3d588be2f8bab6ae63a9aa987c7b3117c9f1746d5c1753130f71736d5c0c1001f0c339fc3e3db750e71786a1c77e2e055ed5e777c5ddf962f8dd62f20df96b57833e3c97117e19d3e3c5edf173620f8b5756d5e5a9c339fc39fdda8735ce7f86a64ba9db777cdac5fece7f46a64ba9eb3e3c988be1cfe23a8725d4d54d78beb39ff9a9aa9a36aef3a9a987130f71709dabc339fc297dda87e673fa987130f71726d5e0c1d61c715c8af0deaf09e2b94f15cd76ae8e2bbaf15cdc5701e2ba4f15c3a7f4e9fa2ba8fc5c107f441f9ab80ed5c8ae8cf7f22b90f7d33dfc678ae4e2ba38ae003e7bfeb8ae45721ef967bfaaf15cb73a7c87bd1c51e1d3f6ce9f4715c8ae2e28f85f8b84e20f8a478ce7bfc3107ddc5716aeadab915d54c8af8c243b58ced70bb5a36bc9dad276b6674fdc5c013dac0750e33b5feed6319e03a8736d78ba87244f56a1c3a7cb750e71716a1c78b8067b5aaeeefe36bf5dac633d777abf976be5dac5346d6aa7edaf9a9aa9ab6b09d4e1a9cb6b1ae433a7982a4ce783268bc5935de6c8b3f580452198ed52613cd64478c980f0223fda8766a1d64d5784ba87d9167eb0641128662354982f027b319358ebd9ec8b3f5830b3108843311aa4d278326a3c5934de6c8b3f58329305a1105) = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 11760 [] c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (ce w c4)))))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((11760 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44433333333

namespace G633333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,6]
def K := ckG cls 1728 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 232 0x4e0070a11805c0811c33200dc4c82489700b811184169e48a2627901b544dd84baf30adda0d7c9b129a0dfc561583c80dc8c25af836252836290306c411805c0a890f3c3322943322e028742e40930ce608865b9a38860412182083140252bb80c4d938322f32712af1578221abbcd1cc5770495401573dc2197359b965a6c39824f216626172e641d040c147a56fc08309372fc6b8269ad64c5c0884c154a60ec54e0e2c822e7a76b04339c9dbbb0eb099dac53bd649f99dcb9a3804088619dca9c0c1823bddaaa717764eee9aa72ec421deb6b0ec6b908c26760e01022110c3b97b8c16874cee82181508764caa9605730cc8ba60e082083c0c0b8306adfce11cf01424c2cb20442626b8ee0384990c2a96238) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1728 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1728 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G633333333

namespace G5443333333
def cls : Cls := mkCls 10 [3,3,3,3,3,3,3,4,4,5]
def K := ckG cls 6552 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [128,258,518,16608,66436,132874,1063000,1063001,531501,265751,33219,8305,4153,2077,1039,260,522,16736,33474,66950,66951,66952,133906] (unpack20 1577 0x252c12e6199008158460ddc1830a260e08198545070e0c9826060ddc1930a260c420961461408f074c0ee0971ae0c0712c10e0178325c10e1d700908314770616f2659026c34270606f265902ac34b7060ef2659032125394970652f1b784bcbde4c07935f2395c916191c9061284d7094a018221204f2893c19e3cc1e60f0007e01efc46476c8d99189191623ca0f9a9f239b3af36f2b9983920c2508b0173ebc3ebe81f5f0542421e50078321798bc2de50f0077e10423e4c05f24be47243e59e483094202f00e7e8073f073fa151494b50301a59305b894b0128ae10b7d060b27cb27cc50850b0cb29609730cc8040a137d13efe8307074e1ba8070dd5da7183a7066c2b3efe5851306210230abea827072fa4b821c0b1ccfbfc706a27bce538b1afa09080df696e0c1de4cb20443afa3292fb32c819091623e88e32f8c973df71f665afd182bf7df662e5df61e59f7df4ed95791c916191c9d2508b0b7e92940304427488bca26f0644f000fe52f2a780ddf0003cabf22c7769cb4f0ed3c3b4e23da761ed38da7ad3a2f69cb4e43da70769e618f9d7931f239b3af264a7c8af920c250913c252813c37039f19073fa13a0cbe4c281925cbea8f7d94b46094a6be80e32fcb27cc509d0a8cb29609730cc8040cc23060bc1d30a260e081d8545076e0c0712c0c1ab8396144c188414c26c02f064b821c06e21c186e0f701b835c02426c52dc183bc99640b30d0dc196e4cb2065868ce0cb726590321210f2803c190bcc5e16f2879329e537c8e57245864724184a101784a500c1109117944de0c89e001fca5e54f01dfe3323e646439189191604f95df2c3e4736517c9925f2b9983920c250913c2528139f5e1f5e320a8485bca5b83067953c0de1af005be102afe4cd79a791cc3cb3c9061284f709455e4a87d21c039f988c2a282d2d40c56966c02e252c04a3af2813c986c2a28cd2cd850311a5c31cc4a5eb04a3cf290bc990c2a284d2d40c46978c4a5809449e52dc99a1d2fd4f81846017020470cc82404d4adce5d56c52113b68e240a1120928901510a62e0303fe641573552c47ab11f30521df21df2c47c8778b11f30422e6aa6b3ad67982866fb59c66e359e60a99bed6799b8d6798a19cd59bab80fab880a849aa8383a0e2d5c1f57283ca6507661d6b56b87d5c9b5936b56bdeae29936b56b9eae2a635c19ae74eb04aeac64c64c5e2cfcab02250ac06a9337064c64c5e2cfc65208843144a510a7315d66415732a0d039316637a9879828681d4c3881e62b5a61e57b5261cda8c3cc50ce72a6b3ad6798555a99bad671611fccde66e6eb38b5337ab3cc103aad67075c6aace6ea8eb3eb9935d440542285ea8dab82e31ffb18fd1ad5f2c45f0631fa318fe6ae6dab82ea72a6ad4dda9fe03a98b5326d5c54f5a07103c61c176ae261e30e0dabc1828c2aeaad72eb2ea4bb590ed6d3b58a6ad735283a35316d7aea35a8674e5561b549e3832643c99167e32904421582d75193192eb322cfcad160a422d293529609730cc9c9830205093a831a3bfd076e0d46a07183a7064c2898310820d3aa8075c689dd8270754087e189db0226cc010f88986e01dfc44c087e13870657189a801ea227113021f84d43baed4087c58995762609080a929ca4b832979b01d3719e9bece791966c9061290408848b11d44708fc64b9eeb8eb32d7a8c9755cfbaccb2549422c02ac24583d88f51c3523a0cd7549eb351c3f752a065e4c8cac918b8b926f6b95854720eb425017a9160f6212b3d9152ca830a06496a1dd618675f7594b01525092e528560cfe2e7c61502a12a164b4eb29609730ccdc983020f6136060c1c182e10fab0a260e081d840702c50653c184e398183f707cc2898310829849704381621c188e10f92e03708c21f9087c570ac21f1de0d271cc1ce0878315c2b087ce70ab804840409e5127833c79319e4b7cac33648300815090879401e0c85e62f09cc791966c90612904088488bca26f0644f000fe52f15c879e7999648309422c030c2429e5057830578eb843e07bf148c8003f023523a0367c08d48c23464611c91a38af27be4cebcae48b0cabc908ae50883c214f094a01834c24583bcf787a9c5ea711f538ea7523230f05ea7a1f53dbd4ecc8c48e808ff01ea767a9c27d4fec8dd91c91e382e7b8cf3de9cf71dc8da72386462464584f71c82f3de84a04f3dc8b09eeac245893bd83c315f0c77c323ef29e1d007fe5af872e6b7ba9dec9ae137bf6f69bbda4e8e7ace8e7c37b06f64def5ecdbd938b936f6655e4de45bd88f92119ca106784583de848a966c28a0a5d30a0649623805c56e252c04184a10d784a002fc10dfa28f078f3c7980c0c020542454b2ae1820b82e140c92d423ab11e83ab1eeae52c055928459aead57ab252803bf560e0b9378f3c798229d58c2ac0c848a9623851414b05c28192598e35831c4a5808309422af094023f86d0df2686fd2778ee030300cc331b01899a10a0470cc825121df8902844811d44b046e9bc4de69bd2634dc8b0de54aaf5c8c98e6832cce5c40e412b9415208a9844b04abd4591be4c8dfb64dc9c98326e32625de2ef418b947511e9babc9baa3932b65733272e0bd682a04f512c14844a08a960eaac2818cd2d443a895a8a752a063e0caca932b94b02bad094d7505ea40de0a742b29a89c39061502a12aa090d2e985143697ec2818ad2cc7023855c4a5eb04200f284c9e125784a51b718fcd8c7e6c63f063f670875336a629cc10ec030420c103c1d811ed03c040e45822d806244ca61520e254b120275928f41511d49ab651c1d4da12c46945264185410c0300c0240b8a41fda) = 761014517760 := by decide +kernel
def c1 : K 761014517760 [535628,535629,267815,66954,267820,267821,133911,16739,4185,2093,1047,262] (unpack20 992 0x7d4fd42300b8104cd0f3c3324943357012104add9032116e68e040a10a0b650485d88645c48be917b2a55c0c861adc983f2d6c1e5732b63955b15b82a196ddb4702011c3040218a08650486189645d731170645eca95702038719175660f8b307e22f6c8b93c93c8917d22e3952ae255e0a86dade35b5660fc983ead6c9e5732b6b955b15b96c422115b56d1c080470c1012e1108208940eca0909ee0de49917b2a55c08ee1015f46e4c1df21c8bd3cdbcb346e0d1b88f92645c72a55c4abc1007f0e4e45c8743fd3743fd0743fe591705f25be572a55c4abc55c4221c6b7cbad88e8dd375b75d52f56b7ef28be556c56e5b95bd0ab68e0407b860811708840d38412106941300b37399055b9db803c50b02c42e60851b9d3833cd0b02c42fdcd0b02e42c0b82e62855b9eb8a3c161605885a2f09858162c2c0b82ce782c2c0b561605e858168c2f5cc8040cee1820402bc221020bbe102cc20dacc76b06d6abb5b36b21dac6b108d7358ca4c98b8150850b2598051b9cc82adce9c19e030b82c42e60849b9b39ee030b82c42ddcd0b82c42e62845b9bb88bc661705885d388c2e0b061705f390c2e0b0617a168c2f5cc8040d8e182072708840815784082df860b30eb590ed61bb582ed635c19ae6b1949931702a11949931702218a154b300a3739905db9eb8a3ca61621730424dcddc45e00e162174e430b061705cc508b73770e79cc2c42f9cc6160c2e0b971d85830bd0b4617ae640207d70c102017e11081026f08107af0c1040f0c186186d673b590ed60bb58d6a19ac65264c5c0a8465264c5c088465264c5c0c842e9660166e74e4c82adcc77805c85ab82ba3702dd85a85cc10a37301e01721693c02c070b02d42c57805cb0b02d42e6286db9aaf00b90bc719a37668dd9746e05b4e1605a85d4f00b71c2c0bc61605885f3983a3702e770b368dc0b5dc2c0b7dc2c0b5617ae613c0206870f346f040808f844207070d346f4d1b804fa3775d1b811a6f0c858160c2c0b2616060893f840b50b02c185817ac2c0b50b02c585c182443e102c585816ac2c0b19c2c0b50b02c58581673858164c2c0b4616059b0b82ac24dac9b5dced60dac9b584ed62d1b90e8dc9b5d4ed613b5f36b0ddada746e35c11ac5ad60ca08f037863c00cf8458317162e3008150ac19411e63823c91e1160c5c58b8ca4102215832873c15e10f012fe1160c5c58b8ca2c032158328ebc226f28059f3678458317162e328b280608842c58a4672dbeb9320ab9d19cdf3779e485cc6dedbc8596dd5c07cde79baefcdd570b07cdcdf37c6173cdc42e62867359e33c85cca719d5f3717cde57e6f2160f63b3d8e13ec73638bd8e8f639ce164f9b83e6e21730d78cf2168bc6757cdf79b86e1646798ceac2f5cc9ae338102a1cde3396dc17b6f1bdb7076dd9db719edbf3b6eec2d585930b030707082f6de37b6e0edbb3b6e0a5f6dce7b6f6c2f985a0e166c2e9858b0b830459fc30edb8087db7f6170c2d870bb6176c2cc70bc6168c2cd85c15082f19e378ce0e33b38ce43c6795e33cb0b4dc2db70bc9c2d470b19c2e670b008f0b75c2e770b9dc2cd85a0f19e42c378cfa162e339cf19c5858110c12338b5919d60ca1cf057843c04bf845842fe2c5c65208110ac233b3d8e3b1c0783b1c3798e0067c671719c478ce458467162e467a2c0321233a943b153bb9320ab9833b51d7bccc9cef4efd9dc76139dcc108b980e7731b73b93bf6761dc9dca8fd33b996cee59d8b3b98a19cc473b996b9dab3b09cec3b0677159e139dcc21ceed9d876ecec673b98439d82e761d9b3b05cec073ba677ae7ce0102a1b9cec7754faa9ca754f2a9ce754ead538eea9c05bd5381820bfe186a9c5754e02fea9e0c10e2f0e354e14fea9e0a84173b93b21cec073b11cec757cec973ba676acefd9dab3b022182539dab3b35cec773b15cef873b75cedfa5cedf9dcedf10bf3b7c19dbf139dbeeb9dbf38be210ee1b589d96ed61d8d7a1586cee5ef8e0af721e439939de33b25b8013e760cece73b7677cced9cc1cecb73b2676439df33b18040a8561b3b97ba382bdf1c670773b22b9839d96e764cef99d9b84b9dfb3b194820442b1d9dcbdddc15ef8e339839ddb3b22b9bb9d933b21ced59d933b371473b01ceca73b1945806421d85) = 962072674304 := by decide +kernel
def c2 : K 962072674304 [4208,4209,2105,1053,527,66,268,269,135,17,9,5,3] (unpack20 1190 0x4e0070a11805c0811c33200401ef6cb8f7a10024fcd97d089544b8993e04480435c8e7d747e74e0e7528a7ae241397908a2dbd4224125120d03120475d732689700b8146a5ed47bf31ef3347bc52294438fe412882d3c915450f21b505432d08443ed2860e985e2d6e56d56cf908a5b02a1105929b40642b29c5ad7f5a7022c26f0e70c5da7a4ff9c35b4e0f0cc35c382a1b0c94e2d8ad8102a1253cf64a7665032159b16b5fcd9c0a30c3447e9a23fa88f8b671609e04ea09e08309bc37786ef0e70d5b383c330f70ec31c310884de18b71bd66c41efd04f3c7178e25df930cad8cdcb72b62b72d8977ea196c56c081561155f028c23d81822f64d8969b837f14c82ae67654c54437980d4c50ce6a617900a84476b6e4dccf9733c54e0c184af8b5f3a1452514c82ae72a66a9821173953354cd5314339a985e402a155ae67ca707422dccf9733c54e0c184af8b5f95af50cad78862894b0188181a32cfae64d12e017030d037b51ee0c7bd32cf3347bc52294aaaa659d9c47059a5ea59d98e7ea59c47b8b1ee0ead196755558b34bd4b3cc2ac5a52cf4175705c4b3a8f7363dd19673694b3cc1694b3c39fab1cfc4b3cc54ccb3e9678b3ccd1eea5245105a7934a456a0a84acb5207f627fa860ab42bd7426eb2b72eb2114b6054220b2512ba81b61826c2cd54fa659c596710d30cb2ce8cb3832cea1109b0e3d9871e071eac38f461c7a30e3c05fc22dde6ee8dbb8156177a9c27d4e0f53c88783443ca7d4fcc5dfc7a9d1b7716ee8dbbab77a6ddd5b779d4fba9ed4eba9e0930abc329f0c5a21e83e1a0f866bb77478661b3c3b0c70c422147876e0b905e2ce4e0b8b173c4b3c59c9c17d6ee2dde6ee8dbbec17182e4e0bcf1e82e25dfa30d35b12cecd6c4b3c59ddad8b779bbd36ef2dab5b15b96c4bbf50cb62b6040cb093dc0b308f60608bdc3ab10cfe08ae110cfe0c18b15d940c849b8759b38190eaf52769cb4e6ed393b4f0ed3acf69f5b6721db3ab67904f0d03e304e209c422c2af0e70e37aa3c356ce03d670d1d6c31c3275dc3d0a3a82f360bcdeb04ecc138bc7d78e6c32b64da3a8adcb66eb2b7a115b0205424bd442055847b032126e4b06fe545320ab99353067530422e60d4ce685829f30675314339835339ad54d4c86867531da69d6b9900a8427529c151c22a706c70c150c5afcad7a8656bc43144a514c82ae6541a9824681c40f321a19d4c50ce60d4c2acd0ee11fcc06807aeb9900a84454e718fc54e0c1c7587582a18b5f2b2b5e2195af908b4a2903fa9f411805c08266879e19924a199b80908256ec81908b734702050850494dd412106219170645eca95703215705d5c17a0bec171cac17182f0542ad6ddadbb5b95b5caad8adcb621108ad9b68e040ac255c1002e11082089412ca0908b033d56ab92645eca9570321d7545d1b94e56feb22e0e9bd4dd1d37b74dc46e200feb22e4f24f28f22371007c51b9322eb952ae255e2ae2110c35b47595baaaba375705e82e2371600f905dd803e2371007e51b8346e0badae69d4a6f200f8a37279dafb46eab6565b95bd0bb68e040a12dea2104b0d525d1b82420d280acc024dce64116e64e3b930420dcc9c771dc98a136e74e0cf0185c16217ee030b82e42e0b82d178a17a137c166c2e0b661705a30bd73201026b860816dc2210207be1032125e83d41c5d0729e83941e170eb584ed635c19ae6b2ae93262e05423293262e0443142a9660166e7320ab993ad382e481e9a0750b103fb8cc2c985c173142adce62bacc35eaa170c23f7617059398eaa172eb0583aa30bd7320102a125eba81dc740e2103075d637a8af50321057fac1830ea8dacc76b57556ba751ad4335951949931702212b49931703210ba50ec54e4e4c82ae65459dcc53b103ccd3b98a19cd4eeadba9590b985519d8137c85c11fbb08fc08fe1858137885cc0ee1d51d4ac858d64efd9d8771d81378859ba89dd3a958ecaab0bd7323ba8102a10ec37aadb71dedb88ea9c1aa7140e207861604de2c2e0c136157505ea035f5153e3a93acaa72dd539ba8aa705eb2ea04dea1604de0c2c09bc585ebacd409bd5859536170542a7735abeea1d8d704a8b595582772f7d82bdc2782e433b22c153f162e3290408856076aea2bdc602f55703b47529ea55615162e568b00c843b5295d3b94b04b98664020508babb83903c3839831080d856aa09c193a9304c1b18c77f27074eaa01d71a27762dd417a824201ad260c05e4cb20442aea3280bd6659032122cda8c2736b6eb325d4623af3a82f172b0a8e4a92844700e7e8560884ac2df8d464963551ceb2960a50ac6dfa84a85929500e03) = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6552 [] c :=
  Cov.closed (cv w c0 (cv w c1 (ce w c2)))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6552 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G5443333333

namespace G543333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,4,5]
def K := ckG cls 2016 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [32,33,17,9,5,3] (unpack20 661 0x4e0070a11805c0811c332005207b90a89089444b8993e044804ad72e8fce9c1ce2514f5c48272ea1145b78844814a2412062644b99244b805c0ca17b663de47bc520944169e48a22879154110aa10c1530bc56cf508a5b022110552aa02a159b9b381361d6cf04433874dc5dfa845b15b0206423d81833d9362526e0dfd54117354219cc4c2f20110ca53830412be2d7e56bc42144a500c4ac0e5cc9225c02e045a17b11ef0c7bac91ef148255681c27047bbb1efa962a5923dc4a48a20b4f249480d4110ab42183ed685dada8452d8110882a945a028c3079844221161c78b0e3c0e3c9871e4c38f2dc337726ddc0e845e19bc347860dbb836ef619b6ef386618e1c110ce18b5b95b96ef37736dde5b96e2efd422d8ad81024c23d81820dee0cfe0c10b149940a84dcdcd9c0b2e1d6ce0bb6716ceec13882782a107878f0cde180f864f0cc307873868c2ee6d5cd8b04f3c7978fa155bd9b96c1adaadc8456c081c6182041847b02a126d4b06fe259045cd52c54b04339ea58ad4829eb11a0dd4b9900884da94e08ce182218b5f95af108512944b208b9ea59ad2c10ce62962346d2cb6a5cc80442ed4a704070c110c5afcad788656bd422928b40c411805c08164879e19914a198b80508156ec81508b7347020108502328142a0d917922f644ab8150935b26b6ab63915b96e08865b16d1c081d860820c502b281420b81c8322f644ab8181c30c8bce55e419171c89578abc110c35b69d6cdadbbcd3c8adcb6ab72136d1c08358608087081420928160106e6b20eb98384e2c108b73572dc10b02e0b01e6858160c2c0b26172e640204070c1036384080e1d6d635c11ae6ba2c98b8110850aa558049b9ac824dcd5cb70185c16b0420dcd1c01e2b0b82e1c46172164c2e5cc8040a0e1820687081a9c305584476b76d6358866ba2c98b8110d164c5c0a842c943b153ab8b208b9fb3b584ced60867393be6bdd60ae76b319dd33b86772e70e01022119cec1754f4d53818200fe1b6a9e9aa7b9d53c1108760dac9b5cb3b0ec6b908c0ee5ef8e2394cee80408846033b97bdb8ce1ae7741805421dab2aa5815cc332010130d068e0c42c1c102b088b7060c3b14e0dd8f600a1052dc59640930d29c59640a8486e50778ee7b8b21e4de49422b8073eb243492dd854b1003c) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2016 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2016 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G543333333

namespace G53333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,3,5]
def K := ckG cls 640 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 102 0x4e0070a11805c0811c332004a04b0971327c08904a74e0e78a29eb898084b6f120128902818950ae64512e01702aa7b363dd47bc5245105a7914a415060ea1627fab088452d818220a25d404422e6e6ce07422f0c9e184ed9c58456c1cd9b5b02045847b022126e4a219067394329a57320182ad06e1) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 640 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((640 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G53333333

namespace G4333333
def cls : Cls := mkCls 7 [3,3,3,3,3,3,4]
def K := ckG cls 231 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 44 0x4e0070a11805c0866480b47009402edc332450cc82061990035c84431612f09b2e2176144b830802c56606b5639c1cea5822b8) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 231 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((231 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G4333333

namespace G44333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,4,4]
def K := ckG cls 720 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 155 0x9c00e142300b810cc821453cd1c453814a006edc33209433228186643006bd0a862889782abbe2aefa86423577e577d422584ba850a81b2e0bde093f597508b04ecbc89726100512fb03079ac60f8caac73cb1cf4dac1ce259eb88408d8d4316de3185009443a2c8b0a862dbe08840a50481e85732289700be8547b85209776c110bf58f718ad0d98f77725c229486036c30718543cd5b8b09b5b50cb6060811085365022126cf7dcdb39b08ad9362f435b87808849b928117331380c7b715cc86022101f0ce1) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 720 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((720 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44333333

namespace G444333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,4,4,4]
def K := ckG cls 2223 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [32,33,17,9,5,3] (unpack20 544 0x9c00e142300b810cc80c48a79a3a8a704940addb86645286649030cc862a01ad586431544b9a12bffaafff2100861f7eabff8872190abffd15787dfcc55e4d7ff97ff90a9612f09b2eb65e42690b65c98c7849f6765eb2f2110b65f72d974765f44b817780154a007a727c07197cbb5197e9dd832f8ee58f9b17fc197c5ac197c596de07ad8e71dc738d6a39fde073a967ae65093165434fb218b6f109d8a012a8408f0e4426f4862dbcd05420928340c006707a5cc9225c02e0c323dc291d949c11ee2b8f7a71648f78a41283adb930473f15c7bc388cb0f7701cfd183ffcc73f963dddc2ad1b91eb067abf7107849290080e1822159ea4c2ab603d5422dcb60442142a94a810dc304170884170c4e1661c705c1871adc865b022103040a842c949d40a87d869e8eab83aaeceab82f55d5d57504e04a7083aaeceabd2f55c6ab9b0bbd4139b0bbc413c1034f0e304e8c13c827861582e0c34f20bb382e8e0b88f05c1c17161a784e1a79b82e305c0a840d3c56f5869f040c1861a7815081a793281509b9bf7516ce03d66ce03d40a84033eb2d03c851d4079b5de6c1995f13995ef3995e3372d03ea070caf8736ae6d1cd9366e6f42ab66e6c5b15b9aaad8baa39b26d66cf75b0204432ea05424de94a8157318ddc16390f1608673592c7cd838b90d8e5cc831818205422bb1f363158f03060eeec683aafe6d6393147e147e42558c603d5884630b2502ae74e1baac822e65437843c973201109502a1ddea8d0386e81c1981eccc0f26607c156117527551eb2127523b98e2845d55c90e941818460170205921e78664528664313a8142033b82e65905d72c5c178aff1cb382e39182f417822155b9dcd5b8b5b878d2daadc8668eef157041061e02841250019ccb00bb730735d56411739a80f02bbd5927771da07103a0f25cc1c7750204427bd40740e054256d7bb0776ceecddd9778c22d78eaaeb0dac6b909510e8b0574320c41d0e82181508c2ab087afb85462c90cb2aa5815cc33218aa3d2ade20da0787066f1b0050800ce6f10663aacda9bcb47966e43c93a831c80e2c9098a83da152c00679c33c) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2223 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2223 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444333333

namespace G55333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,5,5]
def K := ckG cls 1080 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 126 0x9c00e142300b810cc90168e052805db86641286645030cc86511444ba850a85089612f0504ecbc8978200a2526060f358c1e9941ce259eb8841ac6a18b6f18c2814ba14316de2102941206215cc8a25c02e2151ee148259ccc42f184ba1914a4301461822c34c26c2a196c0c102210a2ca04424db4f818456c9b27856f5e37808849b928117336c063bb8ae6430110dbcaf16e1) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1080 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1080 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55333333

namespace G544433333
def cls : Cls := mkCls 9 [3,3,3,3,3,4,4,4,5]
def K := ckG cls 3765 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,136,274,1100,1101,551,69,35,9,5,3] (unpack20 1017 0x13801c29243a29f805c0c81805c088de24948256b1d5ac7963eac715b558e2b1e2a964539b44c53aa914eab62114f0a712894453cedc9a18e2904aed09491440c8cc0c925208d2d1347bab7b6956c42087c0878944b229c5ba9a3629c52f08d0a7914fa59db88d2d09491456f124a4d032036290852625d586431544bce56156110e18642a50625c5869eb087be6900fe42af087be01df201fc31c587bea1efeb09805bd187be6900fe5e50f7c9e661efe89750bbc142a97de01d0c4a1499427c5be6782c94d9baf715ee6d7b9b5eedbaf717bc5266efcef7867ca39c47c0e78a611ce60ec430642ecec0a86d9d8aa702a10dcf111bc421d8512c247a84d06436f4110cae9e0f585d4f3284c22379a0c63fc1345129a0350334842c897d521c6f63dcb0a82be3b81df21128b12f214691753461c6a42a50625e4223a36a6ab81de8c27ba46195d689702271dee28512f34cd0942c515d3352d05928107ae699a65d24e85746bae695282bfec4bf904e25fbb4225f86e85144a1dfe9452f45c0ef25c0ef39c0ef05c52fd6077cb7b39dec077b09dec023dec2897d965b0736c1c8760ecbb0700ef60ec3b071838969a6dc7388e85740e7d28843064233a7684a191d7353b6a604137c2ed4c047d4e4283a19d734009e887421105528942218343840e2e182107e1008f08105df082178443067b821628954231c190beec6ad63eb58ef3ac7834c21bb1ceec60bb1eb08b6355d8d1b196ec605420d5ec631c150c118e2a94421832141d0ceb9a1286574ad4c9a98101bf0baea7214680743ba108a088643a59039732489700b811185a90cd8f75523dc4a48a227b52c54b25a05c7b88d2d2c108f89252036a80a841e10930fbd2135f4110c975f3a1eb0ac3e6509856c70f6060c1afd84bff3418268a2533b50442ad0860a0ea4213ae6867413a963187c4a101af52c0df66a7ad4c0a855ab7c6adc1ab71dd5bc8eadc56e8d5bcadc55be356f2b7d56e8d4c5341d5b8adc7756f6c20f76ade4203a55b94ab67ba10ad935618b63bad8af86ed6c174202215681a98183071a1ca613a18870798487521d288ca8433988ca960a1e80cf97a5cc80d8ac21d79a0c137354d3318e8c63bb18e13a9083721d2d036210836252836290306f54b99244b805d585648f70a452abc0e6885f0f7863dd66a1bb1ef0e48f71293d95608f9dc263de9e91e2c21f124a41780d30c1e6110c0e116106ade56e8d5bb6eade5ab795bcadc55b8106126b64d6d975b16e56e5b96e08865b96c430205d8608183142ab28150a0f8432c21be90837fe8631dd827813c106155ba7b5ab726b613e57a5b96c1e55b90cb6601c63c10307de02a10aaca0542cf0869845e908047e863bb18e0c78609c037c413c110abdaf43cabe47827cc3e00df104f6f53c4f1a4138b0aade3c3a5b96d1e478dad9942615b57a081820be8780a875e3418268a259780fb0c1c611086e109df082e06f81063f0bce307c10aaf081ff81bf6c0df019f080df81be04d851ab759d5baab726ade56faadf1ab795ba8eadc1ab74dd5bd30beeb62db35b96ca75bcdd6c0811dc3040c6e1027b840c1823ba188705570c849956015735c0e031c9c58219cd5e581be3711e09f4b9917431c9718f040c18df5bd6f0150d3ccf23c0be341820abf918c74dc63c8475292f2b830a7c4a180884c154a60ec54fee2c822e6039dac93b58219ce3b11d7bac6676b0473b973202e770cec08110b8e77ed53f354e060818f871aa7a6a9c00fd53c1108ae778cee873b86766c24182cee5ee429e04ebde9cb6764250081108861db34395ee4180d0d59dc33b05d5b909410c0a843bd2abcb00ab9cbdee0845b9a3cb067d2e6433318e8c63aae31e081836be77817c8f015080f91e05f1a0c102dfd2117a9467a9e270606f89430110b3c49728d3cc70883c25e1086e031c8ee01cfac90cea521e078dc7789407bdc) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3765 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3765 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G544433333

namespace G54433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,5]
def K := ckG cls 1215 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 243 0x13801c2ac914fc02e0540c02e055114bb156c29b2eadc512c29e76e1d8526962922c0641606452905742b62087c087c512a8a7a6850a7514f259db9b5149149a22949206b02a8970684b225d420d130cad82df225c0aa8a1629b48d0552ca94b40e78a2873ca422111bc4144a200d40c4a10a0c4b930a862a897261361128897d612dc3225d584285b658a146728500af2858b16975ee2f726555c73839e4a2182ec205d70bae1821428943b82a186768cec0884a73b15d53c10ec2a944307d840bce115c30442a19293035732289700b81553da31eea3de292283403cb688a522a83061a50c9da108442b6203044144ba809b0c1a616dc204420f0d9e184f86618bc347868c36d6c5b76b78d6c0814611ec0f30a864a214e60c83399b431da5730704060b3433a9a86863a) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1215 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1215 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G54433333

namespace G74433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,7]
def K := ckG cls 1568 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 70 0x4e00752805c0ca24a36a4a29e4b3b790344529240e9ed48977610b25a6bdc5eeeca0e7d2c7721267603aa70ec283284e1d6110a864a4c0c02e065291a229688d00e14787ec34d6c7b02cc2a192ca4ad2b9d25cd4e4253a) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1568 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1568 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G74433333

namespace G65433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,5,6]
def K := ckG cls 1782 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 210 0x13801d4a01702a06017508c053abb700c80c0d6429e5dbc064903229560ad85365d5b8b0caa29e4a2edc2934b1482ca4529240c179225e1842c941ce239c0300f40c28312f14989712cb12f225e0850ba58a151942db2858acca0e712c8e746150888de142a94d854308de210aa500c581852625e29312e25112e0c36c3225c42142e96285d650a03942c5cdcb14a72839c597584d70850a2510c1661030c2db8608842a944305584096e111c30442a19293032289700b8842934b1486b948a5572422d8ad850aa503a1822c30c20518456d422b6040e8408842e940e860ab0f308185c3a1b6b62dbb5be6b60409b081d615083281d73822e7b1dc573a0102ec205d70a868b3c) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1782 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1782 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G65433333

namespace G44443333
def cls : Cls := mkCls 8 [3,3,3,3,4,4,4,4]
def K := ckG cls 1280 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 139 0x244b81916e0070a01181a9d876c608680c818112006c56c45129918928055ef95ef778c43815ef01857bf5e029408f26ea9c1aa726a9e54e4d539b54e5dca9e18bc6b66a9cf74392bb00f4bc0114e051f15dc0144a0308e761dc5965013d25d0301b89d0a10aa25c48f284375225c088c8d4b43e6860ba0aa506c41be87907c23e92836a8de022126d07c03b6750bbc4dcbc61ecd8c71ec08849b9288c2c631c1a508366d2bc0d8b733535083613a) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1280 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1280 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44443333

namespace G444443333
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,4]
def K := ckG cls 4032 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [8,9,5,3] (unpack20 503 0x1a25c0e8b700385008c5402f7802073ecacfc84e801743b817e011800ba9080433e03a06044801b1019cc010157a8944a540e3ad28900c078827ac9a9e267525ea2c07cc078af5aa33aa68075cd73421603c6b1353e74e29d5f2b02ff2660bf84e8603c4541b01faea29288a83055759eabdb58f2b1c170cd63eac755c4ac76dc0b33e0558f2057477cc7477d6ab955c5d574deab8d57163e358f2c7558eb3dcaae2eaba8f55c9ee355f5ac727b8ac769dee9bd937b56f73d955e6ab937b8b2f1ee56393ab1033d5bb16eacab1639b58e0902383dc2b58fa500804bd645395010e848044ea2d9c57a8b34fe1d44a29c5b501b1cc2ee245389460423d448051d7f3a70ebf14512881d4102dd8c03bb1cf653b18c6251289000f5110f5d2830301b890021c1b1006b90819d1e0338efa431544b98a8306b23beb7a426012f5655c841847807da25c080d35033c3c62baf1a003e0055280c575e27847d3adeb1f2bd0f4bc6b9e8383a0e6e8398f41dd7a0e35abd0f23db86b36d613b59a6ba78c33d5a2f570eac07ab57a1e05f0efa2a940ce600cf5c75275102bd76a03603700c7535ea33d7dd404fea5742343c687ac43ae94c54aee030c9ecb993ce5cb2709f2ccb179653e5a364e8c63bce31e0886aef6957bc453c6802f812be8b8f85bc65083c0b801b10c00bf8e65c78098f60103631c1cc18aee092800ce653b375153e3a8af5d75a7582212b8b9dbb40e1dcb40e4cee19dc843bb7509ea0eb4cec19d92e7605421d83c7d6421d8af517505cec3bd759caf0204421d95f77643db75bb953addeaa72ed5dd9764c22d61d8bab36b0ec6b909510c99deb436687ccec4302a10ef4a62aef019cd8ea05080c561ee791e0789d37f74dcd655ef7a4206730bae304c0baeba98a83c225a071681d585d2adfa30680bc050800ce621ea03d437ab3ac84c5608f000ce4be) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 4032 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((4032 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444443333

namespace G644443333
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,6]
def K := ckG cls 6000 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,17,9,5,3] (unpack20 768 0xd12e0745b801c2804606a5131ab02fc0ab40bf50303018048f005a24205521002e89702fc0230017521008f7c0740c089003621622a94c0c296293033ed2a8b281c73e04940f3ed6b8aa58def516500be058575f3494ca29caee00aa50194ee5ac3b8b16448f0584c7f309629840c40cc014b0251281da52c5040eb4a2644b5ed1ee8f754d1ce8674a95ad418f062a796ed73a7468075205c54f1494463801c6313b855c1ae0cf82e31718c19fc6f6cdec077b97b2dc0592a2e25ac7958fac2358fab1cf712b1f3702d63cb58e0558e8b81aae6bd571aae2c786b1e58eabac7adeab8d5711d63cb1c563e8ef74deddbdcf65579755f9bdc37b1ecdac71dc3ae058fab1c1210706380dc18fc6b1f4a0110e2453819a914e041d0906a19db3e334fc4a29cdac6298d54e0a7914e07606706b845d53c8a7130c14e84805a26e9c5144a4d3b02dec28944a4bb18017639ecc76318c4a25120b861d69418180dc4c80b225c539529744bc8453956841ba6858f4067fbda25c088ca84a1628a76a0dd0a9e10ee681b36b9e0b2506d513c38b7d610d7cc258a699d6350d02ea275ed53413a0dd0ae86743a6870d0cb743469075a506d51373ad667b9e1c0f53da15c9bcdf318f6e6ed06be4d894d06fe2b0ac0dcb9e90837235b54d06e81b9184b5f06c4a506c52060d88035ab0c862a89730b1215021c841890a9612f015f4bd2131ee2420c43c63ed12e054585ee780154a07df2ddadda6f772dafdb59b6b90d87438b1628bd6f4e978e7c6f53daf03d7e1acdea7a1eb0d6edaca76b34d663e011fc6f53c3bef7807d154aa0714f802be19f53d0f6bca19e30962995707b8b600ec16e03ebc1ce1443430dd0d571a55c050e85c81361dcc101ef0dbc99779017fc8b0a4e0084e1f600dbc5b1019c00e176003bc13004605716c086041a182083140252bb80d8d938cf962c9c18c739c63c110d5deccf6bc031f0971f2f19423ad803b18c00ff892e3e172e3c08c02e01029c6381d80dc18aee092a802a10784306ccf6bc5bed7a9e97a42c3e82a107a9e31f23c03e97817c2c23b1e878ca105cfcba0818263e95bf02a1b59de7786b8269ac76bc6162e6022130552984eed754f0442739d933b10c1005f3be6774cec873b90b2e762b9da33b2dcec0a840c7cef553810b4f09cea9e43039dbb3b86762b9d96e761b9d81022145ced9aa7d6a9c0c183bbddd772a75bb554e5d8bbb4777ad539772116b0ec6b46d74dac3b1ad18559dd8e76acec081108860cefda1e3435676239d88605421de96ccf6bc05082a7c4f36f304428f00fa1e61f1ac98fa9ee7b436f029e3284c0460070eb83431dd8c715c6383104104748f6008c4b16956fc453c6802f80a106bc33e34e4c04420a1f8c7cc84c4c435e500be) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6000 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6000 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G644443333

namespace G55443333
def cls : Cls := mkCls 8 [3,3,3,3,4,4,5,5]
def K := ckG cls 2025 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 244 0x912e0645b801c2a8a6d5817f205fc060440cdec6856c6cc0190302a22894c4c4941802940229c0144a000d40c0382832c5765129b2eb28552d55c5d5749eab955fea7eabed576755c6abc50dcaadb3cb67065f6b1c58f6d63c358f2d638515cb0c53c95453850a2ca069e144a4d8526506c631858aacb144b01a819b1144a64624a6c1ad8b600a507cf897bb15dac474392bb16f004538207c00a2500cfa2cb2809e92e8199445112ea142a1422584bc298912f040144a6c5b6ba6d616298e58a25a62170438d28042086c66c2066c7ed8c630a052c312135c00420528240c42842e8972618a225c70ae1912e6c2142894c7c3ba18552fafa2f32bbc8be19f496c075860bb09ee103ac3cb84430204584088429b2811093733e50cbc4d80f976318e04424da328110b3c338c75090fa9e87808871e8794253e) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2025 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2025 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55443333

namespace G6443333
def cls : Cls := mkCls 7 [3,3,3,3,4,4,6]
def K := ckG cls 585 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 23 0xe1604c01503820c04e50dca4d8516552c81c018512f0614dae4a6b8) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 585 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((585 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6443333

namespace G544444333
def cls : Cls := mkCls 9 [3,3,3,4,4,4,4,4,5]
def K := ckG cls 6776 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,17,9,5,3] (unpack20 1171 0x200462004480c73d8cec7ed8c63d29000d0822b4b36152c570241c429624d8d2c81c2dc8011880910925c86016056f0c2a5a8d686410a5804838b4241c42962718d29002b0220e410a5c802c83890710a589002ea033cd10706c52580dc4a880cf09f0316e1433209003620cc862bbc117c63e055dc07c838761171667ade315dc08f00f837c032c2dcedc73bd6766cec81bc99e1060ae76425b88cec833373b848f242dcccbcc35f0e10406972152d183124b3024065dd854bc60ca0701983320900c41d08eb9a009f48d0eea4423b8475e5cf082b711a10ce5d105b35a10c35d1cf2623a11204212f0863ccde10925c041052c08c3b0a96ec10925811810426972152cd80408494b01b02082960760d854b09c1008d8c84a5b6301d838384d8cc7630dd8c630408494b01b02082960760d854bf60102124bd6300b030746152f47363200408109296036041052c0ec1b0a97ac105258220e4d090710a589360110720a4b902483aa120e214b121b806060470cc803712015854f03721c33a2494821ded6345ba4dd034ad5b82eaddb756e2b766add55bf356e63ab715d6ad88e842b7ad2adc86743868721bb43c687ed5b56d0944a0daa878c43a06e56f0362d7a9ee78438b7404de8e742ba468074d3a06c4ef0b2ebcc2b76a688748f036296c1b544f18e7c311b9a19d734fba55d0a1e80cf6781b0691e09f036a89e306eb4a0d8ad657a61efadcccbcc05f50e7d677a5e05f0087eb3bcaf72f91e67a9e1df0bc4181bbd886be6f6b86928e10c54326421e14f276e02e882b711a10c75d1031fd06e9174aba01d28e91a35d634001e95a01d104ae08648e84426b84b7097842519a18ceadc1c41d0c82d715a10c45d08c20b4f2451313c80d8a75a5ea6ce7d677b1e26f743c321f0ce7c330c9e184f87175f6b33cab74d9bced6cc2b76e6f63d8cdd37b835f26c4a6837f10e11d6c01d0866342b07901b930f8c25af8372d036252836290306c419900ba5b96c1e55bb33c615b5df0aeadcc2dcb76f2ada3c03ed7a5a3d9de07b98043c8f0cf812500e26ca0af00784b1e46f08425e10c7903c0e2f9cbddccf764dae5afdb58d68daf1b5cb6b26d613b5ab59094f6866e24e86424b84470c79154a68665e9477966bd4f18668f91e31296f00e65c1c27917c48791ef7aa7d6f53c4f16f91e0df098fe3785ae9e34d7ef03c0bb58d66dae1b58d70f73d4f4e2135c273800bf0c4a6bcb21ee7897da50cc967795e1d23d802316c03033e01884d7096e12f0c4a33c3399707117c492cd2152c983494c198c91ec0118c615809c00d825c5b00761d8b1c0304202f08d3c7de10863c2538abc210d78431e50f08492e02084d2e42a59b102124b10c00c0adcd854b7608492c04c0824a5c854b05c2a58175280f2cb33c6183ad800b019705c066452866451f730089e247b00460070095bcadf55bcadf9ab7f6adc56ecbab7556f43ab711d5b8ade56faadd5ab705d5bb8eadc5b95b96d9adc35b16ec75b35d6c5b16e5ad8b68d6c575b96e5a3c870d0c9a1c80dc03da1b0e8720870ec18e22804a57701864fdbb2756c9e59394ec9d6764e0d1ec9eaef347315dc12502ea521e596778c31b7c239973129ef1b833e1c499449e438449e16f084d7096e6386c665e94b79de588f33c619a3e3128cf0ce65c1c0df10117f7bd4f6af99ed7807c9be3536b26d68dacd359286f6b860aa530b3b200f290bc41e11e79bbc210178469e3af083099dcbdc83bc15d7bbb8acec84d7159d90606e768cec830573b95ee449e00ebdd6433b21cec8417299d833b20c55cef624e76339dcb3b003f3bc6760d3e762eedb7bbe5eed97bb16b0676cdac5ac3b1ac9b5b36b0ed5b5b33b2129c20c2dcec84a0864ced27430ef4a60cbc811492cde10ef2a583062519e19ccbac804f83321a980601809c4398f6098e62708a7a0ef03c4c5b00261d826047c02515ed70c426b84970578492cd2152ed8) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6776 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6776 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G544444333

namespace G54444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,5]
def K := ckG cls 2112 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 186 0x400880581dc948a24aa070b72004405c4948025d68b70a19904809169e289744941bcdc1bfaca6842070188336729839c06e0103c07219d92e76441c681811c332004a04b1402b98126c4b52512a050cea42e9c4a5144e3d8a60a710c1aef624129d3839e28a7ae260212dbc4804a240a062402d4b445291274bbe1d35b15b11dee2894daa6a1aa9d0a5b1dd7b56d694574486b9a129644770678011f053db37b39ded5c8a48a20b4f2294863a4680752d4b4256b620a25a691cd80f36c3cd9862f0d47c316e5b27362b623cd8f72e6c9b928888e02f0542dd0b883a) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2112 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2112 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G54444333

namespace G74444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,7]
def K := ckG cls 2800 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 56 0x404880910003ad16e14332098083319059ccec9ec681811c33a095049428575296b4aa9c792105a7914b414b36bbe18adab9b96f64dc9450aea873a) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2800 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2800 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G74444333

namespace G5444333
def cls : Cls := mkCls 7 [3,3,3,4,4,4,5]
def K := ckG cls 657 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 45 0x80582070b721b122dc2866480bd7040701829c09e48186741013c0cc820619914458bac2961825c002c58621ce6dac1ce6ca038) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 657 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((657 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G5444333

namespace G65444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,5,6]
def K := ckG cls 3096 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 178 0x101b040c45b914281c2dc8059252289290071a2dc2866410af5c101881a85833601881c06ae2ef0079be731c1031030ce602e0013c8de11671a06198c500e494331833814b09c06645030cc8a245b00cb23892cb18c32e200e717ae018140d44512a812c5116c494180294d702d616072c94e701380dc18e077000a25502d616284e50738955ebf3025b785029758365b7814a090350452ec55b0a6cbab714007cb6bad8b282f028ce58de0b28cf0057e052696290b7282f29c22955782d8ad850a045e501d6fdad85465c73601ff362d8ad8b9b15b35e6e1cd937a51de0cf09310797bc) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3096 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3096 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G65444333

namespace G6544333
def cls : Cls := mkCls 7 [3,3,3,4,4,5,6]
def K := ckG cls 960 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 19 0xb3648b7128b901c81b380c0d66b84503170a728586507396e5) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 960 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((960 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6544333

namespace G444433
def cls : Cls := mkCls 6 [3,3,4,4,4,4]
def K := ckG cls 225 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 9 0x2e04339702300b810ce9c) = 32768 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 225 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((225 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444433

namespace G64444433
def cls : Cls := mkCls 8 [3,3,4,4,4,4,4,6]
def K := ckG cls 3256 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 115 0x1702199048002ea1248437f14818802e0433270021adc030300ab733715cedc0206738ec82e0a9e1c57359acec0805cc82962c0a5805cc331de046017020470cc8090993e044c042f5c48140c48240d2b9d254d4e4253a00b8101d20f1dc45e499ab684169e4468075ad525cd4e425ba901036c28e6c0887079b1019cc449829bb8ae613c) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3256 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3256 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G64444433

namespace G55444433
def cls : Cls := mkCls 8 [3,3,4,4,4,4,5,5]
def K := ckG cls 3480 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 223 0x170219d146b04b80213809c73abd731c0240c0600b8ee1a71178300eb0b0e1061a781108047869e044323cd8c63008b9ab18ca6c6ae76e0c03ae74e2b9cb9a060170219901e00840cf18fb1e0589402065cc60126e641725c57315e1818e4169629601730cc853e08c02e0433a28f602700576e19d2d80cc8a061990da0d8517081d6135c2010a81c81d0aabbe262fe8455df31c0100b0804223835f2a16cb8893f2119c0042ab882cc1ce258012ec1c6760f2c1c6760f13b072dc73f31ce538e79ebcb18042036c6abb18042a380481c008b983cae6407808879e50ae186be00b8127b5c18af2e19cf10de19f5b64384989bce73dc20b9ae68f080f01022c205a70d6e15d8c6381109378f1afb9e350601173278643cae63bc) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3480 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3480 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55444433

namespace G6444433
def cls : Cls := mkCls 7 [3,3,4,4,4,4,6]
def K := ckG cls 1024 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 17 0xb810ce8000b884b7811805e0866410238828b8) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1024 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1024 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6444433

namespace G65544433
def cls : Cls := mkCls 8 [3,3,4,4,4,5,5,6]
def K := ckG cls 5088 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 177 0xb81592edc92064940c3a39e0335c0c870d0e8371cf291709ce1d0300ba848281a908aebda14818802e8c223c5804987070a6e1820c3338460186e6ae60bc0206738ed9c57307359dc11736715ccb7801702a0601702a96429e5dbc064903b70963a15c53cedc9a05e53849035925521e681a9094e808a7685ab6a57b4211ce200d40f1a31c28c21b840930eae125c22c3ec304185470896f84675eff3af7a639d471ce0458627081030419da84d9dd33b31cee08b0b2e1d0354ae7406a424ba00b81668d789bc169da06a9c21b54d6b5495353908ceb5a9010203840d30803f84406739105c14e1c573583ba) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 5088 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((5088 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G65544433

namespace G6544443
def cls : Cls := mkCls 7 [3,4,4,4,4,5,6]
def K := ckG cls 1648 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack20 12 0x2700389402ea14de2c0ba25dd8544b8ae1) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1648 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1648 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6544443

end Enum
end A340708F

-- Deletion and contraction lemmas by ajghergich.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1cd6c54925c4aebf36d094ff4adbc1126f1ddcb/proofs/oeis-a340708.R2.H4.lean#L1007-L2565 (via LTS Wiki)

namespace A340708F.DP

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: l => bif Nat.ble x a then x :: a :: l else a :: ins x l

def insAll : List Nat → List Nat → List Nat
  | [], o => o
  | a :: m, o => ins a (insAll m o)

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && beqL l m
  | _, _ => false

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumN l)

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => bif Nat.ble a (maxL l) then maxL l else a

def erase1 : List Nat → Nat → List Nat
  | [], _ => []
  | a :: l, x => bif Nat.beq a x then l else a :: erase1 l x

def diffL : List Nat → List Nat → List Nat
  | l, [] => l
  | l, a :: as => diffL (erase1 l a) as

def dd : List Nat → List Nat
  | [] => []
  | a :: l => bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l

inductive Tab where
  | leaf
  | node (a y : Nat) (c s : Tab)

def sOf (y : Nat) : Nat := Nat.mod (Nat.div (Nat.sub y 1) 2) 65536

def pOf (y : Nat) : Nat := Nat.div (Nat.sub y 1) 131072

def oOf (y : Nat) : Bool := Nat.beq (Nat.mod (Nat.sub y 1) 2) 1

def Tab.find : Tab → List Nat → Option (Nat × Nat)
  | Tab.leaf, _ => none
  | Tab.node _ _ _ _, [] => none
  | Tab.node a y _ s, [x] =>
    bif Nat.beq a x then (bif Nat.beq y 0 then none else some (sOf y, pOf y)) else s.find [x]
  | Tab.node a _ c s, x :: x' :: xs =>
    bif Nat.beq a x then c.find (x' :: xs) else s.find (x :: x' :: xs)

def Tab.ents : Tab → List Nat → List (List Nat × Nat) → List (List Nat × Nat)
  | Tab.leaf, _, acc => acc
  | Tab.node a y c s, pre, acc =>
    bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
    else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)

def Tab.all (f : List Nat → Nat → Nat → Bool → Bool) (T : Tab) : Bool :=
  (T.ents [] []).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.allFrom (f : List Nat → Nat → Nat → Bool → Bool) (t : Tab) (pre : List Nat) (lo : Nat) :
    Bool :=
  ((t.ents pre []).drop lo).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.allR (f : List Nat → Nat → Nat → Bool → Bool) (t : Tab) (pre : List Nat) (lo n : Nat) :
    Bool :=
  (((t.ents pre []).drop lo).take n).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.n (z : Nat) (c s : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) c s

def Tab.l (z : Nat) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) Tab.leaf Tab.leaf

def Tab.c (z : Nat) (c : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) c Tab.leaf

def Tab.s (z : Nat) (s : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) Tab.leaf s

def pickS : Option (Nat × Nat) → Option Nat
  | some sp => some sp.1
  | none => none

def pickM : Option (Nat × Nat) → Option Nat
  | some sp =>
    bif Nat.beq sp.2 0 then none
    else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)
  | none => none

def getS (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b :: l)) then some 0
    else pickS (T.find (a :: b :: l))

def getM (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else pickM (T.find (a :: b :: l))

def mods : List Nat → List (List Nat)
  | [] => []
  | a :: as => ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m)

def isSkip : Option Nat → Nat → Bool
  | some x, a => Nat.beq x a
  | none, _ => false

def subsD : Option Nat → List Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | _, [], _ + 1 => []
  | skip, a :: l, k + 1 =>
    bif isSkip skip a then subsD skip l (k + 1)
    else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1)

def addO : Option Nat → Option Nat → Option Nat
  | some b, some r => some (Nat.add b r)
  | _, _ => none

def leO : Option Nat → Nat → Bool
  | some t, s => Nat.ble t s
  | none, _ => false

def ltO : Option Nat → Nat → Bool
  | some t, s => Nat.blt t s
  | none, _ => false

def sumPieces (T : Tab) (o : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | [m] => getS T (insAll m o)
  | m :: m' :: ms => addO (getM T (insAll m o)) (sumPieces T o (m' :: ms))

def checkS (T : Tab) : List Nat → Nat → Bool
  | [], _ => true
  | δ :: rest, s =>
    bif Nat.beq δ 0 then true
    else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
    else (subsD none rest δ).all (fun as =>
      leO (sumPieces T (diffL rest as) (mods as.reverse)) s)

def checkP (T : Tab) (d : List Nat) (p : Nat) : Bool :=
  bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
  else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
    bif Nat.blt e1 e2 then true else
    (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
      leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
        (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2)))) p)))

def chkE (T : Tab) (O : List (List Nat × Nat)) (d : List Nat) (s p : Nat) (o : Bool) : Bool :=
  (bif o then O.any (fun e => beqL e.1 d && Nat.beq e.2 s) else checkS T d s) &&
    (bif Nat.beq p 0 then true else checkP T d (Nat.pred p))

def parts : Nat → Nat → Nat → List (List Nat)
  | 0, _, left => bif Nat.beq left 0 then [[]] else []
  | fuel + 1, lo, left =>
    bif Nat.beq left 0 then [[]]
    else (List.range' lo (left + 1 - lo)).flatMap (fun x =>
      (parts fuel x (left - x)).map (fun t => x :: t))

def coarseOK (T : Tab) (m u : Nat) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => leO (getS T d) u)

def topOK (T : Tab) (m t : Nat) (tops : List (List Nat)) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t)

def uOK (U : List Nat) : Bool :=
  Nat.ble 1 (U.getD 0 0) &&
  (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
  (List.range (U.length - 2)).all (fun m =>
    Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))

end A340708F.DP

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra h'
  have h2 : Nat.ble a b = true := Nat.ble_eq_true_of_le (by omega)
  rw [h2] at h
  cases h

theorem blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have := ble_false (a := a + 1) (b := b) h
  omega

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ins_perm (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | a :: l => by
    show (bif Nat.ble x a then x :: a :: l else a :: ins x l).Perm (x :: a :: l)
    cases Nat.ble x a with
    | true => exact List.Perm.refl _
    | false => exact ((ins_perm x l).cons a).trans (List.Perm.swap x a l)

theorem ins_coe (x : ℕ) (l : List ℕ) : (↑(ins x l) : Multiset ℕ) = x ::ₘ ↑l := by
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr (ins_perm x l)

theorem insAll_coe : ∀ (m o : List ℕ), (↑(insAll m o) : Multiset ℕ) = ↑m + ↑o
  | [], o => by
    show (↑o : Multiset ℕ) = ↑([] : List ℕ) + ↑o
    rw [Multiset.coe_nil, zero_add]
  | a :: m, o => by
    show (↑(ins a (insAll m o)) : Multiset ℕ) = ↑(a :: m) + ↑o
    rw [ins_coe, insAll_coe m o, ← Multiset.cons_coe, Multiset.cons_add]

theorem ins_pairwise (x : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (ins x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: l, h => by
    have h' := List.pairwise_cons.mp h
    show (bif Nat.ble x a then x :: a :: l else a :: ins x l).Pairwise (· ≤ ·)
    cases hc : Nat.ble x a with
    | true =>
      have hxa : x ≤ a := Nat.le_of_ble_eq_true hc
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro b hb
      rcases List.mem_cons.mp hb with h1 | h1
      · rw [h1]; exact hxa
      · exact le_trans hxa (h'.1 b h1)
    | false =>
      have hax := ble_false hc
      refine List.pairwise_cons.mpr ⟨?_, ins_pairwise x l h'.2⟩
      intro b hb
      rcases List.mem_cons.mp ((ins_perm x l).subset hb) with h1 | h1
      · rw [h1]; omega
      · exact h'.1 b h1

theorem insAll_pairwise : ∀ m : List ℕ, (insAll m []).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | a :: m => ins_pairwise a _ (insAll_pairwise m)

theorem beqL_eq : ∀ (a b : List ℕ), beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have h' : false = true := h
    cases h'
  | _ :: _, [], h => by
    have h' : false = true := h
    cases h'
  | a :: l, b :: m, h => by
    have h' : (Nat.beq a b && beqL l m) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Nat.eq_of_beq_eq_true h'.1, beqL_eq l m h'.2]

theorem sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | a :: l => by
    show a + sumN l = (a :: l).sum
    rw [sumN_eq l, List.sum_cons]

theorem le_maxL : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ maxL l
  | a :: l, x, h => by
    show x ≤ (bif Nat.ble a (maxL l) then maxL l else a)
    cases hc : Nat.ble a (maxL l) with
    | true =>
      have hle : a ≤ maxL l := Nat.le_of_ble_eq_true hc
      show x ≤ maxL l
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact hle
      · exact le_maxL l x h1
    | false =>
      have hlt := ble_false hc
      show x ≤ a
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]
      · have := le_maxL l x h1
        omega

theorem maxL_mem : ∀ (l : List ℕ), l ≠ [] → maxL l ∈ l
  | [], h => absurd rfl h
  | a :: l, _ => by
    show (bif Nat.ble a (maxL l) then maxL l else a) ∈ a :: l
    cases hc : Nat.ble a (maxL l) with
    | false => exact List.mem_cons_self
    | true =>
      show maxL l ∈ a :: l
      by_cases hl : l = []
      · subst hl
        have h0 : a ≤ 0 := Nat.le_of_ble_eq_true hc
        have h1 : a = 0 := by omega
        subst h1
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (maxL_mem l hl)

theorem erase1_eq : ∀ (l : List ℕ) (x : ℕ), erase1 l x = l.erase x
  | [], _ => rfl
  | a :: l, x => by
    show (bif Nat.beq a x then l else a :: erase1 l x) = (a :: l).erase x
    rw [List.erase_cons]
    cases hc : Nat.beq a x with
    | true =>
      have := Nat.eq_of_beq_eq_true hc
      subst this
      simp
    | false =>
      have := Nat.ne_of_beq_eq_false hc
      simp [this, erase1_eq l x]

theorem erase1_coe (l : List ℕ) (x : ℕ) :
    (↑(erase1 l x) : Multiset ℕ) = (↑l : Multiset ℕ).erase x := by
  rw [erase1_eq, Multiset.coe_erase]

theorem diffL_eq : ∀ (as l : List ℕ), diffL l as = l.diff as
  | [], l => by
    show l = l.diff []
    rw [List.diff_nil]
  | a :: as, l => by
    show diffL (erase1 l a) as = l.diff (a :: as)
    rw [diffL_eq as, erase1_eq, List.diff_cons]

theorem diffL_coe (l as : List ℕ) : (↑(diffL l as) : Multiset ℕ) = ↑l - ↑as := by
  rw [diffL_eq, Multiset.coe_sub]

theorem mem_dd : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ∈ dd l
  | a :: l, x, h => by
    show x ∈ (bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l)
    cases hc : l.any (fun b => Nat.beq b a) with
    | true =>
      show x ∈ dd l
      rcases List.mem_cons.mp h with h1 | h1
      · obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hc
        have := Nat.eq_of_beq_eq_true hba
        rw [h1, ← this]
        exact mem_dd l b hb
      · exact mem_dd l x h1
    | false =>
      show x ∈ a :: dd l
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dd l x h1)

theorem ents_acc : ∀ (T : Tab) (pre : List ℕ) (acc : List (List ℕ × ℕ)) (e : List ℕ × ℕ),
    e ∈ acc → e ∈ T.ents pre acc
  | Tab.leaf, _, _, _, h => h
  | Tab.node a y c s, pre, acc, e, h => by
    have h1 := ents_acc c (a :: pre) _ e (ents_acc s pre acc e h)
    show e ∈ (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc))
    cases Nat.beq y 0 with
    | true => exact h1
    | false => exact List.mem_cons_of_mem _ h1

theorem find_ents : ∀ (T : Tab) (q : List ℕ) (sp : ℕ × ℕ) (pre : List ℕ)
    (acc : List (List ℕ × ℕ)), T.find q = some sp →
    ∃ y, (pre.reverse ++ q, y) ∈ T.ents pre acc ∧ sp = (sOf y, pOf y)
  | Tab.leaf, _, _, _, _, h => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node a y c s, [], _, _, _, h => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node a y c s, [x], sp, pre, acc, h => by
    have hE : (Tab.node a y c s).ents pre acc = (bif Nat.beq y 0 then
        c.ents (a :: pre) (s.ents pre acc)
        else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) := rfl
    have h' : (bif Nat.beq a x then (bif Nat.beq y 0 then none else some (sOf y, pOf y))
        else s.find [x]) = some sp := h
    cases hax : Nat.beq a x with
    | false =>
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents s [x] sp pre acc h'
      refine ⟨y', ?_, he⟩
      have h1 := ents_acc c (a :: pre) _ _ hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact h1
      | false => exact List.mem_cons_of_mem _ h1
    | true =>
      have hax' := Nat.eq_of_beq_eq_true hax
      subst hax'
      rw [hax] at h'
      cases hy : Nat.beq y 0 with
      | true =>
        rw [hy] at h'
        have h'' : (none : Option (ℕ × ℕ)) = some sp := h'
        cases h''
      | false =>
        rw [hy] at h'
        have hsp : (sOf y, pOf y) = sp := Option.some.inj h'
        refine ⟨y, ?_, hsp.symm⟩
        rw [hE, hy]
        have hr : pre.reverse ++ [a] = (a :: pre).reverse := by simp
        rw [hr]
        exact List.mem_cons_self
  | Tab.node a y c s, x :: x' :: xs', sp, pre, acc, h => by
    have hE : (Tab.node a y c s).ents pre acc = (bif Nat.beq y 0 then
        c.ents (a :: pre) (s.ents pre acc)
        else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) := rfl
    have h' : (bif Nat.beq a x then c.find (x' :: xs') else s.find (x :: x' :: xs')) =
        some sp := h
    cases hax : Nat.beq a x with
    | false =>
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents s (x :: x' :: xs') sp pre acc h'
      refine ⟨y', ?_, he⟩
      have h1 := ents_acc c (a :: pre) _ _ hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact h1
      | false => exact List.mem_cons_of_mem _ h1
    | true =>
      have hax' := Nat.eq_of_beq_eq_true hax
      subst hax'
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents c (x' :: xs') sp (a :: pre) (s.ents pre acc) h'
      refine ⟨y', ?_, he⟩
      have hr : (a :: pre).reverse ++ x' :: xs' = pre.reverse ++ a :: x' :: xs' := by simp
      rw [hr] at hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact hm
      | false => exact List.mem_cons_of_mem _ hm

theorem find_spec (f : List ℕ → ℕ → ℕ → Bool → Bool) (T : Tab) (q : List ℕ) (sp : ℕ × ℕ)
    (h : T.find q = some sp) (ha : T.all f = true) : ∃ o, f q sp.1 sp.2 o = true := by
  obtain ⟨y, hm, he⟩ := find_ents T q sp [] [] h
  have h1 := List.all_eq_true.mp ha _ hm
  rw [he]
  exact ⟨oOf y, by simpa using h1⟩

theorem ents_append : ∀ (T : Tab) (pre : List ℕ) (acc : List (List ℕ × ℕ)),
    T.ents pre acc = T.ents pre [] ++ acc
  | Tab.leaf, _, _ => rfl
  | Tab.node a y c s, pre, acc => by
    show (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) =
      (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre [])
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre [])) ++ acc
    rw [ents_append c (a :: pre) (s.ents pre acc), ents_append c (a :: pre) (s.ents pre []),
      ents_append s pre acc]
    cases Nat.beq y 0 with
    | true => exact (List.append_assoc _ _ _).symm
    | false =>
      show ((a :: pre).reverse, y) :: (c.ents (a :: pre) [] ++ (s.ents pre [] ++ acc)) =
        ((a :: pre).reverse, y) :: (c.ents (a :: pre) [] ++ s.ents pre []) ++ acc
      rw [List.cons_append, List.append_assoc]

theorem all_step {f : List ℕ → ℕ → ℕ → Bool → Bool} {t : Tab} {pre : List ℕ} {lo n : ℕ}
    (h : t.allR f pre lo n = true) (h2 : t.allFrom f pre (lo + n) = true) :
    t.allFrom f pre lo = true := by
  unfold Tab.allFrom Tab.allR at *
  have hsplit : (t.ents pre []).drop lo =
      ((t.ents pre []).drop lo).take n ++ (t.ents pre []).drop (lo + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit, List.all_append, Bool.and_eq_true]
  exact ⟨h, h2⟩

theorem all_leaf {f : List ℕ → ℕ → ℕ → Bool → Bool} {pre : List ℕ} :
    Tab.leaf.allFrom f pre 0 = true := rfl

theorem all_n {f : List ℕ → ℕ → ℕ → Bool → Bool} {z : ℕ} {c s : Tab} {pre : List ℕ}
    (h0 : (bif Nat.beq (Nat.div z 32) 0 then true
      else f ((Nat.mod z 32 :: pre).reverse) (sOf (Nat.div z 32)) (pOf (Nat.div z 32))
        (oOf (Nat.div z 32))) = true)
    (hc : c.allFrom f (Nat.mod z 32 :: pre) 0 = true) (hs : s.allFrom f pre 0 = true) :
    (Tab.n z c s).allFrom f pre 0 = true := by
  unfold Tab.allFrom at *
  rw [List.drop_zero] at hc hs ⊢
  have hE : (Tab.n z c s).ents pre [] = (bif Nat.beq (Nat.div z 32) 0 then
      c.ents (Nat.mod z 32 :: pre) (s.ents pre [])
      else ((Nat.mod z 32 :: pre).reverse, Nat.div z 32) ::
        c.ents (Nat.mod z 32 :: pre) (s.ents pre [])) := rfl
  rw [hE, ents_append c (Nat.mod z 32 :: pre) (s.ents pre [])]
  cases hy : Nat.beq (Nat.div z 32) 0 with
  | true =>
    show (c.ents (Nat.mod z 32 :: pre) [] ++ s.ents pre []).all _ = true
    rw [List.all_append, hc, hs]
    rfl
  | false =>
    rw [hy] at h0
    show (((Nat.mod z 32 :: pre).reverse, Nat.div z 32) ::
      (c.ents (Nat.mod z 32 :: pre) [] ++ s.ents pre [])).all _ = true
    rw [List.all_cons, List.all_append, hc, hs]
    have h0' : f ((Nat.mod z 32 :: pre).reverse) (sOf (Nat.div z 32)) (pOf (Nat.div z 32))
        (oOf (Nat.div z 32)) = true := h0
    rw [h0']
    rfl

theorem all_top {f : List ℕ → ℕ → ℕ → Bool → Bool} {T : Tab} (h : T.allFrom f [] 0 = true) :
    Tab.all f T = true := h

theorem mods_cons (a : ℕ) (as : List ℕ) :
    mods (a :: as) = ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m) :=
  rfl

theorem mods_ne : ∀ {as : List ℕ}, as ≠ [] → mods as ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by
    rw [mods_cons]
    exact List.cons_ne_nil _ _

theorem subsD_complete : ∀ (l : List ℕ) (skip : Option ℕ) (k : ℕ) (as : List ℕ),
    as.Sublist l → as.length = k → (∀ x, skip = some x → ∀ t, as ≠ x :: t) →
    as ∈ subsD skip l k
  | [], skip, 0, as, _, hk, _ => by
    have : as = [] := List.length_eq_zero_iff.mp hk
    subst this
    exact List.mem_singleton.mpr rfl
  | [], skip, k + 1, as, hs, hk, _ => by
    have : as = [] := List.sublist_nil.mp hs
    subst this
    simp at hk
  | a :: l, skip, 0, as, _, hk, _ => by
    have : as = [] := List.length_eq_zero_iff.mp hk
    subst this
    exact List.mem_singleton.mpr rfl
  | a :: l, skip, k + 1, as, hs, hk, hskip => by
    have hsub : (∃ t, as = a :: t ∧ t.Sublist l) ∨ ((∀ t, as ≠ a :: t) ∧ as.Sublist l) := by
      rcases List.sublist_cons_iff.mp hs with h | ⟨r, hr, hrl⟩
      · by_cases hh : ∃ t, as = a :: t
        · obtain ⟨t, ht⟩ := hh
          left
          refine ⟨t, ht, ?_⟩
          subst ht
          exact (List.sublist_cons_self a t).trans h
        · right
          exact ⟨fun t ht => hh ⟨t, ht⟩, h⟩
      · left
        exact ⟨r, hr, hrl⟩
    have hnone : as ∈ (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1) := by
      rcases hsub with ⟨t, ht, htl⟩ | ⟨hne, hl⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨t, subsD_complete l none k t htl ?_ ?_,
          ht.symm⟩)
        · subst ht
          simpa using hk
        · intro x hx
          cases hx
      · refine List.mem_append_right _ (subsD_complete l (some a) (k + 1) as hl hk ?_)
        intro x hx t
        cases hx
        exact hne t
    show as ∈ (bif isSkip skip a then subsD skip l (k + 1)
      else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1))
    cases skip with
    | none => exact hnone
    | some x =>
      show as ∈ (bif Nat.beq x a then subsD (some x) l (k + 1)
        else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1))
      cases hc : Nat.beq x a with
      | false => exact hnone
      | true =>
        have hxa := Nat.eq_of_beq_eq_true hc
        show as ∈ subsD (some x) l (k + 1)
        rcases hsub with ⟨t, ht, _⟩ | ⟨_, hl⟩
        · exact absurd ht (by rw [← hxa]; exact hskip x rfl t)
        · exact subsD_complete l (some x) (k + 1) as hl hk hskip

theorem parts_complete : ∀ (fuel lo left : ℕ) (d : List ℕ), 1 ≤ lo → d.length ≤ fuel →
    d.Pairwise (· ≤ ·) → (∀ x ∈ d, lo ≤ x) → d.sum = left → d ∈ parts fuel lo left
  | 0, lo, left, d, _, hlen, _, _, hsum => by
    have : d = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have : left = 0 := by simpa using hsum.symm
    subst this
    exact List.mem_singleton.mpr rfl
  | fuel + 1, lo, left, d, hlo, hlen, hp, hge, hsum => by
    show d ∈ (bif Nat.beq left 0 then [[]] else (List.range' lo (left + 1 - lo)).flatMap
      (fun x => (parts fuel x (left - x)).map (fun t => x :: t)))
    cases d with
    | nil =>
      have : left = 0 := by simpa using hsum.symm
      subst this
      exact List.mem_singleton.mpr rfl
    | cons x d' =>
      have hx : lo ≤ x := hge x List.mem_cons_self
      have hs : x + d'.sum = left := by simpa using hsum
      rw [beq_false_of_ne (by omega : left ≠ 0)]
      show x :: d' ∈ (List.range' lo (left + 1 - lo)).flatMap
        (fun x => (parts fuel x (left - x)).map (fun t => x :: t))
      rw [List.mem_flatMap]
      have hp' := List.pairwise_cons.mp hp
      refine ⟨x, List.mem_range'_1.mpr ⟨hx, by omega⟩, List.mem_map.mpr ⟨d', ?_, rfl⟩⟩
      exact parts_complete fuel x (left - x) d' (by omega) (by simpa using hlen) hp'.2
        (fun y hy => hp'.1 y hy) (by omega)

theorem three_len_le_sum : ∀ d : List ℕ, (∀ x ∈ d, 3 ≤ x) → 3 * d.length ≤ d.sum
  | [], _ => by simp
  | a :: d, h => by
    have h1 := h a List.mem_cons_self
    have h2 := three_len_le_sum d (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, List.sum_cons]
    omega

theorem exists_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l₂ : List β) (l : List α), (l.map g).Perm l₂ → ∃ l' : List α, l'.Perm l ∧ l'.map g = l₂
  | [], l, h => by
    have h1 := h.length_eq
    simp only [List.length_map, List.length_nil] at h1
    have : l = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨[], by rw [this], rfl⟩
  | x :: l₂, l, h => by
    have hx : x ∈ l.map g := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : ((l.erase a).map g).Perm l₂ := by
      have h3 : (g a :: (l.erase a).map g).Perm (g a :: l₂) := (h1.map g).symm.trans h
      exact List.Perm.cons_inv h3
    obtain ⟨l'', hp, hm⟩ := exists_perm_map g l₂ (l.erase a) h2
    exact ⟨a :: l'', (hp.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem leO_true {x : Option ℕ} {s : ℕ} (h : leO x s = true) : ∃ t, x = some t ∧ t ≤ s := by
  cases x with
  | none =>
    have h' : false = true := h
    cases h'
  | some t => exact ⟨t, rfl, Nat.le_of_ble_eq_true h⟩

theorem ltO_true {x : Option ℕ} {s : ℕ} (h : ltO x s = true) : ∃ t, x = some t ∧ t < s := by
  cases x with
  | none =>
    have h' : false = true := h
    cases h'
  | some t => exact ⟨t, rfl, blt_true h⟩

theorem addO_some {x y : Option ℕ} {t : ℕ} (h : addO x y = some t) :
    ∃ b r, x = some b ∧ y = some r ∧ b + r = t := by
  cases x with
  | none =>
    cases y with
    | none =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
    | some r =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
  | some b =>
    cases y with
    | none =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
    | some r => exact ⟨b, r, rfl, rfl, Option.some.inj h⟩

theorem mem_degs {w : V → V → ℕ} {A : Finset V} {x : ℕ} :
    x ∈ degs w A ↔ ∃ a ∈ A, deg w A a = x := by
  unfold degs
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, Finset.mem_val.mp ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, Finset.mem_val.mpr ha, h⟩

theorem degs_cons {w : V → V → ℕ} {A : Finset V} {y : V} (hy : y ∈ A) :
    degs w A = deg w A y ::ₘ (A.erase y).val.map (deg w A) := by
  unfold degs
  rw [val_split hy, Multiset.map_cons]

theorem card_of_degs {w : V → V → ℕ} {A : Finset V} {d : List ℕ} (hd : degs w A = ↑d) :
    A.card = d.length := by
  rw [← degs_card w A, hd, Multiset.coe_card]

theorem w_zero_of_deg_zero {w : V → V → ℕ} {A : Finset V} {y : V} (hd : deg w A y = 0) :
    ∀ b ∈ A, b ≠ y → w y b = 0 := by
  intro b hb hby
  unfold deg at hd
  exact Finset.sum_eq_zero_iff.mp hd b (Finset.mem_erase.mpr ⟨hby, hb⟩)

theorem tau_deg_zero {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V} (hy : y ∈ A)
    (hd : deg w A y = 0) (hg : g ∈ A) (hc : 2 ≤ A.card) : tau w A g = 0 := by
  have hiso := w_zero_of_deg_zero hd
  by_cases hyg : y = g
  · obtain ⟨g', hg', hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) y
    rw [tau_ground hw hg hg']
    exact tau_eq_zero_of_isolated hy (Ne.symm hne) hiso
  · exact tau_eq_zero_of_isolated hy hyg hiso

theorem tau_card_one (w : V → V → ℕ) {A : Finset V} {g : V} (hg : g ∈ A) (hc : A.card = 1) :
    tau w A g = 1 := by
  apply tau_eq_one_of_erase_empty
  apply Finset.card_eq_zero.mp
  rw [Finset.card_erase_of_mem hg, hc]

theorem tau_le_one_of_deg_zero {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V}
    (hy : y ∈ A) (hd : deg w A y = 0) (hg : g ∈ A) : tau w A g ≤ 1 := by
  by_cases hc : 2 ≤ A.card
  · rw [tau_deg_zero hw hy hd hg hc]
    exact zero_le_one
  · have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rw [tau_card_one w hg (by omega)]

theorem simple_deg_lt {w : V → V → ℕ} {A : Finset V} (hs : Simple w A) {a : V} (ha : a ∈ A) :
    deg w A a + 1 ≤ A.card := by
  have h1 : deg w A a ≤ ∑ c ∈ A.erase a, 1 := by
    unfold deg
    refine Finset.sum_le_sum ?_
    intro c hc
    exact hs a ha c (Finset.mem_of_mem_erase hc) (Ne.symm (Finset.ne_of_mem_erase hc))
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ha] at h1
  have : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

theorem two_deg_le_dsum {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {a : V} (ha : a ∈ A) :
    2 * deg w A a ≤ dsum w A := by
  unfold dsum
  rw [← Finset.add_sum_erase _ _ ha]
  have : deg w A a ≤ ∑ c ∈ A.erase a, deg w A c := by
    show ∑ c ∈ A.erase a, w a c ≤ ∑ c ∈ A.erase a, deg w A c
    refine Finset.sum_le_sum ?_
    intro c hc
    rw [hw a c]
    exact le_deg ha (Finset.ne_of_mem_erase hc)
  omega

theorem map_split (S : Finset V) (us : List V) (hn : us.Nodup) (hs : ∀ u ∈ us, u ∈ S)
    (f : V → ℕ) :
    S.val.map f = ↑(us.map f) + (S.filter (fun b => b ∉ us)).val.map f := by
  have h1 := Multiset.filter_add_not (fun b => b ∈ us) S.val
  have h2 : Multiset.filter (fun b => b ∈ us) S.val = ↑us := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.filter _ S.nodup) (Multiset.coe_nodup.mpr hn)).mpr ?_
    intro a
    rw [Multiset.mem_filter, Multiset.mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_val.mpr (hs a h), h⟩⟩
  rw [h2] at h1
  conv_lhs => rw [← h1]
  rw [Multiset.map_add, Multiset.map_coe, Finset.filter_val]

theorem deg_eq_length {w : V → V → ℕ} {A : Finset V} {y : V} {us : List V} (hnd : us.Nodup)
    (hN : ∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1)
    (hO : ∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0) : deg w A y = us.length := by
  unfold deg
  have h1 : ∀ c ∈ A.erase y, w y c = if c ∈ us then 1 else 0 := by
    intro c hc
    by_cases h : c ∈ us
    · rw [if_pos h]
      exact (hN c h).2.2
    · rw [if_neg h]
      exact hO c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) h
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]
  have h2 : (A.erase y).filter (fun c => c ∈ us) = us.toFinset := by
    ext c
    rw [Finset.mem_filter, List.mem_toFinset, Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨⟨(hN c h).2.1, (hN c h).1⟩, h⟩⟩
  rw [h2, List.toFinset_card_of_nodup hnd]

theorem dec_le (w : V → V → ℕ) (y u a b : V) : dec w y u a b ≤ w a b := by
  unfold dec
  split_ifs <;> omega

theorem dec_row {w : V → V → ℕ} {y u b : V} (hyu : y ≠ u) (hbu : b ≠ u) :
    dec w y u y b = w y b := by
  simp [dec, hbu, hyu]

theorem dec_self (w : V → V → ℕ) (y u : V) : dec w y u y u = w y u - 1 := by
  simp [dec]

def MB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → A.card + dsum w A ≤ n →
    degs w A = ds → tau w A g ≤ (b : ℤ)

def SB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
    A.card + dsum w A ≤ n → degs w A = ds → tau w A g ≤ (b : ℤ)

def Good (V : Type*) [Fintype V] [DecidableEq V] (T : Tab) (n : ℕ) : Prop :=
  ∀ (d : List ℕ) (b : ℕ), (getM T d = some b → MB V n ↑d b) ∧ (getS T d = some b → SB V n ↑d b)

def PiecesLe (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (O : Multiset ℕ) :
    List (List ℕ) → ℕ → Prop
  | [], _ => True
  | [m], t => SB V n (↑m + O) t
  | m :: m' :: ms, t => ∃ b r, MB V n (↑m + O) b ∧ PiecesLe V n O (m' :: ms) r ∧ b + r ≤ t

theorem PiecesLe_cons {n : ℕ} {O : Multiset ℕ} (m : List ℕ) {ms : List (List ℕ)} (h : ms ≠ [])
    (t : ℕ) : PiecesLe V n O (m :: ms) t ↔
      ∃ b r, MB V n (↑m + O) b ∧ PiecesLe V n O ms r ∧ b + r ≤ t := by
  cases ms with
  | nil => exact absurd rfl h
  | cons m' ms' => exact Iff.rfl

theorem PiecesLe_map_cons (n : ℕ) (O : Multiset ℕ) (c : ℕ) : ∀ (ms : List (List ℕ)) (t : ℕ),
    PiecesLe V n O (ms.map (fun m => c :: m)) t ↔ PiecesLe V n (c ::ₘ O) ms t
  | [], _ => Iff.rfl
  | [m], t => by
    show SB V n (↑(c :: m) + O) t ↔ SB V n (↑m + c ::ₘ O) t
    rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  | m :: m' :: ms, t => by
    show (∃ b r, MB V n (↑(c :: m) + O) b ∧
        PiecesLe V n O ((m' :: ms).map (fun m => c :: m)) r ∧ b + r ≤ t) ↔
      (∃ b r, MB V n (↑m + c ::ₘ O) b ∧ PiecesLe V n (c ::ₘ O) (m' :: ms) r ∧ b + r ≤ t)
    rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    constructor
    · rintro ⟨b, r, h1, h2, h3⟩
      exact ⟨b, r, h1, (PiecesLe_map_cons n O c (m' :: ms) r).mp h2, h3⟩
    · rintro ⟨b, r, h1, h2, h3⟩
      exact ⟨b, r, h1, (PiecesLe_map_cons n O c (m' :: ms) r).mpr h2, h3⟩

theorem pieces_of_sum {T : Tab} {n : ℕ} (hG : Good V T n) (o : List ℕ) :
    ∀ (ms : List (List ℕ)) (t : ℕ), sumPieces T o ms = some t → PiecesLe V n (↑o) ms t
  | [], _, _ => trivial
  | [m], t, h => by
    show SB V n (↑m + ↑o) t
    rw [← insAll_coe]
    exact (hG _ _).2 h
  | m :: m' :: ms, t, h => by
    have h' : addO (getM T (insAll m o)) (sumPieces T o (m' :: ms)) = some t := h
    obtain ⟨b, r, hb, hr, hbr⟩ := addO_some h'
    refine ⟨b, r, ?_, pieces_of_sum hG o (m' :: ms) r hr, le_of_eq hbr⟩
    rw [← insAll_coe]
    exact (hG _ _).1 hb

theorem star (n : ℕ) : ∀ (us : List V) (w : V → V → ℕ) (A : Finset V) (y g : V) (t : ℕ),
    Symm w → Simple w A → y ∈ A → g ∈ A → us.Nodup → us ≠ [] →
    (∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1) →
    (∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0) →
    A.card + dsum w A ≤ n + 1 →
    PiecesLe V n (((A.erase y).filter (fun b => b ∉ us)).val.map (deg w A))
      (mods (us.map (deg w A))) t →
    tau w A g ≤ (t : ℤ) := by
  intro us
  induction us with
  | nil =>
    intro w A y g t _ _ _ _ _ hne
    exact absurd rfl hne
  | cons u us ih =>
    intro w A y g t hw hs hy hg hnd _ hN hO hm hP
    obtain ⟨hu, huy, hwu⟩ := hN u List.mem_cons_self
    have hyu : y ≠ u := Ne.symm huy
    have h1 : 1 ≤ w y u := by omega
    have hwu' : w u y = 1 := by rw [hw u y]; exact hwu
    have h2 : 1 ≤ w u y := by omega
    obtain ⟨hunot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdy : deg w A y = us.length + 1 := by
      rw [deg_eq_length hnd hN hO, List.length_cons]
    rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
    have d1 := dsum_dec (w := w) hy hu hyu h1 h2
    have d2 := dsum_move (w := w) hy hu hyu
    have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
    have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨huy, hu⟩
    have hfil : ((A.erase y).erase u).filter (fun b => b ∉ us) =
        (A.erase y).filter (fun b => b ∉ u :: us) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
      tauto
    have hin : ∀ x ∈ us, x ∈ (A.erase y).erase u := by
      intro x hx
      have hx' := hN x (List.mem_cons_of_mem _ hx)
      exact Finset.mem_erase.mpr ⟨fun h => hunot (by rw [← h]; exact hx),
        Finset.mem_erase.mpr ⟨hx'.2.1, hx'.1⟩⟩
    have hsplit : restDegs w A y u = ↑(us.map (deg w A)) +
        ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
      unfold restDegs
      rw [map_split ((A.erase y).erase u) us hnd' hin (deg w A), hfil]
    have hmv : degs (move w y u) (A.erase y) =
        ↑((deg w A u + (us.map (deg w A)).length + 1 - 2) :: us.map (deg w A)) +
          ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
      rw [degs_move hy hu hyu, hsplit, hdy, hwu, hwu', ← Multiset.cons_coe, Multiset.cons_add,
        List.length_map]
      congr 1
    have hmoveMeas : (A.erase y).card + dsum (move w y u) (A.erase y) ≤ n := by omega
    have hdecrow : ∀ b ∈ A, b ≠ y → b ∉ us → dec w y u y b = 0 := by
      intro b hb hby hbn
      by_cases hbu : b = u
      · rw [hbu, dec_self, hwu]
      · rw [dec_row hyu hbu]
        refine hO b hb hby ?_
        simp only [List.mem_cons, not_or]
        exact ⟨hbu, hbn⟩
    rw [List.map_cons, mods_cons] at hP
    by_cases hus : us = []
    · subst hus
      have hP' : SB V n (↑((deg w A u + (([] : List V).map (deg w A)).length + 1 - 2) ::
          ([] : List V).map (deg w A)) +
          ((A.erase y).filter (fun b => b ∉ [u])).val.map (deg w A)) t := hP
      have hdec0 : tau (dec w y u) A u = 0 :=
        tau_eq_zero_of_isolated hy hyu (fun b hb hby => hdecrow b hb hby (by simp))
      rw [hdec0, zero_add]
      refine hP' (move w y u) (A.erase y) u (move_symm hw y u) ?_ huE hmoveMeas hmv
      intro a ha b hb hab
      have haA := Finset.mem_of_mem_erase ha
      have hbA := Finset.mem_of_mem_erase hb
      have hay := Finset.ne_of_mem_erase ha
      have hby := Finset.ne_of_mem_erase hb
      unfold move
      by_cases hau : a = u
      · have hbu : b ≠ u := fun h => hab (by rw [hau, h])
        rw [if_pos hau, hO b hbA hby (by simp [hbu]), add_zero]
        exact hs u hu b hbA (Ne.symm hbu)
      · by_cases hbu : b = u
        · rw [if_neg hau, if_pos hbu, hw a y, hO a haA hay (by simp [hau]), add_zero]
          exact hs a haA u hu hau
        · rw [if_neg hau, if_neg hbu]
          exact hs a haA b hbA hab
    · have hmne : (mods (us.map (deg w A))).map (fun m => (deg w A u - 1) :: m) ≠ [] := by
        intro h
        have h' := List.map_eq_nil_iff.mp h
        exact mods_ne (by simpa using hus) h'
      rw [PiecesLe_cons _ hmne] at hP
      obtain ⟨b, r, hb, hr, hbr⟩ := hP
      have t2 : tau (move w y u) (A.erase y) u ≤ (b : ℤ) :=
        hb (move w y u) (A.erase y) u (move_symm hw y u) huE hmoveMeas hmv
      rw [PiecesLe_map_cons] at hr
      have hdegeq : us.map (deg (dec w y u) A) = us.map (deg w A) := by
        refine List.map_congr_left ?_
        intro x hx
        have hx' := hN x (List.mem_cons_of_mem _ hx)
        exact deg_dec_of_ne hx'.2.1 (fun h => hunot (by rw [← h]; exact hx))
      have hO' : ((A.erase y).filter (fun b => b ∉ us)).val.map (deg (dec w y u) A) =
          (deg w A u - 1) ::ₘ ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
        have hmem : u ∈ (A.erase y).filter (fun b => b ∉ us) :=
          Finset.mem_filter.mpr ⟨huE, hunot⟩
        have hfe : ((A.erase y).filter (fun b => b ∉ us)).erase u =
            (A.erase y).filter (fun b => b ∉ u :: us) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
          tauto
        rw [val_split hmem, Multiset.map_cons, hfe]
        have e1 : deg (dec w y u) A u = deg w A u - 1 := by
          have := deg_dec_self (w := w) (A := A) hy (Ne.symm hyu) h2
          rw [dec_comm]
          omega
        rw [e1]
        congr 1
        refine Multiset.map_congr rfl ?_
        intro a ha
        have ha' := Finset.mem_filter.mp (Finset.mem_val.mp ha)
        have hau : a ≠ u := fun h => ha'.2 (by rw [h]; exact List.mem_cons_self)
        exact deg_dec_of_ne (Finset.ne_of_mem_erase ha'.1) hau
      have t1 : tau (dec w y u) A u ≤ (r : ℤ) := by
        refine ih (dec w y u) A y u r (dec_symm hw y u)
          (fun a ha b hb hab => le_trans (dec_le w y u a b) (hs a ha b hb hab)) hy hu hnd' hus
          ?_ hdecrow (by omega) ?_
        · intro x hx
          have hx' := hN x (List.mem_cons_of_mem _ hx)
          have hxu : x ≠ u := fun h => hunot (by rw [← h]; exact hx)
          exact ⟨hx'.1, hx'.2.1, by rw [dec_row hyu hxu]; exact hx'.2.2⟩
        · rw [hO', hdegeq]
          exact hr
      have hbr' : ((b : ℤ) + (r : ℤ)) ≤ (t : ℤ) := by exact_mod_cast hbr
      linarith

theorem sPart {T : Tab} {n : ℕ} (hG : Good V T n) {δ : ℕ} {rest : List ℕ} {s : ℕ} (hδ : δ ≠ 0)
    (h : checkS T (δ :: rest) s = true) : SB V (n + 1) (↑(δ :: rest)) s := by
  intro w A g hw hs hg hm hd
  have h' : (bif Nat.beq δ 0 then true
      else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
      else (subsD none rest δ).all (fun as =>
        leO (sumPieces T (diffL rest as) (mods as.reverse)) s)) = true := h
  rw [beq_false_of_ne hδ] at h'
  have hcard : A.card = rest.length + 1 := card_of_degs hd
  cases hc : Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) with
  | true =>
    exfalso
    have hle : rest.length + 1 ≤ maxL (δ :: rest) := Nat.le_of_ble_eq_true hc
    have hmem : maxL (δ :: rest) ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr (maxL_mem _ (List.cons_ne_nil _ _))
    obtain ⟨a, ha, hda⟩ := mem_degs.mp hmem
    have := simple_deg_lt hs ha
    omega
  | false =>
    rw [hc] at h'
    have hall : ∀ as ∈ subsD none rest δ,
        leO (sumPieces T (diffL rest as) (mods as.reverse)) s = true :=
      fun as has => List.all_eq_true.mp h' as has
    have hmem : δ ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
    have hrest : (A.erase y).val.map (deg w A) = ↑rest := by
      have h0 := degs_cons (w := w) hy
      rw [hd, hdy, ← Multiset.cons_coe] at h0
      exact ((Multiset.cons_inj_right δ).mp h0).symm
    obtain ⟨N, hNdef⟩ : ∃ N : Finset V, N = (A.erase y).filter (fun u => w y u ≠ 0) := ⟨_, rfl⟩
    have hsub : (↑(N.toList.map (deg w A)) : Multiset ℕ) ≤ ↑rest := by
      rw [← hrest, ← Multiset.map_coe, Finset.coe_toList, hNdef, Finset.filter_val]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
    obtain ⟨l, hl, hlsub⟩ := Multiset.coe_le.mp hsub
    obtain ⟨us, hus, husmap⟩ := exists_perm_map (deg w A) l N.toList hl.symm
    have hnd : us.Nodup := hus.nodup_iff.mpr N.nodup_toList
    have hmemN : ∀ u, u ∈ us ↔ (u ∈ A.erase y ∧ w y u ≠ 0) := by
      intro u
      rw [hus.mem_iff, Finset.mem_toList, hNdef, Finset.mem_filter]
    have hN : ∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1 := by
      intro u hu
      obtain ⟨huE, hne⟩ := (hmemN u).mp hu
      have huA := Finset.mem_of_mem_erase huE
      have huy := Finset.ne_of_mem_erase huE
      have := hs y hy u huA (Ne.symm huy)
      exact ⟨huA, huy, by omega⟩
    have hO : ∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0 := by
      intro b hb hby hbn
      by_contra hne
      exact hbn ((hmemN b).mpr ⟨Finset.mem_erase.mpr ⟨hby, hb⟩, hne⟩)
    have hlen : us.length = δ := by rw [← hdy, deg_eq_length hnd hN hO]
    have has : l ∈ subsD none rest δ :=
      subsD_complete rest none δ l hlsub (by rw [← husmap, List.length_map, hlen])
        (fun x hx => by cases hx)
    obtain ⟨t, hsp, hts⟩ := leO_true (hall l has)
    have hne : us ≠ [] := by
      intro h0
      rw [h0] at hlen
      exact hδ hlen.symm
    have hP := pieces_of_sum hG (diffL rest l) (mods l.reverse) t hsp
    have hin : ∀ u ∈ us, u ∈ A.erase y := fun u hu => ((hmemN u).mp hu).1
    have e1 : l.reverse = us.reverse.map (deg w A) := by rw [← husmap, List.map_reverse]
    have e2 : (↑(diffL rest l) : Multiset ℕ) =
        ((A.erase y).filter (fun b => b ∉ us.reverse)).val.map (deg w A) := by
      have hfr : (A.erase y).filter (fun b => b ∉ us.reverse) =
          (A.erase y).filter (fun b => b ∉ us) := by
        ext b
        simp only [Finset.mem_filter, List.mem_reverse]
      rw [diffL_coe, ← hrest, map_split (A.erase y) us hnd hin (deg w A), husmap,
        add_tsub_cancel_left, hfr]
    rw [e1, e2] at hP
    have hfin := star n us.reverse w A y g t hw hs hy hg (List.nodup_reverse.mpr hnd)
      (by simpa using hne) (fun u hu => hN u (List.mem_reverse.mp hu))
      (fun b hb hby hbn => hO b hb hby (fun h => hbn (List.mem_reverse.mpr h))) hm hP
    have hts' : (t : ℤ) ≤ (s : ℤ) := by exact_mod_cast hts
    linarith

theorem pPart {T : Tab} {n : ℕ} (hG : Good V T n) {d : List ℕ} {p : ℕ}
    (h : checkP T d p = true) : ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w →
    ¬ Simple w A → g ∈ A → A.card + dsum w A ≤ n + 1 → degs w A = ↑d → tau w A g ≤ (p : ℤ) := by
  intro w A g hw hns hg hm hd
  have h' : (bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
      else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
        bif Nat.blt e1 e2 then true else
        (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
          leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
            (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2))))
            p)))) = true := h
  have hdne : d ≠ [] := by
    intro h0
    have h1 := card_of_degs hd
    rw [h0] at h1
    have h2 : A.card = 0 := h1
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  cases hc : Nat.blt (sumN d) (Nat.mul 2 (maxL d)) with
  | true =>
    exfalso
    have hlt : sumN d < 2 * maxL d := blt_true hc
    have hmem : maxL d ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr (maxL_mem d hdne)
    obtain ⟨a, ha, hda⟩ := mem_degs.mp hmem
    have h2 := two_deg_le_dsum hw ha
    have hsum : dsum w A = sumN d := by
      rw [← degs_sum, hd, sumN_eq, Multiset.sum_coe]
    omega
  | false =>
    rw [hc] at h'
    have hall : (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
        bif Nat.blt e1 e2 then true else
        (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
          leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
            (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2))))
            p))) = true := h'
    have hns' : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b := by
      by_contra hcon
      apply hns
      intro a ha b hb hab
      by_contra hgt
      exact hcon ⟨a, ha, b, hb, hab, by omega⟩
    obtain ⟨a0, ha0, b0, hb0, hab0, hgt0⟩ := hns'
    obtain ⟨a, ha, b, hb, hab, hgt, hdeg⟩ : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b ∧
        deg w A b ≤ deg w A a := by
      rcases le_total (deg w A b0) (deg w A a0) with hh | hh
      · exact ⟨a0, ha0, b0, hb0, hab0, hgt0, hh⟩
      · exact ⟨b0, hb0, a0, ha0, Ne.symm hab0, by rw [hw b0 a0]; exact hgt0, hh⟩
    have hsplit := degs_split (w := w) ha hb hab
    have hwba : w b a = w a b := hw b a
    have he1 : deg w A a ∈ dd d := by
      refine mem_dd d _ ?_
      have : deg w A a ∈ degs w A := mem_degs.mpr ⟨a, ha, rfl⟩
      rw [hd] at this
      exact Multiset.mem_coe.mp this
    have hE1 : (↑(erase1 d (deg w A a)) : Multiset ℕ) = deg w A b ::ₘ restDegs w A a b := by
      rw [erase1_coe, ← hd, hsplit, Multiset.erase_cons_head]
    have he2 : deg w A b ∈ dd (erase1 d (deg w A a)) := by
      refine mem_dd _ _ (Multiset.mem_coe.mp ?_)
      rw [hE1]
      exact Multiset.mem_cons_self _ _
    have hR : (↑(erase1 (erase1 d (deg w A a)) (deg w A b)) : Multiset ℕ) = restDegs w A a b := by
      rw [erase1_coe, hE1, Multiset.erase_cons_head]
    have hmu1 : w a b ≤ deg w A b := by
      rw [← hwba]
      exact le_deg ha (Ne.symm hab)
    have hmu2 : w a b ≤ deg w A a := le_deg hb hab
    have h1 := List.all_eq_true.mp hall _ he1
    have h2 := List.all_eq_true.mp h1 _ he2
    have hblt : Nat.blt (deg w A a) (deg w A b) = false := by
      cases hb' : Nat.blt (deg w A a) (deg w A b) with
      | false => rfl
      | true =>
        have := blt_true hb'
        omega
    rw [hblt] at h2
    have h2' : (List.range' 2 (deg w A b - 1)).all (fun mu =>
        leO (addO (getM T (ins (Nat.sub (deg w A a) 1) (ins (Nat.sub (deg w A b) 1)
            (erase1 (erase1 d (deg w A a)) (deg w A b)))))
          (getM T (ins (Nat.sub (Nat.add (deg w A a) (deg w A b)) (Nat.mul 2 mu))
            (erase1 (erase1 d (deg w A a)) (deg w A b))))) p) = true := h2
    have hmem : w a b ∈ List.range' 2 (deg w A b - 1) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have h3 := List.all_eq_true.mp h2' _ hmem
    obtain ⟨t, hadd, htp⟩ := leO_true h3
    obtain ⟨x, z, hx, hz, hxz⟩ := addO_some hadd
    have w1 : 1 ≤ w a b := by omega
    have w2 : 1 ≤ w b a := by omega
    rw [tau_ground hw hg hb, tau_dc ha hb hab w1]
    have d1 := dsum_dec (w := w) ha hb hab w1 w2
    have d2 := dsum_move (w := w) ha hb hab
    have c1 : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one ha
    have t1 : tau (dec w a b) A b ≤ (x : ℤ) := by
      refine (hG _ _).1 hx (dec w a b) A b (dec_symm hw a b) hb (by omega) ?_
      rw [degs_dec ha hb hab w1 w2, ins_coe, ins_coe, hR]
      rfl
    have t2 : tau (move w a b) (A.erase a) b ≤ (z : ℤ) := by
      refine (hG _ _).1 hz (move w a b) (A.erase a) b (move_symm hw a b)
        (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩) (by omega) ?_
      rw [degs_move ha hb hab, ins_coe, hR]
      congr 1
      show deg w A b + deg w A a - w b a - w a b = deg w A a + deg w A b - 2 * w a b
      omega
    have hxz' : ((x : ℤ) + (z : ℤ)) ≤ (p : ℤ) := by
      have : x + z ≤ p := by omega
      exact_mod_cast this
    linarith

theorem entry_sound {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) {a b' : ℕ} {l : List ℕ}
    {sp : ℕ × ℕ} (hf : T.find (a :: b' :: l) = some sp) (ha : a ≠ 0) :
    SB V (n + 1) ↑(a :: b' :: l) sp.1 ∧
    (sp.2 ≠ 0 → ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → ¬ Simple w A → g ∈ A →
      A.card + dsum w A ≤ n + 1 → degs w A = ↑(a :: b' :: l) →
      tau w A g ≤ ((Nat.pred sp.2 : ℕ) : ℤ)) := by
  obtain ⟨o, hchk⟩ := find_spec (chkE T O) T _ sp hf hT
  have hchk' : ((bif o then O.any (fun e => beqL e.1 (a :: b' :: l) && Nat.beq e.2 sp.1)
      else checkS T (a :: b' :: l) sp.1) &&
      (bif Nat.beq sp.2 0 then true else checkP T (a :: b' :: l) (Nat.pred sp.2))) = true := hchk
  rw [Bool.and_eq_true] at hchk'
  obtain ⟨hA, hB⟩ := hchk'
  constructor
  · cases o with
    | true =>
      have hA' : O.any (fun e => beqL e.1 (a :: b' :: l) && Nat.beq e.2 sp.1) = true := hA
      obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hA'
      rw [Bool.and_eq_true] at hbe
      have e1 := beqL_eq _ _ hbe.1
      have e2 := Nat.eq_of_beq_eq_true hbe.2
      rw [← e1, ← e2]
      exact hO e he (n + 1)
    | false =>
      have hA' : checkS T (a :: b' :: l) sp.1 = true := hA
      exact sPart hG ha hA'
  · intro hp
    rw [beq_false_of_ne hp] at hB
    have hB' : checkP T (a :: b' :: l) (Nat.pred sp.2) = true := hB
    exact pPart hG hB'

theorem good_step {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) : Good V T (n + 1) := by
  intro d b
  constructor
  · intro h w A g hw hg hm hd
    have hcard := card_of_degs hd
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rcases d with _ | ⟨a, _ | ⟨b', l⟩⟩
    · have hc0 : A.card = 0 := hcard
      omega
    · have hb : 1 = b := Option.some.inj h
      rw [tau_card_one w hg (by simpa using hcard), ← hb]
      simp
    · have h' : (bif Nat.beq a 0 then some 0
          else pickM (T.find (a :: b' :: l))) = some b := h
      have hc2 : 2 ≤ A.card := by
        rw [hcard]
        simp
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        have hb : 0 = b := Option.some.inj h'
        have ha0 := Nat.eq_of_beq_eq_true ha
        have hmem : a ∈ degs w A := by
          rw [hd]
          exact Multiset.mem_coe.mpr List.mem_cons_self
        obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
        rw [tau_deg_zero hw hy (by rw [hdy, ha0]) hg hc2, ← hb]
        simp
      | false =>
        rw [ha] at h'
        have ha0 := Nat.ne_of_beq_eq_false ha
        cases hf : T.find (a :: b' :: l) with
        | none =>
          rw [hf] at h'
          have h'' : (none : Option ℕ) = some b := h'
          cases h''
        | some sp =>
          rw [hf] at h'
          have h'' : (bif Nat.beq sp.2 0 then none
              else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)) =
              some b := h'
          obtain ⟨hS, hP⟩ := entry_sound hT hO hG hf ha0
          cases hp : Nat.beq sp.2 0 with
          | true =>
            rw [hp] at h''
            have h3 : (none : Option ℕ) = some b := h''
            cases h3
          | false =>
            rw [hp] at h''
            have hp0 := Nat.ne_of_beq_eq_false hp
            have hb : (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1) = b :=
              Option.some.inj h''
            have hmax : sp.1 ≤ b ∧ Nat.pred sp.2 ≤ b := by
              cases hc : Nat.ble sp.1 (Nat.pred sp.2) with
              | true =>
                rw [hc] at hb
                have h4 : sp.1 ≤ Nat.pred sp.2 := Nat.le_of_ble_eq_true hc
                have h5 : Nat.pred sp.2 = b := hb
                omega
              | false =>
                rw [hc] at hb
                have h4 := ble_false hc
                have h5 : sp.1 = b := hb
                omega
            by_cases hs : Simple w A
            · have h6 := hS w A g hw hs hg hm hd
              have h7 : (sp.1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmax.1
              linarith
            · have h6 := hP hp0 w A g hw hs hg hm hd
              have h7 : ((Nat.pred sp.2 : ℕ) : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmax.2
              linarith
  · intro h w A g hw hs hg hm hd
    have hcard := card_of_degs hd
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rcases d with _ | ⟨a, _ | ⟨b', l⟩⟩
    · have hc0 : A.card = 0 := hcard
      omega
    · have hb : 1 = b := Option.some.inj h
      rw [tau_card_one w hg (by simpa using hcard), ← hb]
      simp
    · have h' : (bif Nat.beq a 0 then some 0
          else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b' :: l)) then some 0
          else pickS (T.find (a :: b' :: l))) = some b := h
      have hc2 : 2 ≤ A.card := by
        rw [hcard]
        simp
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        have hb : 0 = b := Option.some.inj h'
        have ha0 := Nat.eq_of_beq_eq_true ha
        have hmem : a ∈ degs w A := by
          rw [hd]
          exact Multiset.mem_coe.mpr List.mem_cons_self
        obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
        rw [tau_deg_zero hw hy (by rw [hdy, ha0]) hg hc2, ← hb]
        simp
      | false =>
        rw [ha] at h'
        have ha0 := Nat.ne_of_beq_eq_false ha
        cases hc : Nat.ble (Nat.add l.length 2) (maxL (a :: b' :: l)) with
        | true =>
          exfalso
          have hle : l.length + 2 ≤ maxL (a :: b' :: l) := Nat.le_of_ble_eq_true hc
          have hmem : maxL (a :: b' :: l) ∈ degs w A := by
            rw [hd]
            exact Multiset.mem_coe.mpr (maxL_mem _ (List.cons_ne_nil _ _))
          obtain ⟨x, hx, hdx⟩ := mem_degs.mp hmem
          have := simple_deg_lt hs hx
          simp at hcard
          omega
        | false =>
          rw [hc] at h'
          cases hf : T.find (a :: b' :: l) with
          | none =>
            rw [hf] at h'
            have h'' : (none : Option ℕ) = some b := h'
            cases h''
          | some sp =>
            rw [hf] at h'
            have hb : sp.1 = b := Option.some.inj h'
            obtain ⟨hS, _⟩ := entry_sound hT hO hG hf ha0
            rw [← hb]
            exact hS w A g hw hs hg hm hd

theorem good {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) : ∀ n, Good V T n
  | 0 => by
    intro d b
    constructor
    · intro _ w A g _ hg hm _
      have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega
    · intro _ w A g _ _ hg hm _
      have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega
  | n + 1 => good_step hT hO (good hT hO n)

end DP

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

def UB (V : Type*) [Fintype V] [DecidableEq V] (U : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → ∀ k, k ≤ m → dsum w A = 2 * k →
    tau w A g ≤ (U m : ℤ)

theorem not_simple {w : V → V → ℕ} {A : Finset V} (hns : ¬ Simple w A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b := by
  by_contra hcon
  apply hns
  intro a ha b hb hab
  by_contra hgt
  exact hcon ⟨a, ha, b, hb, hab, by omega⟩

theorem tau_deg_one {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V} (hy : y ∈ A)
    (hd : deg w A y = 1) (hg : g ∈ A) :
    ∃ u ∈ A, u ≠ y ∧ tau w A g = tau (move w y u) (A.erase y) u ∧
      dsum (move w y u) (A.erase y) + 2 = dsum w A ∧ Symm (move w y u) ∧ u ∈ A.erase y := by
  have hne : ∑ c ∈ A.erase y, w y c ≠ 0 := by
    have : deg w A y = ∑ c ∈ A.erase y, w y c := rfl
    omega
  obtain ⟨u, huE, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu := Finset.mem_of_mem_erase huE
  have huy := Finset.ne_of_mem_erase huE
  have hyu : y ≠ u := Ne.symm huy
  have hle := le_deg (w := w) hu hyu
  have hwu1 : w y u = 1 := by omega
  have hwu2 : w u y = 1 := by rw [hw u y]; exact hwu1
  have h1 : 1 ≤ w y u := by omega
  have hdd := deg_dec_self (w := w) (A := A) hu hyu h1
  have hiso := w_zero_of_deg_zero (w := dec w y u) (A := A) (y := y) (by omega)
  refine ⟨u, hu, huy, ?_, ?_, move_symm hw y u, huE⟩
  · rw [tau_ground hw hg hu, tau_dc hy hu hyu h1, tau_eq_zero_of_isolated hy hyu hiso, zero_add]
  · have := dsum_move (w := w) hy hu hyu
    omega

theorem tau_dc_le {U : ℕ → ℕ} {m : ℕ} (h1 : UB V U (m + 1)) (h0 : UB V U m)
    {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y u g : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (hpos : 1 ≤ w y u) (hcase : deg w A y = 2 ∨ 2 ≤ w y u) (hg : g ∈ A)
    (hd : dsum w A = 2 * (m + 2)) : tau w A g ≤ ((U (m + 1) + U m : ℕ) : ℤ) := by
  have hsym : w u y = w y u := hw u y
  have hpos' : 1 ≤ w u y := by omega
  rw [tau_ground hw hg hu, tau_dc hy hu hyu hpos]
  have d1 := dsum_dec (w := w) hy hu hyu hpos hpos'
  have d2 := dsum_move (w := w) hy hu hyu
  have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  push_cast
  by_cases hmu : 2 ≤ w y u
  · have t1 := h1 (dec w y u) A u (dec_symm hw y u) hu (m + 1) le_rfl (by omega)
    have t2 := h0 (move w y u) (A.erase y) u (move_symm hw y u) huE (m + 2 - w y u) (by omega)
      (by omega)
    linarith
  · have hmu1 : w y u = 1 := by omega
    have hdy : deg w A y = 2 := by
      rcases hcase with h | h
      · exact h
      · omega
    have hdd := deg_dec_self (w := w) (A := A) hu hyu hpos
    obtain ⟨u', hu', hu'y, htau, hds, hsym', hu'E⟩ :=
      tau_deg_one (dec_symm hw y u) hy (by omega : deg (dec w y u) A y = 1) hu
    have t1 := h0 (move (dec w y u) y u') (A.erase y) u' hsym' hu'E m le_rfl (by omega)
    have t2 := h1 (move w y u) (A.erase y) u (move_symm hw y u) huE (m + 1) le_rfl (by omega)
    rw [htau]
    linarith

theorem reduce {U : ℕ → ℕ} {m : ℕ} (h1 : UB V U (m + 1)) (h0 : UB V U m) (hpos : 1 ≤ U m)
    {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g : V} (hg : g ∈ A)
    (hd : dsum w A = 2 * (m + 2)) :
    tau w A g ≤ ((U (m + 1) + U m : ℕ) : ℤ) ∨ (Simple w A ∧ ∀ a ∈ A, 3 ≤ deg w A a) := by
  by_cases hlow : ∃ y ∈ A, deg w A y ≤ 2
  · left
    obtain ⟨y, hy, hdy⟩ := hlow
    have hcases : deg w A y = 0 ∨ deg w A y = 1 ∨ deg w A y = 2 := by omega
    rcases hcases with h | h | h
    · have t := tau_le_one_of_deg_zero hw hy h hg
      have h' : ((1 : ℕ) : ℤ) ≤ ((U (m + 1) + U m : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 1 ≤ U (m + 1) + U m)
      push_cast at h'
      push_cast
      linarith
    · obtain ⟨u, hu, huy, htau, hds, hsym, huE⟩ := tau_deg_one hw hy h hg
      have t := h1 (move w y u) (A.erase y) u hsym huE (m + 1) le_rfl (by omega)
      rw [htau]
      push_cast
      have : (0 : ℤ) ≤ (U m : ℤ) := Int.natCast_nonneg _
      linarith
    · have hne : ∑ c ∈ A.erase y, w y c ≠ 0 := by
        have : deg w A y = ∑ c ∈ A.erase y, w y c := rfl
        omega
      obtain ⟨u, huE, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact tau_dc_le h1 h0 hw hy (Finset.mem_of_mem_erase huE)
        (Ne.symm (Finset.ne_of_mem_erase huE)) (by omega) (Or.inl h) hg hd
  · by_cases hs : Simple w A
    · right
      refine ⟨hs, fun a ha => ?_⟩
      by_contra hlt
      exact hlow ⟨a, ha, by omega⟩
    · left
      obtain ⟨a, ha, b, hb, hab, hgt⟩ := not_simple hs
      exact tau_dc_le h1 h0 hw ha hb hab (by omega) (Or.inr (by omega)) hg hd

theorem exists_sorted (s : Multiset ℕ) :
    ∃ d : List ℕ, (↑d : Multiset ℕ) = s ∧ d.Pairwise (· ≤ ·) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  refine ⟨insAll l [], ?_, insAll_pairwise l⟩
  rw [insAll_coe, Multiset.coe_nil, add_zero]
  rfl

theorem class_mem_parts {w : V → V → ℕ} {A : Finset V} (h3 : ∀ a ∈ A, 3 ≤ deg w A a) {M : ℕ}
    (hd : dsum w A = M) (hM : M ≤ 42) : ∃ d ∈ parts 14 3 M, degs w A = ↑d := by
  obtain ⟨d, hdc, hdp⟩ := exists_sorted (degs w A)
  have hge : ∀ x ∈ d, 3 ≤ x := by
    intro x hx
    have : x ∈ degs w A := by
      rw [← hdc]
      exact Multiset.mem_coe.mpr hx
    obtain ⟨a, ha, hda⟩ := mem_degs.mp this
    rw [← hda]
    exact h3 a ha
  have hsum : d.sum = M := by
    rw [← hd, ← degs_sum, ← hdc, Multiset.sum_coe]
  have hlen := three_len_le_sum d hge
  exact ⟨d, parts_complete 14 3 M d (by omega) (by omega) hdp hge hsum, hdc.symm⟩

theorem uOK_facts {U : List ℕ} (h : uOK U = true) :
    1 ≤ U.getD 0 0 ∧ (∀ m, m + 1 < U.length → U.getD m 0 ≤ U.getD (m + 1) 0) ∧
      (∀ m, m + 2 < U.length → U.getD m 0 + U.getD (m + 1) 0 ≤ U.getD (m + 2) 0) := by
  have h' : (Nat.ble 1 (U.getD 0 0) &&
      (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
      (List.range (U.length - 2)).all (fun m =>
        Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨Nat.le_of_ble_eq_true h1, ?_, ?_⟩
  · intro m hm
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h2 m (List.mem_range.mpr (by omega)))
  · intro m hm
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 m (List.mem_range.mpr (by omega)))

theorem u_mono {U : List ℕ} (hmono : ∀ m, m + 1 < U.length → U.getD m 0 ≤ U.getD (m + 1) 0) :
    ∀ k j, j ≤ k → k < U.length → U.getD j 0 ≤ U.getD k 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj _
    have : j = 0 := by omega
    rw [this]
  | succ k ih =>
    intro j hj hk
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact le_trans (ih j (by omega) (by omega)) (hmono k hk)
    · have : j = k + 1 := by omega
      rw [this]

theorem ub_all {T : Tab} {U : List ℕ} (hG : ∀ n, Good V T n) (hU : uOK U = true)
    (hco : ∀ m, m < U.length → coarseOK T m (U.getD m 0) = true) (hlen : U.length ≤ 21) :
    ∀ m, m < U.length → UB V (fun k => U.getD k 0) m := by
  obtain ⟨hpos0, hmono, hadd⟩ := uOK_facts hU
  have hm' := u_mono hmono
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm w A g hw hg k hk hd
    show tau w A g ≤ ((U.getD m 0 : ℕ) : ℤ)
    rcases Nat.lt_or_ge k m with hlt | hge
    · have t : tau w A g ≤ ((U.getD k 0 : ℕ) : ℤ) := ih k hlt (by omega) w A g hw hg k le_rfl hd
      have : ((U.getD k 0 : ℕ) : ℤ) ≤ ((U.getD m 0 : ℕ) : ℤ) := by
        exact_mod_cast hm' m k hk hm
      exact le_trans t this
    · have hkm : k = m := by omega
      rw [hkm] at hd
      have hposm : 1 ≤ U.getD m 0 := le_trans hpos0 (hm' m 0 (Nat.zero_le _) hm)
      have hsimple : Simple w A → (∀ a ∈ A, 3 ≤ deg w A a) →
          tau w A g ≤ ((U.getD m 0 : ℕ) : ℤ) := by
        intro hs h3
        obtain ⟨d, hdmem, hdd⟩ := class_mem_parts h3 hd (by omega)
        have hc0 : (parts 14 3 (2 * m)).all (fun d => leO (getS T d) (U.getD m 0)) = true :=
          hco m hm
        have hc : leO (getS T d) (U.getD m 0) = true := List.all_eq_true.mp hc0 d hdmem
        obtain ⟨s, hs', hsu⟩ := leO_true hc
        have t := (hG (A.card + dsum w A) d s).2 hs' w A g hw hs hg le_rfl hdd
        have : (s : ℤ) ≤ ((U.getD m 0 : ℕ) : ℤ) := by exact_mod_cast hsu
        exact le_trans t this
      rcases m with _ | _ | m
      · have h2 := two_deg_le_dsum hw hg
        have t := tau_le_one_of_deg_zero hw hg (by omega : deg w A g = 0) hg
        have : ((1 : ℕ) : ℤ) ≤ ((U.getD 0 0 : ℕ) : ℤ) := by exact_mod_cast hposm
        push_cast at this
        linarith
      · have h2 := two_deg_le_dsum hw hg
        have hcases : deg w A g = 0 ∨ deg w A g = 1 := by omega
        have h10 : ((U.getD 0 0 : ℕ) : ℤ) ≤ ((U.getD 1 0 : ℕ) : ℤ) := by
          exact_mod_cast hm' 1 0 (by omega) hm
        rcases hcases with h | h
        · have t := tau_le_one_of_deg_zero hw hg h hg
          have : ((1 : ℕ) : ℤ) ≤ ((U.getD 1 0 : ℕ) : ℤ) := by exact_mod_cast hposm
          push_cast at this
          linarith
        · obtain ⟨u, hu, huy, htau, hds, hsym, huE⟩ := tau_deg_one hw hg h hg
          have t : tau (move w g u) (A.erase g) u ≤ ((U.getD 0 0 : ℕ) : ℤ) :=
            ih 0 (by omega) (by omega) (move w g u) (A.erase g) u hsym huE 0 le_rfl (by omega)
          rw [htau]
          linarith
      · have hA : UB V (fun k => U.getD k 0) (m + 1) := ih (m + 1) (by omega) (by omega)
        have hB : UB V (fun k => U.getD k 0) m := ih m (by omega) (by omega)
        have hposB : 1 ≤ U.getD m 0 := le_trans hpos0 (hm' m 0 (Nat.zero_le _) (by omega))
        have r : tau w A g ≤ ((U.getD (m + 1) 0 + U.getD m 0 : ℕ) : ℤ) ∨
            (Simple w A ∧ ∀ a ∈ A, 3 ≤ deg w A a) := reduce hA hB hposB hw hg hd
        rcases r with r | ⟨hs, h3⟩
        · have hadd' := hadd m hm
          have : ((U.getD (m + 1) 0 + U.getD m 0 : ℕ) : ℤ) ≤ ((U.getD (m + 2) 0 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : U.getD (m + 1) 0 + U.getD m 0 ≤ U.getD (m + 2) 0)
          exact le_trans r this
        · exact hsimple hs h3

theorem top {T : Tab} {U : ℕ → ℕ} {m t : ℕ} {tops : List (List ℕ)} (hG : ∀ n, Good V T n)
    (h1 : UB V U (m + 1)) (h0 : UB V U m) (hpos : 1 ≤ U m) (hlt : U (m + 1) + U m < t)
    (htop : topOK T (m + 2) t tops = true) (hm : m + 2 ≤ 21) {w : V → V → ℕ} (hw : Symm w)
    {A : Finset V} {g : V} (hg : g ∈ A) (hd : dsum w A = 2 * (m + 2)) :
    tau w A g < (t : ℤ) ∨ (Simple w A ∧ ∃ d ∈ tops, degs w A = ↑d) := by
  rcases reduce h1 h0 hpos hw hg hd with h | ⟨hs, h3⟩
  · left
    have : ((U (m + 1) + U m : ℕ) : ℤ) < (t : ℤ) := by exact_mod_cast hlt
    linarith
  · obtain ⟨d, hdmem, hdd⟩ := class_mem_parts h3 hd (by omega)
    have htop' : (parts 14 3 (2 * (m + 2))).all
        (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t) = true := htop
    have hc : (tops.any (fun e => beqL e d) || ltO (getS T d) t) = true :=
      List.all_eq_true.mp htop' d hdmem
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · right
      obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hc
      have := beqL_eq _ _ hbe
      exact ⟨hs, e, he, by rw [this]; exact hdd⟩
    · left
      obtain ⟨s, hs', hst⟩ := ltO_true hc
      have t' := (hG (A.card + dsum w A) d s).2 hs' w A g hw hs hg le_rfl hdd
      have : (s : ℤ) < (t : ℤ) := by exact_mod_cast hst
      linarith

end DP

end A340708F

-- Degree table and top-level bound adapted from ajghergich.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1cd6c54925c4aebf36d094ff4adbc1126f1ddcb/proofs/oeis-a340708.R2.H4.lean#L2629-L3196 (via LTS Wiki)

namespace A340708F.DP.Gen
open Tab
def dp20Value (i : Nat) : Nat :=
  bif Nat.beq i 0 then 0 else
  bif Nat.ble i 1849 then Nat.add 1 (Nat.mul 131072 (Nat.sub i 1))
  else Nat.land (Nat.shiftRight 0x9ac0ad6594b0a4b59472a03d940ab6178f12aceb8ecca0998ec299df8d2696178beaa55b8bb695df8b2a98818a5e97418a3e92a387f697e986408e7b8208915781e48cfb7f5285557eb88bd77eb487f57d589f197c5c89f77b7083517b2e83377b227e2779847fe978e0812378647e8f77147e8774d2787b7436948173847a0b7252776371d273af70e0792f6ed474f16bf86ebb6ba46e2f6b146e776a6270b76a4672a369646c1f686e6b9167006c8766e4698d665e6a3f64226777635865ad62ee662162ba64b360ee62e760986513606a65af60386787603862c9601263c15fb863835ea462f35d2c5faf5d2860d15c5860615c3a5e755b4e5da95a405c4f59f45bcf597a66eb59685dfb590a5a4157aa65cf579e59e1571a000157185b21571859cd56ce588756c65f9f562a568b55945fe1554e0001545e563d5440573754360001538c56fd52e85d3f52e8562552d65a2352d4000152980001524c53c7520e54c751e653cb511c545d503452b9501c00014fb200014f6a51f94e6254814df056b54d5c4eb54d2c54f54d2200014d185be24d1200014ce458e54c385c534be059ed4b74541d4b644bf34b6054714ae850414ace4c454ac800014abc00014a7c00014a72512d4a5e4aed4a1c000149484e63492e5091491052374890563748620001484248ef47fe495347f8000147ba4ef7478848d146fa4c4b46f2513f46ce000146c80001467a4ae7466c0001465647b94628498b45d44be145a64a3b4574000145580001454a4ad7453e49b74500498b44fc000144c24783446e0001441247fd4412000143dc4d1743b84aaf439e451d439a46b1434a4b6943240001431a481f430a500b42ae0001428643ad42644af54214444d420a45c941e2000141ce463b4190440f414a49394144450d410e433740f84b9d40f8000140d6000140a4000140764987406a000140520001402042f14018490b3fde00013fc644713f80435b3f4645753f2a42253f0246f53eea3e913ee600013e9843313e9641433e6841f13e5642393e4200013e18409f3df442113dca49273da63d773da044593d8a00013d7a40573d7640113d7600013d5c00013d52415f3d4c41933d283fb93d2800013d0240ad3cfa439f3cf600013cc040293cb200013c30337f3c203f033c1400013b9c3e013b7c3d6f3b2200013afc00013af4402d3ae200013ade41e73ac200013aba3f953a743bb73a703d1f3a043cc339ec3d3539c6000139b6000139b23b4739aa3bc9399a3b9f3996000139620001394c000139003a1d38fc3c0938d4000138a43b43386c39fb3844000138263c9f38263c15380e000138062a4937fa000137d63f4937d439b937b239ab379c0001377e0001376439f1374e0001373200013722387b371c38c73710382b36aa3b01368c3937368838df36880001368039e3367438e5364a000136363ad1362e00013606379135ea391b35bc375b35b00001358e38d135783861356e371b356c4e4f356c452d356000013522362135103841350a363f350637ad3506000134aa354134a2000134783573344e0001343400013422378d340a365533cc000133a4366f339a000133920001338043f5337c341b32f2344532e8000132d2347732a2000132a00001328c000132800001325a345d3232353531e0348731d233d131c8000131be326b31ae329b31ac340131943d1131863965318232673172000131603433313a31e7313a00013106330f30fa31ed30d4331b30c4000130bc000130a2000130863297307e321530463261302c3291300a310930080001300234f2300000012fe600012fe230d52fe200012fc800012f90311b2f7a317f2f6e38292f582fc72f382fa52f1e311b2f1600012eb600012eac32492eac2f7d2ea02f8b2e9a2efd2e6800012e4200012e402eab2e3432b72e2830db2e26307d2e1e2f232e1e2ed12e122e6d2dfe00012de42ee52ddc2f992dd033322d0e00012d042e152cf600012cea2e732cea2e132ce22e012cde318d2cce2de32c5e00012c422ccb2c3c2eed2c322c412c1e2ee22be22d112bd800012bc200012bc02d572bbe2cc52bba00012bac00012ba42c812b9031fd2b8a00012b822c1b2b722d872b6400012b5c2bed2b5632192b482c9b2b3e00012b3800012b0a2cb12b0a00012af82e772af200012ae400012aaa2f652a882ad72a822b812a6e00012a6400012a6030df2a422d772a322a4f2a262a7b2a02000129de2ec929ca000129c829e129c62a8529ae2b61299a0001296a0001294800012936000129282d3529242deb28f0291928e62abf28e22e0928dc297528cc000128c800012898000128582881283229cf2804000127f6000127ec2e6927da28cf27d8000127c8000127a429f127a0280b27902a9927762959276e000127600001274a000127242af527102881271000012702000127002a7f2700289d26fa29eb26f0000126dc000126d628d126d427c226d4277326a027c3269c000126922ba526901d6f268c0001267628b1265a000126462867263a0001261e000126142a2125f8264525ec000125e82f0a25e4000125dc277d25ce000125c4278d25ae260f259826d1258e000125802973256825c92558275325580001252626a12510254d250c0001250400012502263924fc000124e428c724e2000124c6000124bc000124b4000124b2266324a20001248e23b3248c25b324660001244a24d9243c00012436274f2404279f23fc2dd123fa000123f4286f23d0233f23d0000123c4000123c2000123a0000123900001238a25212388000123762465237600012366265b235a249323460001232e0001232c000123242689231c2491231825b923100001230c24e722f0000122ec257122e8000122de000122d0000122ba2599229823a9229600012274000122620001225e2489225223d9224c00012248236f223800012234267f222a25f922122399221028d921f825d321f623c721c6236d21c2132d21bc1ba521b6000121b0000121a6239921a419b1218c0001218a000121722895217022af216225452156228721481fd52134000121320001211e000120f622eb20ea236120ea22b320ea000120e4235520e01f8720de226b20d426f720ce000120c6000120b422d520ae2179209e0001209c000120861f352086000120822189207e21f12066217b20660001206221252042000120361a47202c0001202a21992026000120180001200e0001200021951ffc12351fdc20711fd400011fca20091fc200011fbc20a71fb619fb1fb422391fb0212d1fa6231b1fa621271fa600011fa021651fa000011f8e259b1f8c00011f8a00011f7000011f6200011f5000011f4620a11f3c00011f3600011f2e00011f2825191f1000011f0a20c11f04205b1f04200d1ef600011eec22811edc00011ed400011ecc00011eca20271e6a00011e621eaf1e4c00011e4600011e3e00011e3c00011e2c00011e221e931e1c11111e0e22091e0400011dfa1f071de61eed1dde1dff1dda110f1dd400011dd000011db41e1b1da21f091d9800011d9400011d8a00011d8220fd1d7e1f3b1d7600011d72240b1d7200011d661ec71d60201b1d5a1d7b1d4c1eab1d4200011d141dab1d1220a91d081ded1d001e611cf600011cf422071cf200011ce221891cd600011ccc1eb71cc600011cbe00011cb81ee11cb800011caa1d411ca01dbf1c9e1eab1c9400011c8c00011c8a1e8b1c8200011c801d6f1c7e1cf51c741e2b1c601dbd1c5621771c541db11c4600011c3400011c2200011c1e16f71c101e7f1c0e00011c0600011bfc1d891bf400011bf21d971be600011be400011bdc1c791bd81d5f1bd800011bc81f611bb620151bae1cab1baa1d771b9e1c631b9600011b9200011b8a1cd11b7c1f1f1b6e0f951b6200011b601f821b601f811b5600011b5400011b521cb71b501d3f1b501b831b4a1bf91b2800011b2600011b1a1c411b1a00011b0c1b3f1b0a1d611b0600011b0400011b0000011afc1af51af200011aee00011ae41c091ae000011ade1d6c1ade1d6b1ade1c8b1ac81c491ac41bcd1aba1b411aaa00011a9c1acb1a961b6b1a8800011a801c7b1a7c1b311a6800011a5a1aa31a4a00011a3a00011a361b2d1a3600011a101bcf1a0c1acb1a061b321a061b311a00000119f81adf19e8000119e6000119e2000119de000119d81b2519d01d0b19be1a0519be19e119bc000119a61b3719980001198c1d0b198819e519681b6d19620001195e00011952197519441979193419931932000119241e0f19240001191600011912195319100001190c1acb19080001190419871904000118f4000118f2196f18ec194718e6199b18e6192718e4000118e2198518c2000118b8000118b2177518b01a5918a21c05189e1abf18920001188e1a75188a0001188618a7188219721882197118820001187a00011856000118440001182a18491826000118241a81181c00011818126918160001181219d318021a7517f4182d17f2000117ea000117da000117b617eb17ac000117a20001179617c5179019d3178a18af1776183917760001175c17991754183217541831174e1797174400011742177117381b0317361895173617bb17360001171e1767170617d517060001170217d71702171f170017a116f0000116e4000116e2184f16de000116ca000116b416e916b2171b16ac1831169c16ff169a1abf16940001168816fd16821907167c000116760001166a19511666000116600001165e0001164a17a1164816d1164418ed1644168d164016bd1636184f1628000116261f4716261d5b162616a3161e0001161216b7161200011610176b1600000115fc192115f4162715f20ca115f2000115e4000115ce185115c0000115bc1cbd15bc000115b016cd15ac0001159e0001159217a51586171515861627157a000115760c3b15681649156800011564171715600001155a16cd155a16191554000115521a751552155f154a15e2154a15e115460001153e168915201863151a1435151a000115100001150e1717150e00011502000114fe162714f6164914de000114d8164914d8000114d4000114cc15e514cc000114c213eb14ba17e114b8000114b4151914ac152914a815b114a80001149615b1149015a5149014a1148e00011488148314880001147c15ff147c1557147a13bf146e147b146a147514680001146215571460152514600001145c000114581465144c000114421527144214d51440000114381529142a0001141c00011416000114140001140a14a1140a000113f213fd13f2000113ec000113e2146d13d614d513d6149b13d6000113d413df13d214e313ca103f13be14a313b2000113ac141513aa14a313a2000113a014a31398000113940001138e000113880001138616d313841395137e1539137a13b7137413cd136c0001135e150b135e13fb13520001133e0001133a0001133614e313300aff132e0001132a00011328133b13280001131e13cd131e0001131a1385131813731318132b13140001130e1615130e14e5130800011306142312fc159712f012f912f0000112ee000112ea000112e6138f12e212ed12e2000112da116f12c0000112b8115112ac137312940001129012f912900001128e0001128a000112820001128011171276132d1276000112701585126e127f126a000112680001126212eb12620001125c132d12540001125210ef124e0001124c13fd1248146b12480001124600011240000112360001122c12b5122410c11216000112101227120e0001120412dd12021213120013d511fe000111fc000111f812dd11f0127311f0120d11f00a2111ee000111e8000111e4129911e4122711de124d11de122511d612d511c8000111c212ff11c0000111ba000111b811cb11b4139311b40e7f11b40001119412a9119400011190000111840001117a00011170124d116e0001116811fd116611cb1164000111600001115411bb1152000111501339114a000111421179113c0001113212fd11320001112e0001112a000111260001111a11b9111811e3111612cf1112000111100001110e000110f4000110ec115f10ec000110e4000110e2000110da122110da000110d011c310d0000110cc000110ca11b910ca000110bc125510ba115f10ba000110b6000110ae114d10ac113510aa126d10a4000110a2113510a211171092000110900001108a111b108810f51084123710781117107600011074111b10701099106c0d69106c0001106a000110600001105c000110581087105610ef105210e1105210bd104e0001104210a5103c000110340001102410f510240d411024000110220001101c00011018000110160001100a00011002000110001117100010ef0ffc00010ff210fd0ff200010fee00010fec00010fea00010fe810fd0fdc0ee10fdc00010fd200010fd0101f0fd000010fc810830fc2101f0fc000010fba0ee10fb600010fb200010fa400010fa212050f9c0fe70f9c0fd90f9600010f900ee10f8616250f8614390f7c103f0f7a00010f7800010f7400010f6a00010f6600010f600fd50f5e00010f5408bb0f5400010f520f3d0f5200010f4e0fd90f4c10090f4a00010f480f990f460f5d0f4400010f4200010f400f3d0f3e00010f3c00010f3800010f3600010f300f3d0f2410820f2410810f2000010f1c139b0f1c00010f1a0ff50f120fd30f1200010f0c10a90f0600010f0211600f02115f0f020fe90f0208910f000fa90f0000010efe0f110efc00010ef200010eee0ff70eea00010ee80ed90ee40fed0edc115d0edc0f850eda0fe30ecc08690eca00010ec80ec10ec600010ec40eed0ec200010ebe00010eb40ed90eb400010eb211bd0eb200010eac00010ea20ec10ea000010e9808690e9411eb0e940fd40e940fd30e9200010e9000010e8e00010e8c00010e8200010e7611850e680fcf0e640fc20e640fc10e5a0e930e460e730e440fa30e360e9f0e320f910e220e5b0e1e0ca70e120eb30e0a0ca70e040ca70e000e0d0df810e30df20fa10df20e310de610d10de007e70dda0e130dd00fd30dd00f510dd00ddd0dc607e70dc20e9f0dba0e890db607e70daa0db70da60e710da00e210d940ea50d8c0f1f0d820dee0d820ded0d820db70d7a0d8f0d660f350d660e170d580d710d4c0e730d4c0dfb0d480d9f0d400dc90d3e10ab0d3e0f070d360d8d0d300d510d220e170d220d3d0d1a0d270d160e110d160d810d120f2b0d100f0d0d080d230cf80f030cea0dc90cd80d3b0cd20a7b0cca0d330cc20e110cc00d290cbc0d2f0cba0d820cba0d810cb40e850cb00ccb0caa0d2f0ca80e730ca40d230c9a0d090c9a0ce30c960ca70c9207290c8a0ce20c8a0ce10c840ced0c740ca30c680e2f0c560db10c540cbd0c540c870c4e06fd0c4a0d2d0c4a0d210c460ce10c400ce10c300d9f0c300ce10c2c0c990c2806fd0c200ce10c200c420c200c410c0c0c730c0c0c1b0c000c5f0bfe0c250bfa0b190bdc0b010bda0bef0bd20cc30bd20be70bce0c5f0bca0d9f0bb40c730b9c0c9b0b9c0bcf0b8e0c4b0b8c0abd0b880c5f0b840b870b820b670b7a0c290b780c550b6e0b670b6e0a9f0b640b670b620bad0b500b5d0b500b550b4c0c5f0b440bfb0b380b670b2c0c130b1c0b210b160c1f0b1606490b0e0b1d0b0e0b130b020b110b000b290afa06490af80be30af40b730aee0bb50aee0af50aec06490aea0b9d0ae80afd0ae00c090ae00b9d0ae00b4d0ae00aef0adc0bb50ada0fc30ada0dd70ad40b4d0ad20b4d0ace0b210ac6061d0ac40ae70abe0b1f0ab80abd0ab20b470ab20ab70aae061d0aac0ab10a940b4d0a9408a10a900ac90a840abd0a820b650a7e0aaf0a700d390a5c0b2f0a520aaf0a4c0aa90a4c0a630a360a910a220a270a0e0a570a0a0a8f0a060bc50a000a2b09fa0a2b09f80a1709f00a3709e80bf309e80a1109e60a5709d80a1109ce0a0309ca0b8d09c209df09be09e509b80a2109b209b3098a09e509820a2109800a35097e0a63097c08c9097a0a3509780a3509760a6309700a35096e096f09640b09096208b1095809cf095409c509520af70950098b0950089f094e09c5094c097f094409bb0942098d09400d0309400c990938098d0932098d092c0a7b092c096709280c7b092809810920098509200981091a095109100bcf0910076d09020a0209020a0108fe08ff08f608f708f6080f08f4094908ea09d708e4080f08da080f08d2098508c20ad108c209a908c0096708b4097308b404f508ae09b108a4090108a009cf089e09b1089c0980089c097f089608a10890088b089004f5088609a70886088b087c08c50872090508720873086a085508680873086608ad085a083f084e0833084c093b084408770842085308400929082a08350824087208240871081e049708120877080a0849080407e90800090107fe080b07f8068507f407ed07ee088307ec084107ec068507e207db07dc07ed07dc066b07da088907da07f507d2066b07ce07ed07ce066b07cc087d07ca087907ca07db07c8087107c4087307c4082d07c407e307ac080d07aa07cd07aa046907a6046907a207af079a0962079a0961079a080d079607b5079408020794080107840871077407bf076c078b07640782076407810760079d073a07810738079107360739073008c3072e078d072e0731072807910724075b072207630720084307200757071404050702079f06fe040506fa076306f2040506ee079106e6071d06e4076306e4071b06e2074b06de069906da073506da069906ca069906c8073506c607b906c406eb06b8067906b206e106b2068106ae070b06ae066f06a807e706a8070b06a8067906a2092306a208b906a0066f069e070b069e069f069806cf069206df068a089b068a0781068806a1068206ab068006f7067a06c906740701067406c90674067506720807067206e7067206c9067006b5066c06c9066a06c906680805066806c90668063706620665065e07f3065a06c106580665064c05b70646064b063c071b063207ab063007a9062e05b7062c064b062a070906280629062805b10626063906120613061006250604070105fc07a305fc06f705fa049105f6049105f2049105ee062b05ea06e505ea066905e4066905da064d05d606d105d205d905d005e905ce05db05c605f305c206e305c205e905bc05e905ba05c705b405e905b2063305b2061f05b205df05ae05bb05a805cd059a0647059a05a5059a032b05980629059805a5059405b30592061f059205a5059005a5058c05a5058a0597058205990582058f058205830582032b0580061f057e0599057e058b056e05b3056a06d3055005c5054c057f054405b3053a05a1052a053b052405a1051604290514052305120524051205230510042905060513050604290500054704fe054704f8041704f205a204f205a104f2053d04f0053904ee060304ee041704ec051104ea055904ea053304e2055104d803f504c604bf04c4051104c204d104bc04bf04ba04d904ba04b704b204b704ae066304ae05f904a804ad04a604b704a402a10498049f049605db049402a1048c048b04880502048805010486048b047e055f0474055d0472047f047004940470049304700485046e0509046e0485046e047b046c0485046a054b046a052f046a046b046204cf04620467045a045b0456046d0450044f044e0485044c04c90444050d044404930442050b044204810442044f0440044d043a0465042804650424045104220423041c048d0416048104140505041404830410043b040c043b040a0349040404730404046f04040421040404110402043b040204270402034903fa034903f2046103f2043903ea023f03e2023f03d2040103d0040303d002f103cc03ff03ca02f103c603ef03c402f103be044903b4037f03b2037d03b0046303aa03e903a803e903a603a703a403e903a403d10398037d039603fb039403dd0394037f03920393038e03d3038603910384036903820387037c03d3037c03870376039b0372037d0370055f03700547036a053d0364050703620363035e035f035a035b035801eb0356038b035601eb035201eb035001eb034e0377034e01eb034a0379034a035b0346036f034204770342040d032a03ef0326034f0326034903200337031e0337031403810314032f0312038b0312032b030c032503080389030204150302030302fe037702fa030702e202e502de036102de034302dc034102dc02a102da02a102d202a102d2029902d0029902ca029902c202fb02c0028f02be030d02bc02e702b602b702b4033b02b402dd02b2030102b202b302ae023102a802cf02a8023102a602cf02a202d102a003e102a003c902a002d1029e0293029c02a3029a03bf029602bf029602a30294038f0292038d029202930290038b029002bf0290029102860291028402a3027e0289027202c10270028302700277026802890266029902620263024802550244028102440259024202630242025902400323024002b902400259023e0259023c0259023602c1023202bd02300133022a0259022a02350228029b022601330222022d021c0377021c013b0216013b02160133021402230210024f020602830206024d02060211020202110200028301fc023b01f602c101f602a901f0029f01ee01ef01ec01ef01ea027501ea01ef01e8027301e6027101e2021101e2020101e201e901e0020f01e001e501da01df01d601d701c601d301be020901be020301be01c901b401bd01b400fb01b201bd01b200fb01b000fb01ac00fb01aa01c101a601c401a601c301a601a701a401af019e01e3019e019f019a025f019a01df019401b10190016b018e025f018e01d0018e01cf0186016b01840169017e018b017601b1016e01ed016e01d5016a0191016801cb01680173016201a70162016901620163016001a5015e01a3015e017d015a015b015801690154017b014c0181014a0169014a01670142015f014201430136014901340147012c00f7012a00f7012800f701260143012201930122013f01200123012000a9011e0193011e0141011801190110010f010e010f010401550104013d0102010300fe013300fe010f00fe010500fc01f100fc01eb00f8011500f6011300f4011100ea01e900ea00f300e6018d00e600f300e200eb00e000fb00dc00f100d2017f00d2017900d200e100d200df00ca00d300c8010300c600cf00c400c900c2017700c200c700be012d00b600c100b400eb00b400d300ae00c900ac012100ac011b00a800b100a600af00a6008900a400ad00a4008900a200a3009e0119009e00e3009a00df009a009b008c0097008a00d5008a00cf008800a10086008700820083007e00cd007e00a5007a00a3007a00a1007a008b007a004900740081006e006f006c0099006c0093006c006d006a006b0062009100620075005e0071005a00610052006b005200650052005b004c0051004a0063004a00510046004d00440029003c0049003c004300360041003600370032003300300089002e0075002c0073002a0061002a0031002a002b0028005f0026004f002600290024004d0022003f0020003d001e0031001c002f001c0021001a0025001800230016001b001400190012001300100011000600170006001500060013000600110006000f0006000d0006000b000600090006000700040019000400170004001500040013000400110004000f00020003000137d5000137d30001366500012fd30001281f000128090001277d00011b7b00011a9b0001196f000113bf000112b5000110a5000108730001078d000102150001019b0000ff470000fd930000fc530000fb450000f3770000f2330000f16d0000ee430000eced0000eca90000eba50000e73d0000e4cd0000e1370000e07f0000e0290000dfc90000de3b0000d6db0000d6830000d6750000d6430000d63d0000d5a90000d4210000d2410000ced10000cb4f0000c98f0000c97b0000c8670000c56b0000c4650000c2290000c0fd0000c08b0000c05d0000bf790000bf070000bdc10000bc630000bbd10000bba50000ba270000b8830000b8590000b4c90000b23f0000b2050000b0cf0000ae430000abd70000abb50000aa770000aa030000a9c30000a57b0000a45f0000a4110000a3e70000a2f70000a2850000a2250000a1870000a16700009eb700009e6f00009d8b00009d0b00009c1100009ac70000994900009925000098610000984d000095f30000952b0000937100009359000092970000928f0000914900008ffd00008e5b00008e1300008d3d00008d3100008c21000089b5000088cb00008815000087e3000087bb000086e3000085ed0000843d000083bb0000836d0000827300007fab00007f9700007ed900007e3b00007d5300007be500007b5700007aab0000779b0000769700007683000074cd0000744d00007355000072fb00006fa500006dc100006887000064ed00006381000061f900005f8d00005a89000049d100003e97 (Nat.mul 32 (Nat.sub i 1850))) 4294967295

def dp20Field (x : Nat) : Nat :=
  let u := Nat.land x 65535
  bif Nat.ble u 61439 then u else
    Nat.land (Nat.shiftRight 0xbe000b6806b0000a300ea00009f0008c0098c0058b000887f0887db887d9887d7887d0887cf887ce887c788002820007e7c87e7c77e01a7e00279000750007100f710087100771004710006f0006c00e6c0056b0026b000697f665000600265c7e759000587e6587d8587d7587ce587c758007580045600255000510004f0164f00a4f0004c0004a80e4a000490004800047000450024400d437c9437c743002420074100841002400003f81d3f7f83f7f03f7de3f7db3f7d93f7d13f7d03f7cf3f7c73f0023e7f53e7e33e7dd3e00f3e0073d8a23d7f13d00a3a00039000388373800037000350003482b34017340003300032000300002f00c2f0062f0052f0022e8042e7ef2e7e72e7da2e7d92e7d72e7cf2e7ce2e7c72e00b2e0062e0002d8632d8022d7ee2d7e62d7dd2d7d72d0072d0042c8032c0252c0232c01a2c0122c0002b86e2b0002a83b2a8002a7f82a7f02a7e02a7de2a7db2a7d92a7d22a7d12a7d02a7cf2a7c72a0022a0002900027015270122700a2700927006270002600025000240002304423035230002281c227f7227f0227e7227dc227db227d9227d7227d0227cf227ce227c7220332200b22002220002182a217fe217f6217f52102421022210122100f2100e2100a2100821007210052100421000208222001e2001a2000e2000d20002200001f0001e8d51e82d1e0081d8ca1d7ca1d7c71d0021d0001c81d1b0701b06b1b0001a0001985e198501981b19817198061980419802197f6197f4197ef197e7197e6197dd197d9197d7197ce190201900a19007190021900018964188661885f1885b1880e18801187ec187e6187dd187d8187d7187ce187c71803d1803a1801e1801a180161801518012180101800a180091800818007180061800418002180001796f1704a170321700e17000160b1160001501315011150101500014826148201481e147fd147f9147f6147f5147f1147e31409f1403914034140311402c140221401d1401c1401b1401a140161400f1400e1400d1400c1400b1400a14007140061400514002140001301713016130021300012a91128e7128cc1285d1283b1280d12800127f8127e2127e0127de127db127d3127d2127d1127d0127c71200212000119fc118bf118bc118af118aa118a1118981184a1183a11838118371182a1181d1181c11806117ff117fc117f8117f7117f5117f0117e7117df117de117db117d9117d7117d1117d0117cf117ce117c7110f711062110591105611026110251101f1101d110021100010a4410a3510949108a61085910853108511084e10846108411081810815108141080e108041080310802107f6107f2107ef107ee107e7107e6107dd107da107d9107d7107cf107ce107c7100b3100441003d100351003310026100251001b1001a1001710016100151000e10009100071000410002100000f7cb0f7c70f0a20f07f0f05d0f05c0f0570f0360f0300f02c0f02a0f0240f0220f01a0f0140f0120f00f0f00e0f00a0f0080f0070f0050f0040f0020f000 (Nat.mul 20 (Nat.sub u 61440))) 1048575

def dp20Read : Nat → Nat → Nat → Tab
  | 0, _, _ => Tab.leaf
  | fuel+1, a, x =>
      let next := dp20Read fuel
      let w := dp20Field x
      let y := dp20Value (Nat.land w 4095)
      let t := Nat.shiftRight w 12
      let tail := Nat.shiftRight x 16
      bif Nat.ble t 2 then Tab.node (Nat.add a t) y Tab.leaf Tab.leaf else
      bif Nat.ble t 4 then
        let b := Nat.add a (Nat.sub t 3)
        Tab.node b y Tab.leaf (next (Nat.add b 1) tail)
      else Tab.node a y (next a tail)
        (bif Nat.beq t 5 then Tab.leaf else
          next (Nat.add a 1) (Nat.shiftRight x (Nat.mul 16 (Nat.sub t 4))))

def t0 : Tab := dp20Read 11 1 0x100240023002100760001007400677c710064005700010064005000a6004100a30077000c00210053004100a6000100a400777c7100a400737ce17d76000a000f07310053004000a6000100a300777c7100a400737ce8000100a400737ce07d7600017d737cf77c7d002100a400747ce17d767c717d747cf700017d747cf07d067c717d037c77000c002f0a9f1281002400437c710076000100747ce7002100747ce37c717cf6000a000100747ce37c707cf600017cf37c7700217cf47c717c760029000f074100647ce47c717cf600217cf47c7700017cf47c707c7600217c730027000c00217c7400210026002100240027000c000f0ebf161100237c7000560001005300470021005400437c780001005400437c707ce600017ce37c77002d0021005400447c717ce600217ce47c7700017ce47c707c7600217c730027000c002f0a9100447c7300207c7600017c73002700217c7400210026002900017c7400200026002100230027000100230027002f001f0ec100247c7400217c7600217c74002700017c7400200026002100230027000c0021002400210026002100240027000c00010024002000260021002300270001002300270021002400230028000f087f138f197
def t1 : Tab := dp20Read 11 2 0x100240020007600210073006700010073006001360001013300e7005c7c710074006101360051013400e70001013400e300a001a6000a004f07310024006001260051012300e70001012400e300a8004100e400a101a60079000100e400a001a6007101a37dd7000101a47dd07e767d797cef053f10b100240023005101060001010400d7004100d400a7000100d400a001a6007101a37dd7000c7c7100a3007101a6000101a47dd77ce101a47dd37d717e76000a000f073100a3007001a6000101a37dd77ce101a47dd37d78000101a47dd37d707e7600017e737d977cfd7c7101747dd47d717e767cf17e747d9700017e747d907db67d017db37d17000c7c7f0a9f128f18310024002000b6004100b30097000100b4009300787c710094007100f67ce900010094007000f67ce100f37d77000100f47d707d967cf97c7f04a1008400737ce100f6000100f47d777c7100f47d737cf17d96000a000100f47d737cf07d9600017d937d077c717d947d017d167c79000f074f0fb100637ce000e6000100e37d777c7100e47d737cf8000100e47d737cf07d9600017d937d077c7d002100c47d747cf17d967c717d947d0700017d947d007d167c717d137c77000c002f0a9100847cf37c707d0600017d037c7700217d047c717c76002900017d047c707c7600217c730027000100230027002f001f0ecf179f1a2
def t2 : Tab := dp20Read 11 2 0x100240023002100d6000100d400b7004100b3009101f60009000100b3009001f6000101f30167007101f4016300f8000f02b100a4009101e6007101e40167000101e4016300f07f56000a7ce1016400f17f567d717f547e77000c000f0e610024008001b6007101b30157000101b4015300f87ce1015400f17f567d790001015400f07f567d717f537e7700017f547e707f067d997cff0531012400f37d717f5600017f547e777cf17f547e737d917f06000a000102447e737d907f0600017f037db77d017f047db17de67d19000f075f0fbf16a100240023006101660001016401277ce1012400e70001012400e07f167d717f137e67000c7c7100e37d717f1600017f147e677cf17f147e637d917f06000a000f073100c37d700226000102237e677cf102247e637d98000102247e637d907f0600017f037db77d0d7c7101c47e647d917f067d017f047db700017f047db07de67d117de37d27000c7c7f0a9f128100a400837cf17e3600017e347d977c717e347d937d017db6000a000101247d937d007db600017db37d177c717db47d117d267c79000f074100e47d847d017db67c717db47d1700017db47d107d267c717d237c77000c00217d147c717c7600217c740027000c000f0ebf161f1a6
def t3 : Tab := dp20Read 11 3 0x100240024002100960021009400870001009400800206007102030197000c002100240083007101f600010196006101940137000f000100240070018600610183013700010130037600e80051013300e1037600010374026700ac000f0c410024002300610166000101260051012300e1036600090001012300e0036600010363026700a10364026301a8000f01b1011400e1035600a10354026700010354026301a080e6000a0071026401a180e67dd180e47f67000c000f0e6f15810024002001060051010300d70001010300d0033600010333025700ac0041010400d1033600a10334025700010334025301a080e6000a007f073100e400d0031600a10313025700010314025301a80071025401a180e67dd90001025401a080e67dd180e37f67000180e47f6080667e797d7f054f10e1002400b300a102c6000102c402370071023401a70001023401a080e67dd180e37f67000c7ce101a37dd180e6000180e47f677d7180e47f637e718066000a000f073101737dd00446000104437f677d7104447f637e78000104447f637e708066000180637f077d9d7cf103947f647e7180667d9180647f07000180647f007f867db17f837de7000c7d0f0a9f129f183f1a7
def t4 : Tab := dp20Read 11 2 0x1002400200166006101630127000101630120047600010473033700ec7ce101440121046600e1046403370001044403337f108226000a7d7f073101240100042600e1042303270001042403237f187d7103247f1182267e69000103047f1082267e618223802700018224802081c67f097d9f055f10e1002400e300c103a6000103a402e77d7102e40227000102e4022082067e6182038027000c7cf102237e6182060001820480277d91820480237f0181c6000a000f073101c37e6081e6000181e380277d9181e480237f080001057480237f0081c6000181c37f877dbd7d01046480147f0181c67db181c47f87000181c47f8080067de180037e07000c7d1f0a9f129f1831002400a002660081026301e70001026401e37e387cf101e47e317fe67d99000101a47e307fe67d917fe37ef700017fe47ef07f867db97d0f0531016401237d917fd600017fd47ef77d017fd47ef37db17f86000a000102c47ef37db07f8600017f837de77d117f847de17e067d29000f075f0fb100e37d807f9600017f937ee77d017f947ee37db8000102a47ee37db07f7600017f737de77d1d7c7102247ec47db17f767d117f747de700017f747de07e067d217e037d37000c7c7f0a9101447da37d107de600017de37d277c717de47d217d367c7900017dc47d207d367c717d337c7700017c730027002f001f0ecf179f1a2
def t5 : Tab := dp20Read 10 3 0x100240023002000f6000100f300d7002100f400d1037600b9000100e400d0036600b1036302a7000102a301f7009f0021002400c300b10336000102960091029401f70001028401f005b6016105b38037000c007f0af1002400a002660091026301e70001026401e005a60169007101e3016105a6000105a4803700fc000101d30160059600010593803700f1059480337f580001058480337f5082a6000182a380477e7d7d7f0d6f149100240023008102160001021401b7007101b3015105660009000101b3015005660001056303d700f1056403d37f58000f02c101840151053600f1053403d70001053403d37f5082a6000a7d7103d47f5182a67e7182a48047000c000f0e610144012004c600f104c303a7000104c403a37f587d7103a47f5182a67e79000103547f5082a67e7182a38047000182a4804081d67f097d9f055102c402437e7182660001826480477d91826480437f0181d6000a000105c480437f0081d6000181d37f877db181d47f8180067de9000f076f0fbf16bf19a
def t6 : Tab := dp20Read 11 3 0x100240024002101660021016401370001016401300586010105830447000c005101440133010105660001044600d104440337000f000101140100042600d104230337000103300a16025800a1033302510a1600010a14070701ac000f0b61002400e300d103d60001031600a10313025109f6000900010313025009f6000109f3070701a109f4070380e8000f01c102c4025109a601a109a40707000109a4070380e086d6000a7dd1070480e186d67f6186d48377000c000f0e6f1581002400b002c600a102c30237000102c3023009860001098306e701ac007102940231095601a1095406e70001092406e380e086d6000a7ddf07310244020008d601a108d306b7000108d406b380e87dd106b480e186d67f690001062480e086d67f6186d38377000186d48370862680697e7f058f10f101d401b3017107860001078405d77dd105d40447000105d4044086667f6186638377000c7d7104437f6186660001866483777e718664837380618626000a000f073103937f6085f6000185f383777e7185f48373806800010b348373806086260001862381d77f0d7d91093482d4806186267f01862481d70001862481d083b67f8183b38007000c7dbf0a9f12af183f1a8
def t7 : Tab := dp20Read 10 4 0x100240023002000960001009300870021009400810206007900010024008001f6007101f30197000101e3019006a60001069304e7013c006f08b100240023007101d6000101d3018006860009006101c4018106760131066404d7000c000101a4017006460131064304c7000104c3037700e104b403710b460269000f08cf120100240023002001a6000101a30167006101a401610626012900010194016006160121061304a7000104a3036700ef003101640153012105d60001049600e104940367000103600b3602610b3382b7000b00af0ad101240110045600e104530357000103500b26026800a1035302610b2600010b2482b701ac0001034302600b1600010b1382b701a10b1482b380e800010a2482b380e086d6000186d383777f6d7ddf0d3f13ef18c
def t8 : Tab := dp20Read 11 2 0x10024002300a102e6000102e402670081026301e1078600090001022301e007760001077381677e31073481637fe8000f02d101e401a107267e3107248147000106e481437fe084a6000a7d9104f47fe184a67ef184a481b7000c000f0e6101a4016006660121066304e70001066404e37fd87d9104e47fd184967ef9000104247fd084967ef1849381b70001849481b083a67f897dbf0561036402c37ef183f6000183f481b77db183e481b37f8183a6000a0001070481837f8083a6000183a380077de183a4800180d67e09000f077f0fbf16b10024012300e105260001052404277d8104247f97000103a47f9083d67ee183d38177000c7d0102a37ee183c6000183c481777db1836481737f718386000a000f073102237ec083960001839381577db1839481537f78000106c481537f7083860001838380077ded7d11056480a47f7183867de18384800700018334800080d67e0180d37e27000c7d2f0a9f129101a401437da180b6000180b47f477d1180947f437de17ff6000a000103447f237de07ff600017ff37e077d217ff47e017e267d39000f075102647ed47dc17fc67d217fc47e0700017fa47e007e267d317e237d47000c7c717df47d317d467c717d447c77000c000f0ebf161f1a6
def t9 : Tab := dp20Read 11 3 0x100240024002101e6002101e401a7000101c401a007a60161078305f7000c006101a4018301610766000105e6012105c40477000f00010164014005a6012105a30467000104608746033800e10443033187260001871484877f1c000f0c5100240123010105260001042600e1042303210d6600090001040303200d5600010d5384777f110d3484738228000f02e1038403010ce67f110ce4846700010cc4846382208a66000a7e61093482218a6680218a648507000c000f0e6f1581002400e003a600c103a302e7000103a302e00c9600010c938417022c7d71034402e10c6602210c64841700010c04841382008a46000a7e6f073102e402800ba602210ba308e700010ba408e382087e6108e482018a468029000107d482008a4680218a43850700018a448500898681c97f0f059f11010264022301c10a6600010a6408277e61082481e7000107a481e089e6802189e38507000c7d910573802189a6000189a485077f018914850381c18986000a000f07310463801088c6000188c384e77f0188c484e381c800010e3484e381c089860001898383b77f8d7db10b64842481c189867f81898483b70001890483b085d6800185d380d7000c7def0a9f12bf183f1a8
def t10 : Tab := dp20Read 10 3 0x1002400230020027600010273021700810274021109a601b9000102440210097601b109730757000107530567015f0041020401e301b1090600010726015107240567000106f40560894603d189438597000c00ff0af101a4018006b6015106b30537000106b40530893603d900f1053303d189360001893485977f5c000104b303d010760001107385977f511074859382a800010ed4859382a08bf600018bf385e7804d7e7f0d7f14a100240143012105e6000105e404c700f104c303a1100600090001047303a010060001100385777f510fb4857382a8000f02e103e403510f267f510f24851700010e04851382a08bf6000a7e710a4482a18bf680418bf485e7000c000f0e61034402c00cd602410cd309b700010cd409b382687e7109b482618b268049000108a482608b2680418b2385e700018b2485e08a1681d97f0f0591070405c380418a9600018a9485e77f018a7485e381d18a16000a00010f44853381d08a1600018a1383b77f818a1483b185d68009000f07af0fbf16cf19a
def t11 : Tab := dp20Read 10 4 0x100240024002101160021011400f70001010400f0045600d104430377000c0021002400e300d104260001036600b1035302a10b560009000f0491002400c0033600b1033302970001032302900b2600010b13082701fc009102f402810ae601f10ad408170001080305b08a560009016f049f0fc10024002300a102e6000102e302600aa60009009102d402610a9601e10a8407e7000c0001028402500a3601e10a3307d7000107d305a7016107c405a18a368039000f08e10224020301d10976000107760161077405970001076405908a0680318a0385b7000c00f10583803189f6000189f485b77f51111485b382a18bf6000a000f073f11ef17f
def t12 : Tab := dp20Read 11 3 0x100240024002103e600b103e40357000103b40350104602c110130cb7000c00a10364032302c10fc600010c8602310c540987000f000102d402900c0602310c03095700010950913606e801a1092306e19136000191148ba780ec000f0b810264024302010b16000108d601a108d306b11de600090001084306b01de600011de38b7780e11d648b7386d8000f0311075406211c6680e11c648af700011ad48af386d096f6000a7f6113a486d196f6837196f48d57000c000f0e6f158101d401b007860171078305d70001078305d01bc600011bc38aa7044c7dd106e405d11b2604411b248aa7000119748aa3866096b6000a7f6f07310604053018960441189312b70001189412b386687f6112b4866196b6837900011044866096b6837196b38d57000196b48d5096368629806f05df112104f40453039115760001157410a77f6110a485f700010f6485f095e6837195e38d57000c7e710b3383719586000195848d57806194248d5386219636000a000f0731093382d092a6000192a38cc7806192a48cc3862800011dd48cc386209636000196338a2781dd7f0118548ac48621963681d196348a27000194848a208e7683b18e7385d7000c7f8f0a9f12ef183f1a9
def t13 : Tab := dp20Read 10 4 0x100240023002001660001016301370021016401310586010900010144013005660101056304470001054304401356000113330e37033c00df08c100240113010105160001051304201306000900d104f4042112e6033112c40e17000c0001047404001246033112430df700010df30a1702510dd40a1192460709000f08ff12010024002300e004960001049303d700d1049403d1121603190001044403d011c6031111c30da700010da309f7025f006103c40383031110f600010d5602510d5409f7000109f09236070192338bc7000b01af0ad1030402c00c8602510c8309a7000109a091d6070801a109a3070191d6000191d48bc780ec000108c307001f4600011f438bc780e11f448bc386d800011c448bc386d096f6000196f38d57837d7f6f0d9f13ff18a
def t14 : Tab := dp20Read 11 4 0x1002400240023002100b6000100a60021002400a40098000100240024009102d30277008102b402610b460209000f01a100240023008102560001024301f008b600090071022401e1089601910696000b000f0ad1002400240021022301d70071021401d108660189000101c30180067600010660161604d8013d006101a4017106460131063304c115e600090001060304b015b6000115a30fd7037115640fc30b48000f01ef0e6f152100240023002101a6000101a301600626000900610194016106160121060304a115860009000e00010164015005d6012105d30497000105c304901546000115330fa7036c00e10584048114f6036114e40f9700010f830b3094160009026f049f0fd100240123011105560001055304501486000900e1054404511476035114640f57000c000104c4044013e6035113e30f4700010f430b2702610f340b2193f682b9000f08f1040403c30341129600010eb602610eb40b1700010b1093d682b193d38ca7000b01a10a2382b19346000193448ca780e120a48ca386d196f6000a000f073f11df17ef1a1
def t15 : Tab := dp20Read 11 2 0x100240120052600e105230427000104a3042089b60001897386577f9c7d81042403a111367f9110b4865700010fb4861383d08e26000a7eef073103a40320102602a11023860700010fa4860383c87ee10bb483c18e268179000109c483608e1681718e13880700018df488008db683897f7f05af1111032402a302210e2600010e240b277ec10b248397000109a483908dd681518dd387d7000c7db106c381518dc600018dc487d77f718c8487d383818db6000a000f0731056380a08c5600018c5387877f718c4487838388000111a4876383808db600018db385c7800d7de10de4856483318d8680018d8485c700018c9485c0889680d1889381a7000c7e0f0a9f12cf1831022401a0092601410923827700010824827380b87da1062480b187567f4900010524809087367f418733832700018664832085a67ff97def0571042403437f2186b6000186b483177de1852483137ff185a6000a0001088482537ff085a6000185a380d77e01858480d181a67e29000f078f0fb102637ed084f6000184f382477dc184b482437fc80001084482337fc085560001855380c77e0d7d21066480f47fa185467e01854480c70001845480c081a67e2181a37e57000c7d3f0a9103847f337df08086000180837e277d3180547e217e567d4900017fb47e107e567d417e537d5700017d537c777c7f017f0edf17af1a4
def t16 : Tab := dp20Read 10 3 0x100240023002003660001036302e700a1032402e10d360269000102e402a00d2602610ce30a37000109f3078701ef005102a4026302210c66000109e601e109a407770001092407308d2681618d138867000c7e3f0af1022401e0092601a109230727000108e407208cf681497e3106e381418ce600018cd488577fec000105e304f08cb600018cb388377fe115d4883384a8000112d487e384a090460001904388e781bd7eff0d8f14b1002401a3016107e6000107e406670121066304e18c360009000105a304e08c1600018c1387c77fd1149487c38498000f02f104e4042114667fd1146487b70001127487b384909036000a7ef10d148491903681b1903488e7000c000f0e6104240360122602c1122386f70001116486f383f87ef10cf483f1900681b900010ac483e08fc681b18fc388e700018f0488e08e5683a97f8f05a108a4070381818ea600018ea488a77f818d6488a383a18e56000a00011244879383a08e5600018e5385d780018de485d1889680d9000f07bf0fbf16df19a
def t17 : Tab := dp20Read 11 3 0x1002400240021052600e105240467000104c4046015a603a1154310d7000c00c10464040303a114e6000110a602e110440c97000f000103a403400fe602e10fe30c6700010c6096e6841802210c03841196a6000196848fd7820c000f0c61032402e302810ea600010ba602210ba308e19656000900010ac308e095f6000195f38fb7820126d48fb38a48000f0321094407d125e6820125e48f97000122c48f938a409de6000a802118e48a419de685019de49277000c000f0e6f1581026402200a6601c10a630827000109e3082094e6000194e38f2781ec7e6108c407a124a681e124248f27000120c48e9389e09da6000a802f073107a4068021e6057121e38e3700011fe48e3389a88021182489a19da68509000114c489109d7685019d73927700019c6492709cf6898981cf05ef11310664056304611c6600011c6416278011162488c70001147488c09c1684e19c139207000c7f010e3384e19b1600019b14920781c198a4920389819cf6000a000f07310b63842098d6000198d390e781c197e490e3898800012564906389809cf600019cf38e6783bd7f811e648d7489019c4683b19c448e67000199848e60952685d195238897000c800f0a9f12ff183f1aa
def t18 : Tab := dp20Read 10 4 0x100240023002001e6000101e301a7002101c401a107860169000101a4018007660161074305e70001070305c01a36000119f31347047c012f08d100240163014106e6000106c305a019b600090121068405811976046119141317000c000105c4054018a60441188312d7000112b3872703311254871198768489000f093f120100240023012006260001062305270101060405211836042900010584050017e6042117c31257000112330d67032f007104e40483040116a6000111e6032111c40d5700010d3098168471980390a7000b7f1f0ad103e4038010a6030110a30ce700010ce097d684687f110cc3846197d6000197849097822c00010b3309309736000197339077822128a490738a68000123f48ff38a609e4600019e439277850d802f0daf140f18d
def t19 : Tab := dp20Read 10 3 0x100240023014007060001070305e7012106b405e11c5604c90001062405901bc604c11b7315c700011573100703af00810584050304711a46000114e603a114941007000112e40fb09b3685719b3392c7000c7f5f0af1046403e01366035113630f27000112440f209ae685197f510e0385119ae600019a9492c782ac00010c630a4099c6000199c392b782a12e1492b38bf80001279491f38bf0a1760001a17393b785ed804f0dbf14c10384034302c11036000110340cd702410cd309b19956000900010bf309b098e6000198e3918782612c0491838b28000f03310a4408a12a5682612a5491470001260491438b20a136000a80411b548b21a13685e1a13493b7000c000f0e6108840700255605c125538fa7000122d48fa38a9880411a348a91a05685e9000116b48a709f6685e19f6393b700019ec493b09ed68a1981df05e112440f4385319dc600019dc4933781d19a5493338a119ed6000a0001284491238a109ed600019ed38e7783b19d648e71952685d9000f07ef0fbf16ff19a
def t20 : Tab := dp20Read 10 4 0x100240024002102d6002102d40277000102a402700c2602110bf309a7000c00810264024302110bb60001097601b10943075121160009000f0491020401e0090601b109030727000108d3072020a60001207317f7056c0151081406f11fe605611fb417c70001179389409d16000903df049f0fe1002401a3018108360001083306b01f660009015107b406b11f1605311e941757000c000106e406301dc605311dc3170700011703893703d1168489319ce68599000f094105e4056304b11b76000115b603d115b410770001141410709c9685919c939317000c7f510ed385919b9600019b94931782a12fd493138bf1a176000a000f073f11ef17f
def t21 : Tab := dp20Read 10 4 0x1002400240020013600210133011700010124011300f800210024010300f10526000104f3044013d6000900df00010024002400e104d3042700d104a4041113860369000103e303500f0600010ed30b4702ac00bf0b510024002300c103d6000103c303300eb6000900b1039403210e8602910e440b17000c0001032402f00de602810dd30ae700010ad02596081801f10a9308012556000125048f1705bc000f0baf136100240023002003660001036302e700a1035402e10dc602690001030402d00d7602610d630a9700010a80250607e801ef01d102a4028302510cb600010a3601e10a2307d124a60009000109c307c02446000124338ee705a123c48ed38a38000f020f0eb102240200097601d1097307770001096307702386000123731a37059c01610894076122a6059122941a3700011a238a009ea60009803f04910764069020960581209319570001195389f7803117b489f19ea685b90001154411109e0685b19e03939700019d349390a1768bf982af05ff102f165f19c
def t22 : Tab := dp20Read 11 3 0x10024002401d10ae601b10ae4093700010a4409302ef607812e5324d7000c01710964089307812d760001243605d123941bc7000f000107b406e022b605d122b31b2700011b20ab268aa8044119738aa1aaf60001aa74a017866c000f0c8106a4060305311f16000118960441189312b1aa5600090001162312b0a8d60001a8d39fa7866154849fa396b8000f0371139410414fe686614fe49f27000148c49f2396b0b536000a837134d496b1b5368d51b534a437000c000f0e6f158104f4045015760391157310a70001143310a0a7760001a7739e8785fc7f6112b40f614dc685f14dc49e87000145549e2395e0b4e6000a837f073110240db047760b3147739d57000142c49d539588837132c49581b4e68d5900012b749420b2968d51b293a4370001b184a430b4969639862f064f11610d540b3309313ae600013ae42db782d12db492a70001297492a0b0e68cc1b0e3a307000c80611dd38cc1b0160001b014a3078621ac54a3039631b496000a000f073118538ac0ab860001ab83a1c78621ab74a1c3963800014f94a0339630b4960001b4939fb78a2d81d140749c249481b2068a21b2049fb70001ae249fb0a9168e71a9139527000c83bf0a9f132f183f1ac
def t23 : Tab := dp20Read 10 4 0x100240023002003e6000103e3035700b103b40351101602c90001036403200fc602c10f930c8700010f130c5039b6000139332ac7098c023f08f102f402d302910ed600010ea30c0038c6000902310dc40bd13846095137442a47000c00010c640af03606092135d329c700012993913706e128349111acd68ba9000f096f12010024026302400d5600010d530b1702010cc40b11358608d900010bd40a80348608d1340328d7000128531de706bf00b10a840993084131b60001275606b126d41de700011d60aca68b71aca3a217000b80ef0ad1084407502486062124831c6700011c60ac268af880e11ad38af1ac260001abb4a21786dc0001177313a0aac60001aac3a1a786d15774a1a396f800014c249f7396f0b7460001b743a4378d5d837f0def141f18b
def t24 : Tab := dp20Read 11 4 0x1002400240023002101c600010196002101a4019401680001002401740161080306d7013107b406b121060589000f01a1002401430131068600010663056019760009010106140541192604411336000b000f0ad100240024011106030517010105e4051118a60429000104f3042012e6000112c042860e18033d00d1047404011246033112230df142160009000111530dd041460001412399f70a11400499e39248000f024f0e6f15310024002300e104960001049303d01216000900d1044403d111c6031111730da140c60009000e000103c4038010f6031110f30d57000110a30d503ff600013fa32f7709fc02510f440d013e4609f13df42f2700012ed39230af860009070f049f10010324030302c10f8600010f830c803db6000902510ea40c813cd609a13bf42e57000c00010d340ba03a8609a13a832d7700012d7391d707012ac491d1af868bc9000f09610b440a3308c1347600012956070129541f4700011f40aea68bc1aea3a297000b80e11c438bc1ad760001ad74a29786d15c44a29396f1b746000a000f073f11df17ef1a1
def t25 : Tab := dp20Read 10 4 0x100240024002002260021022301e70001021401e301a8002101e401d301a109860001094307c025b60009016f0001002401a4019109030797016108c40781253606190001074306001c9600011c53157704ac012f0b7100240163015107160001070305d01c160009012106c405c11bd604911b841537000c00010604058304811ac314f7000114e04b760f98036114930f814b3600014ad49be70b3c000f0b0f127100240023012006560001065305570111064405511a960459000105c4054304511a031477000114604aa60f58035f007104c4044113e6035113d30f414a260009000112630f3048a6000148a39b870b2144249b7393f8000f025f0e61040403c01296034112930eb7000111a30eb045460001445332d70b1c026110440dc142f60b11420432d7000131e393d0b1c6000982bf04910e140c603e760a213e73308700013083934782b12ce49341b1c68ca90001288420a0b0a68ca1b0a3a3570001af04a35396f886df03bf0f8f162f198
def t26 : Tab := dp20Read 9 5 0x100240024002000b6002100b300a70001002400a002e60099002100240023009102d6000102b302600b160009008f000100240023002002b6000102a302570081028402410ae601f90001025402200ab601e10a93088700010a3308602826000127c31e17068c019f08ef10b100240024002102760021026402270001024402100a7601d10a530857000c0071020401f301c10a16000109e3083027760009018109740801270606611db6000b000f0ad1002401b401a1095307d70171092407c1264606490001079306301d4600011d1315d704cc0131071406011c9604b11c5415a700011560a6460fc1a6139c07000b037f086f121f181
def t27 : Tab := dp20Read 11 2 0x10024022301a10b2600010a24092701410823827190d6000900010723062090c6000190538bb780b11ad48b438758000f0301062405218fe680911b348b17000117448ab387309676000a7f41106486619666832196248d47000c000f0e61052404201926034119238a87000116248a8386b87f21104486b19616831900010d64852095c6831195c38d37000194448d30945685a97fff05b10aa4088382519406000193e48c777ff190148c6385a19456000a000116448993858093c6000193c3888780d1928488818be681a9000f07cf0fbf16e104240323026114260001122487f77ed10e2484f700010c2484b09356824192e38c27000c7dc10843823192d6000191c48c077fc18f448ad385519326000a000f0731066380f091e6000191e38b877fa18f348b838548000115c489638540930600019303887780cd7e0110e486c48451926680c19254887700018ec488408bd681a18bd38297000c7e2f0a9f12d104a403837f3188f6000188d484477df18694843380818826000a000109c482c3805088160001881381977e2186a4819182967e59000f079106e481347fb186867e1186748127000184c4810082867e5182837e97000c7d4180747e417e967d517e847d67000c000f0ebf161f1a6
def t28 : Tab := dp20Read 11 3 0x10024002400210726012106a406270001062405a01d3605211cb316c7000c00e105a4052304a11ca6000116b6042115b48977000f000104a40420162603a115a31137000110b09db686587f910fb386119d9600019d24959783dc000f0c71042403a3032114260001102602a10fa386019d46000900010da30bb09d0600019ca3954783c1331495338e28000f03410ba409c19b46836132d4950700012ce494d38e10a636000a81711f748df1a5f68801a5a49887000c000f0e6f1581032402a00e2602210e230b2700010ca30b209af600019aa394a7839c7ec10b2409a19a6683912fd4947700012a6493638dd0a596000a815f073109a408202e2606c12e23938700012ab493838dc881511f648dc1a55687d900011a048c80a53687d1a53398570001a2a49850a5c68db9838f060f1141082406a30561282600012724915780a11e348c57000119c48c40a4968781a3b39827000c7f7111a38761a3760001a254979783819ee497438db1a5c6000a000f07310de38560a1960001a193972783319eb497238d8800012e6494f38d80a5860001a58394c785cd8001246490848c91a3a685c1a39494c700019f5494609cb688919cb38be7000c80df0a9f130f183f1ab
def t29 : Tab := dp20Read 10 3 0x10024002301a009660001096307e7016108a407e125960669000107e407202566066124a31d1700011c538c3704ef00910724066305a1232600011c2604e11b648c17000118b41490a2e687c1a2b39917000c7fdf0af105a404e019e6042119e31467000118641460a28687b97fd1127387b1a2660001a2049907849c00010f830d10a1e60001a1e398b784913b8498b390380001322497039030a9d60001a9d39ad788ed81bf0dcf14d104a40423036116a6000115e4122702c1116386f1a146000900010f230cf0a1060001a063983783f1383497639008000f03510ce40ac19f0683e137e49717000131b496d38fc0a9b6000a81b122c48f01a92688e1a8449ad7000c000f0e610aa408a0322607013223957700012f7495738ea8818122848ea1a80688a900011c448d60a7d688a1a7d39a870001a5749a80a7068e5983af061116a412438791a4d60001a4c4992783a19fd498c38e51a706000a0001308495538de0a6b60001a6b3951785d1a3e495119cc68899000f07ff0fbf170f19a
def t30 : Tab := dp20Read 10 4 0x100240024002103e6002103a40367000103640320106602e110230cf7000c00a1032402e302a10fe600010ce602610c6309f198660009000f049102a402600c6602210c2309e700010ba309a02c2600012ba39227077c01e10a6409212b1607312a5491b700011f638d10a5260009816f049f0ff10024022301e10b2600010ae309202a26000901a109e408e129d6072128949177000c000108e407e0286606e128231f1700011ed38ce781411d948cd1a4f68859000f0a0107a406e305e124e600011d6604f11d248cb700011a3415d0a4a68831a48399a7000c7fe112d387e1a3860001a2f4999784a13ca499339041aa46000a000f073f11ef17f
def t31 : Tab := dp20Read 11 3 0x10024002402610ee602210e640ca700010d440c203ee60a613dc33137000c01c10c240b0309e13ca6000130a608212f0494e7000f000109e408c02e6607a12de324a700012420b6368f2881e120c38e91b5a60001b364a82789ec000f0c9108a407a306812a66000121e605711fe38e31b3f6000900011d131820b3860001b2e3a7f789a16cb4a7c39da8000f038118a414c1b05689116a24a76700015e24a6a39d70c886000a850142b49c61c7969271c664ad47000c000f0e6f1581066405601c6604611c63162700011b231620b0760001b003a68788cc801117c41471aef688c16564a657000158d4a5439c10c696000a84ef0731146411205ea60e315ea3a3f7000157a4a3f39b1884e141349b11c67692090001376498a0c5a69201c5a3ad370001bf74ad30c7d69cf9898f065f117110e40de30b6152e600014e64a12784213ca498d7000136d497e0c43690e1c2c3acb7000c81c125639061bfc60001bec4aba78981b5d4ab039cf1c7d6000a000f07311e638d70bae60001bae3aa678901b444aa639c48000163a4a7139c40c6d60001c6d3a7e78e6d83b15064a1649981c3768e61c1f4a7e70001b924a750b6e69521b6e39cc7000c85df0a9f133f183f1ad
def t32 : Tab := dp20Read 10 4 0x1002400230020052600010523046700e104c40461154603a900010464040014e603a1148310a7000113c310404c6600014ba39e570c9c02ef091103e403a3034113a6000113430fe04b26000902e112040f814a660c6148f49e37000c000110040e4047e60c0147833747000136e396a7841134f49681bad68fd9000f09af12010024032302e011a6000111a30ea7028110c40ea146d60ba900010f440dc045e60ba14503360700013553965708ef00c10da40c430ac141e60001346608e1338495f7000126d0ba668fb1ba13a987000b820f0ad10aa40940306607d1306325e7000125e0b9968f98820122c38f91b8860001b734a9578a4c00011de318e0b5e60001b5e3a8878a4171b4a8839de800016074a7239de0c8f60001c8f3ad47927d850f0dff142f18e
def t33 : Tab := dp20Read 11 4 0x1002400240023002102660001022600210224020401e80001002401e401c10ac3092701a10a4409012c560769000f01a1002401a3018108c60001088307402236000901610804070121b605c119d6000b000f0ad1002400240161080306e7014107c406c120f605a9000106830580195600011910aa3612f8046d012105c4054118860441182312b1a9e60009000116c312505706000156a3a15787115484a1139848000f026f0e6f154100240023012106260001060305201816000901010584050117c6042117231231a8c60009000e000104e4048016a60401168311e7000115e311c0550600015463a0e70d5c032113e4112152f60d315234a0b700013de39800bf260009847f049f1011042403e3038114a60001148310a051c6000903011324108150f60ce14f749ff7000c000111040f204d760cc14d533c9700013c7397d7846137d49781bed69099000f0a110ea40d030b314776000138f6093136449737000128a0be569071bd53ab47000b822123f38ff1bb960001b9a4aa978a61b284a9c39e41c966000a000f073f11df17ef1a1
def t34 : Tab := dp20Read 10 3 0x1002403830340139600011393103702c112b4103152060cd9000111040f5050560cd14f733f7700013e93995709bf00d10f440da30bf14c0600013ce609b1398498e7000133842c00c2369181c113ae47000c826f0af10be40a40361608a136132a57000132042a50c0969149826126039141c0160001beb4adf78b2c000121031b50bcb60001bcb3ad578b21b754ad53a13800016a24a9f3a130cdf60001cdf3b13793bd85ef0e0f14f109c4088307012ef600012c74255705c122d38fa1bc460009000120431a30ba960001ba33ac478a91b434ab93a058000f03a11b4416b1b6768a71b274aa8700016714a8b39f60cdb6000a85e149449ec1cd1693b1cb64b137000c000f0e611644124067560f416753a6c700015f54a6c39dc8853146e49dc1cae6933900013bf49a50c9d69331c9d3b0370001c484b030cb469ed98a1f0661308428439121c3160001c304ae678a11ba04acf39ed1cb46000a00016ac4a7b39d60c9b60001c9b3a9078e71c354a901b6f69529000f081f0fbf172f19a
def t35 : Tab := dp20Read 10 4 0x10024002400210826014107d407070001074406b0232605e122931c07000c012106a40623059121f600011b7604c11a931571ad060009000f0491058405001a46047119f314e7000118431490610600016023a407100c03a1163412e15e860fb15bf4a3d7000145339b30c6060009857f049f102104a4046303e117e6000116c313605c5600090351155412415b960f215904a367000c0001130410d057960e0156b344b7000143d39ae785113ec49a91c5b692c9000f0a2110640e830c61501600013fd60a413c7499c7000136b42e10c54692b1c473afd7000c82a1279391f1c1d60001c034af378bf1b8d4add3a171ced6000a000f073f11ef17f
def t36 : Tab := dp20Read 10 4 0x100240024002003360021033302d70001030402d30278002102c402a302710e9600010e230bf039d60009021f00010024026402410dc30bb702110d540b813906097900010b1309402bd600012b6320e7075c01bf0b910024020301e10ae600010ab309002b06000901b109f408d12a76072129842077000c000108c40810288606f128531fe700011fb0b19617c805611e731791b17600016ef4a747894c000f0bef13610024002301a009b6000109b30837018109340831282606b90001086407b0275606b126d31f1700011e90b1061758053f01f1076406e30631250600011dc605311d431701b0b6000900011ad316806ce600016c63a6f789316464a6d39ce8000f028f0eb105e405601b7604b11b7315b7000119d315b06a96000168f3a697107c03d11794141166b610716124a667000149b39c90c9260009859f0491144411a05b660ed15b634747000147439b97859142049b91c8669319000139142fd0c7069311c703b0470001c244b040ced6a1798bff067f106f166f19d
def t37 : Tab := dp20Read 11 4 0x100240024002300210156000101360021002401240118000100240024010105d3051700f1058404f118a60439000f01a10024002300e104d6000104a304101346000900d1045403e112f6035112730ec145b60009000e000f0d1100240023002004760001046303d700c1043403c112860339000103c403901216032111e30e77000111330e404476000143c333670b0c029f09010344032302f110f6000110b30dd04346000902810fe40d9142760ad132b6000b00010cc30a9031e6000131a32547080130642501b8668ef9000f04cf11af176100240024002103e6002103d40367000103840350111602e110c30db7000c00a10324030302d11066000110030d604156000902610f440d0140960a813176000b000f0ad1002402a402810f230cb702510ec40ca13f560a3900010c430a2030b600013053249707dc01e10b1409c12f2607c12eb42437000123c0b7d68ed1b7a3a947000b05af086f12210024022302010b7600010b6309702eb6000901d10a9409612de607712d042377000c0001096408902be607612bd322a700012290b7261a38059120231a21b6160001b344a8f78a0c000f0bf107e40763069128560001209605811ef31951b3a6000900011c8317b0b2d600017373a89789f169b4a8139ea8000f039118e415416d6611116614a79700014d539e00cbb6000985b144f49d31ca569391c8e4b0d7000c000f0d1f157f191f1b3
def t38 : Tab := dp20Read 11 3 0x10024002301d00ae600010ae3093701b10a4409312e5607890001096408902d7607812cd3243700012390b8061bc805df0211085407b306e12ae6000122b605d121031b21b786000900011db31970b6a60001b593aaf78aa17214aa73a018000f029f0eb106a406001f1605311f13189700011ca31890b4560001b373aa5712bc04411a441621734612b16ea4a8d7000154839fa0cea60009866f049116a413906666104166634fe700014fe39f27866148c49f21cda696b900013ee434d0ccb696b1ccb3b5370001c804b530d426a4398d5f068f107f1671053404f304511a860001194315706bf60009039117c414316a7610a16564a777000c0001153412b062d60f6162d34dc700014dc39e8785f145549e21cc6695e9000f0a31126410230db159b6000147760b3142c49d5700013c0432c0cc569581cc53b4e7000c83712b739421c7e60001c554b2978d51be04b183a431d426000a000f073f11e10d540b303ae609313ae32db7000136e42db0c8d692a982d1297392a1c7660001c464b0e78ccc000124431dd0c1760001c173b0178cc1bca4b013a3080001b274ac53a300d2c60001d2c3b497963d862f0e111d541851b9568ac1b774ab8700017034ab73a1c0d106000a86214f94a031d0a69631cec4b497000c000140749c20cb169481cb13b2070001c854b200d0169fb98a21bcf4ae239fb1d0160001cc73a910b6f600098e7f000f0eaf157f192f1b4
def t39 : Tab := dp20Read 10 4 0x100240024002104760021044403e7000103f403b013b6035113630fe7000c00b103840363032112f6000112730f904b56000902c111240f114a660c513906000b000f0ad1002402f402d111730ed7029110940ea148960c0900010dc30bd03816000137432a17095c02310c640af135d609213474299700012830bf469111be63acc7000b06ef086f12310024026302410d5600010cc30b1034f6000902010bd40a81340608d132842857000c00010a84099031b6084131332757000126d0bde61de806b124431d61bd260001bbb4aca78b7c000f0c0108e4084307512d4600012486062122f31c61bbd6000900011f931ad0b9660001b963ac278af1b4d4abb3a218000f03b11bb41771b52613a17304aac700015773a1a0d226000986d14c249f71d18696f1ce64b747000c000f0d1f157f191
def t40 : Tab := dp20Read 10 4 0x100240024002001c6002101c30197000101a40193016800210024017301610806000107b306b020960009013f000100240024014107830687013107340661201605690001061305401906000118b05a561318044d010f0d210024002301110606000105e30510188600090101056404f118060421176312c159060009000e000104b4047016d6040116b31247000115e3122057b6000156e341c70dfc033113d4115154d60dd141260001400399e0c41600090a1f019f0f6f15c1002400230020055600010553049700e10504049116a603d9000104840440162603d115d311c700011503117055560001548340770dac031f092103e403c3038114b60001146310f053e600090311130410a152860d513fa6000b00010f430d003e4600013df32f2709f139e42ed1c3e69239000f04df11a100240324030112830f8702c111a40f814e560c8900010ea30c803cd600013bf32e5709ac02510d340ba13a8609a137d42d7700012ac0c33691d1c263af87000b070f08610b440a30347608c13473295700012950c1b61f48070126531f41c0f60001bdb4aea78bcc000121831c40bbf60001bbf3ad778bc1b764ad73a29800015c43a290d3660001d363b74796fc86df0ccf13af185f1b1
def t41 : Tab := dp20Read 11 4 0x1002400240023002100c6000100b600210024002400a80001002400240021032302c7009102f402b10d860259000f01a100240023002102a60001028302400ab600090081025402210a8601e10a33085127860009000e000f0d1100240023002002760001026302270021024402110a4601d90001020401f00a0601c109e3082700010973080026c6000126531d77065c018f08e1002401b301a109560001092307c026060009017108a40791258606311d06000b0001071306001c8600011c506df6159804b11b8315616d2600016634a6070fbc000f0acf120f17d100240024002102260021021401e7000101e401d0097601a1094307b7000c0021002401a301910906000108c3078024e60009016108440741246606011c46000b000f0ad10024002401610843071701510804070123a605d9000106c305c01bc600011b8066861528049d0121060405811ac604811a7314e1657600090001184314906346000162f34b270f814ad39ba7000f011f0d1f147100240023012106560001064305501a860009011105c405411a0604511973146163660009000e0001050404c018c6044118b313e70001174313d0613600015fc34a170f4c0351152412615da60f3148a6000144239b70c8a600090b2f019f0f710424040303c11696000115a3129059d600090341144411a158760eb14456000b000110430dc042f60001420332d70b113d0431e1c75693d9000f04e10e140c613e760a213ad4308700012ce0c6a69341c523b1c7000b82b1288320a1c3f60001c254b0a78ca1ba84af03a351d4d6000a000f073f0fbf175f19bf1b8
def t42 : Tab := dp20Read 11 2 0x10424032014260261122387f7000110230e20a2760001a2339a3784fc7ed10e240c21a24684b13ee49a7700013584989392e0ae96000a824f07310c240a20a18608413e339a4700013644996392d88231278491c1ae768c09000120a48f40ae568ad1adc3a0d70001a8a4a080aee69329855f062f11510a240823066138260001322497b780f1264491e7000120648f30ad668b81abd3a077000c7fa115c38961ad260001aa24a0478541a4249e939301aed6000a000f073110e386c0a9660001a9339e778451a4149e6392680001394498f39250aeb60001ae139b67887d80c12c6493a48ec1ade68841ab149b270001a4749a20a4b68bd1a4638f87000c81af0a9f131f1831062404a092f6038120238e0700011c248d9388b87f31144488d19df684090001106486909dd684319bb39217000197c490b09ac68829808f05c10ca409c382c19c76000197749197805193748e8388119ab6000a00011a848b0386a09a1600019a038b97819195d48b618f768299000f07df0fb106e381309606000196938da77fb192948e43864800011a048ae3867099b6000197538b57812d7e11136487a484c19976810195b48b370001910489d08f6682818f538357000c7e5f0a910a4482f380708956000189c382177e41877481f183467e99000184d4811083067e8182e37eb700017ea37cd77ccf018f0eef17bf1a5
def t43 : Tab := dp20Read 10 3 0x10024002302200d2600010c230b2701a10b240a2131d6092900010a24092032360821313395a7000125d39027827f00a109240823072130260001263606212434905700011f441ad0ab368b41aad3a0c7000c80bf0af1072406202426052123238fe700011f241b30aab68b19809117438ab1aaa60001a974a0a7873c000113631060aa160001a9a3a02786614c34a003966800013ec49c339620b4c60001b413a3378d4d832f0ddf14e10624052304211f2600011c241927034116238a81a8760009000113231040a8560001a7a39f9786b149349ef39618000f036110240d61a786852149f49f4700013ea49c8395c0b3e6000a83112b849441b3b68d31b094a327000c000f0e610d240aa0a346088145339bf700013c449bd3940882512b4493e1b1d68c79000123249010b1b68c61b063a2c70001abe4a220b146945985af06311ba416438991afa60001abc4a1f78581a5d49f1393c1b116000a00013a8499439280af760001af639c578881ab649bc1a5068be9000f080f0fbf171f19a
def t44 : Tab := dp20Read 11 3 0x1002400240321142602a112a41127000111240fa053560e2151d3a1b7000c02210fa40e230ca151a6000140d60b213dd49aa7000f00010ca40b203f2609a13da39a6700012fd0c636947883912a639361c5760001c344b1e78ddc000f0ca10b2409a30821392600012e2606c12ab39381c4b60009000124c31f60c4460001c363b1a78dc1bd44b123a558000f03d11ee41a01c1668c81bd44b0f70001b504ada3a530d6c6000a87d15474a2a1d6569851d394bc97000c000f0e6f1581082406a02826056127239157000122a31e30c0660001be43af978c5c80a11e2419c1bf168c41b9e4af5700017374ac13a3b0d5e6000a878f073119a41560b98611a1b853ace70001b264ac33a37887615454a251d5469799000145649ee0d4b69741d2f3bc270001cca4bb20d736a5c98dbf069f1181152411230de1702600016c34aa07856151d4a197000144e49eb0d2369721d083bac7000c83312e6394f1d0c60001cc34ba478d81c284b463a581d716000a000f073124639080ca860001ca73b3d78c91c224b3c3a3a80001b664ad13a390d5f60001d4e3b2b794cd85c160e4a6749f51d4669461cee4b2370001c4d4afe0c9469cb1c833a517000c889f0a9f134f183f1ae
def t45 : Tab := dp20Read 10 4 0x10024002300200726000106a306270121062405a11c360529000105a405201c2604a11ba3163700011a2315b0ae8600016593a627892c042f0931052404a304211aa6000119a315a0ad96000903a1172414a1641610b16114a5b7000c000114a4122061560fb16053a567000149939d87861145149d21cb769569000f0a4f12010024042303a01826000117a31427032115a413a15e961029000113a411a05e560fa15c53a457000147139cd7860f00e111a40fa30da159a6000146d60bb144549ca700013310cb269531ca93b4f7000b83cf0ad10da40ba0422609c141a39b47000132d0ca66950883612ce394d1ca160001c654b4878e1c000125831f70c6160001c5d3b2278df1bf94b1f3a5f80001b574ae03a5a0d7c60001d6f3bcd7988d880f0e2f143f18f
def t46 : Tab := dp20Read 10 3 0x1002404a304201b2600011a6316a70361182415e16cb61229000115e413a06c26116169e3a83700015273a0f786ff00f113a411630f216566000151e60cf14b64a067000142f43830d0f69761cf53bd37000c83ff0af10f240ce04b260ac147e39f07000142f437e0cfa6971983e131b396d1cf760001cc84bc378fcc0001296322c0cd060001cbf3bb778f01c4e4b973a9280001bb54b153a840dde60001dd43c2079add88ef0e3f15010ca40aa308a13ea600013ce4322707012f739571cc060009000128c32280caa60001c9a3b8978ea1c274b6d3a808000f03e122241c41c6b68d61c214b6070001bb04b0c3a7d0dd76000a88a15c84a571dce69a81d864c1c7000c000f0e611ba416a0be761241bce3afb70001b8f4af13a4d887915c04a4c1d9d6992900014aa49fd0d8f698c1d7d3c0770001d034bf00dad6a7098e5f06a13ca430839551d5060001cf64bdd78de1c5e4b7b3a6b1da36000a0001b8c4adb3a3e0d7f60001d773b5179511cfc4b311ca269cc9000f082f0fbf173f19a
def t47 : Tab := dp20Read 10 4 0x10024002400210ae601a10a2409670001096408a02ea607e12de324d7000c016108a407e307212d26000124a6066123231c51b9f60009000f049107240660232605a122631c27000120231b60b9160001b833ac078c1c04e11c6418b1b7761491b5c4abf700015b43a2b0d476000987cf049f1031062405a304e11fe600011e6319e0b656000904211b641861b5861461b2f4ab57000c000118641560b3061271b243aae700015a33a26787b150c4a201d3f69909000f0a51152412630f816ae6000155e60d115024a1e7000146f43b80d2b698b1d1d3be17000c849132239701d1660001ce14bda79031c584ba53a9d1deb6000a000f073f11ef17f
def t48 : Tab := dp20Read 10 4 0x100240024002004660021042303e7000103e403a30368002103a4036303211366000112e30fe04d66000902ef00010024032402e112630fa702a111a40f614c260ca900010ea30c603aa6000139e397a709bc026f0bb1002402a302610ea600010e230c203966000902210ce40ba138d609a137142b67000c00010b640a6036a6092136232ad700012a50c14691a8073127d31f61c1260001bfb4aff78d0c000f0c1f13610024002302200d2600010ce30b2701e10be40ae13556092900010ae409e034e608e133e3299700012890c0a69168072f022109a408e307e131a60001282606e126e31ed1bff60009000122f31d90bf660001bee3afc78cd1b9b4af43a4e8000f03cf0eb107a406e024e605e124a31d67000122231d20bdc60001bd13af278cbc04f11e241a31bc6615d1b8e4aec700016023a480d8160009883f049119e41640b7e612d1b5f3ac9700015ec3a38787e15594a2f1d6869999000148443ca0d5969931d3c3bfd70001ce84be30def6aa49904f06bf108f168f19e
def t49 : Tab := dp20Read 11 3 0x1002406e4066129e6056128a423270001254421e0cb961c61cab3bea7000c046121e41e831b21c9860001bdf61621ba24b007000f00011b2417c0bba61471b8b3aef700016560ea26a65888c158d3a541e9c60001e6c4da779c1c000f0cb117a414631121b35600015ea60e3157a3a3f1e906000900014ea34130e7e60001e723da079b11e264d973c678000f041141e43761e54698a1e1a4d8770001db94d263c5a0f4e6000a9201cac4bf71f496ad31f234e387000c000f0e6f158110e40de052e60b614e63a12700014a733ca0e5260001e433d61798dc8421406436d1e2f697e1dfa4d5670001d944d0e3c2c0f466000a90ef073136642d40df862561dd53d1b70001d8e4d053bfc89061c9c4bec1f3a6aba90001c084b5d0f2a6ab01f183e2d70001ed24e170f5a6c7d99cff06cf11912c6424631e61d7260001d384cb878d71c6c4bae70001c004b440f0e6aa61f093e137000c890163a3a711efe60001eca4e0379c41e644dc03c6d1f566000a000f07315063a160eae60001ead3db279981e5d4db13c3780001dda4d283c1f0f4260001f353de07a7ed8e61d274c824b921f286a751ef64dd170001e8d4d820ee06b6e1ecf3ca37000c952f0a9f135f183f1af
def t50 : Tab := dp20Read 10 4 0x10024002302600ee600010e630ca702210d440c213d460a6900010c240b003c2609e13b033027000136c32f00d5a60001d493c7c794bc082f09810ae409e308c138a6000135832de0d456000907a132042ac1d3a62421d214c6e7000c00012c4426d0d1f620c1d143c5f70001c4f3b5578e91c054b361ed76a829000f0a6f1201092408a307a03366000131632a6706812f042861d0d621e900012a842600d0761fe1cff3c4270001c3a3b3378e3f012125e421831d11cd860001c2d61821bef4b2e700016cb0ed06a7c1ec13de97000b89af0ad11ce418a0bdf614c1bb83b05700016a20ebf6a76889115e23a6a1eb560001e944dd879d7c00014fe342b0e9360001e833db479c61e3e4d9f3c7980001dc54d373c660f5d60001f503e407ad4d927f0e4f144f190
def t51 : Tab := dp20Read 11 4 0x1002400240023002106a6000105e6002105e40584052800010564052404c11ec319e704611d841981b8c614e9000f01e104a40463040119060001184314806366000903a1168413c1622610414b46000b000f0ad1002403e403a1170313a7034115c413415fd60fe9000112030f804a06000148f0ddc69e180c6d02e110040e4147860c01456336e1dd36000900013ec334f0dca60001dc33cd979681d844cd53baa8000f03ff0e6f15510024032302e111a6000110c30ea045f6000902810f440dc145060ba142a33551dc260009000e00010da40c4041e60ac14103346700013ca33380db560001da83cd2795fc08e136b42ee1d9b626d1d704ccd70001c953ba10f02600098fbf049f10410ba40aa309413be6000139033060d906000907d135242d81d89625e1d534cb57000c00012f042930d67622c1d413c9f70001c7f3b8878f91c324b731ef56a959000f0a71286423231de1d0260001c51618e1c194b5e7000171b0ee66a881edc3dfd7000b8a416073a721ed460001ea84df479de1e4f4db63c8f1f696000a000f073f11df17ef1a1
def t52 : Tab := dp20Read 10 4 0x100240024002008260021080307270001078407030628012106e40683060124c6000123a31e00c0d60009052f0001062405e4058122e31d67050121a41ce1bfe617a900011ba31720710600016fc3a867121c042f0bc1052404e304811b8600011ae316806f060009040118e415e16d9611c16af45447000c0001160413e31121681352d700015230e306a0980d314b933de1e2c60001dfc4d25797fc000f0b1f12710024042303e018a60001188314a703811724148167d610a90001150413231081645350d700014f70e2869fe80cef010111040f214d560cc149433c71e1960009000142a337d0e0a60001df23d1179781da44d043bed8000f040f0e610ea40d0047760b3144c338f7000140833640de760001ddb3cfe7973c09313a1431c1dd0628a1d984cf470001cba3bd50f2260009907f049131a42ac0d98623f1d6d3ccf70001cab3bb978ff1c5c4b9a1f126aa990001bd04b280f036a9c1eef3e1670001eb24e013c9689e4f045f0faf163f199
def t53 : Tab := dp20Read 9 5 0x100240024002002660021024302270001022402000ae601e90021002401e301c10aa600010a4308e02b76000901af00010024002301a00a2600010a0308a70181098408812ab6072900010884080029e60701296321570001276320d0c4a60001c403b477197c05af095f10b100240024002109460161090408070001084407c028e606c128232097000c01410764070306812746000126432000c3960009058124041f01c2f618f1b396000b000f0ad10664062405c124631e67054123041e21c186186900011cc31820b26600017323a997129c044119e416c170d612516ed4568700015480e456a111e373d2a7000b870f086f124f181
def t54 : Tab := dp20Read 10 3 0x10a4409c308803916000136932ef7070134742c71d926255900012f642a50d83622d1d5d3cbe70001cab3bb478faf01312a4425432041d3360001c9361a31c454ba370001bd74b430f166ab91f013e3b7000c8a9f0af120241b40c45616b1c0e3b6770001bc74b270f0c6aa898a716713a8b1f0460001ecd4e3179f6c000158434940ecb60001ebe3e0879ec1e764df33cd180001e0e4d8b3cb60f8960001f813e747b13d93bf0e5f15111a8416431241b9360001b64467570f415f53a6c1ed560009000156f346e0ec660001eac3dee79dc1e674ddd3cae8000f043148643bf1e8969a51e5b4dc670001dfb4d7b3c9d0f836000a9331ce54c481f796b031f4f4e6f7000c000f0e613a843080e1b62841e113d3e70001dcc4d3d3c3189121cd74c301f636ae690001c494ba00f4c6acf1f433e5970001efa4e4a0f886cb499edf06d1b8c46ac3a7b1f1360001ef04e2379d61e924ded3c9b1f806000a0001e094d4a3c350f6660001f523e157a901efc4dec1ef26b6f9000f084f0fbf174f19a
def t55 : Tab := dp20Read 10 4 0x100240024038116f60341161413970001146412b06566103163b35127000c02c112a411030f5161f600014f760cd14a633e91e1c60009000f04910f440da04c060bf148a33ce7000142e33980e1260001e053d32798ec09b13ce43381df762c01dcb4d2070001ce43c110f4760009918f049f10510d240be30a41431600013f033610de86000908a13b343201de262a51db04d097000c000134642dc0dbd62601d9a3cf270001ce23c0179141c894beb1f366adf9000f0a812d2427032101d5c60001cb361b51c6f4bcb70001c104b750f266ad51f1d3e4e7000c8b216a23a9f1f0d60001edf4e3d7a131e8e4e073cdf1f946000a000f073f11ef17f
def t56 : Tab := dp20Read 10 4 0x10024002400200946002108f308270001086407d30708014107c4074306b129e6000128b32240c786000905ef000106e406a4062127d321a7059125842111c6861b2900011ec31a90b8760001b763ac87152c04cf0bd105c4058305011f9600011de319f0b716000904711bd41841b6961491b4245f07000c000118a41630b35612e1b2535da700015bf0e786a3c80fb154d34531e7160001e574d8d79b0c000f0c2f1361002404a304601c6600011b4317e703e119d416c1b246136900011784155071d6124170635a7700015900e6d6a2d80f2f027114e4130310d16b76000156b60e0151a343d1e6160009000149933ec0e5860001e463d7a79a91e004d6a3c5b8000f042f0eb110640e8050160c614cb33fd7000147333c70e4260001e2e3d60799cc0a4140a436b1e2062e11df64d4c70001d133c470f616000992bf049137442f60de562791dbf3d1a70001cf93c1d791f1caf4c031f536af390001c294b8d0f396add1f2e3e6670001eeb4e550f996ced9a17f071f109f169f19f
def t57 : Tab := dp20Read 11 4 0x1002400240023002103960001033600210324030402d80001002402c402a110c30e6702710ff40e2148360bc9000f01a10024026302410dc600010d530b803866000902110c340b113776094135932b31d1260009000e000f0d110024002302000cc600010c930ae701e10bd40ab135f6090900010aa409f034c608d134032a47000131932980d0660001cfd3c2b7204c072f0971094408c308113176000130332850cf36000906f12c942711ceb61fb1c156000b000123731e70c0e60001c043b1671791bbe46ef1ec06a739000f04ff11af17710024002400210b3601a10ab409b7000109e4093031660831309327a7000c018108e4086307b12f9600012e4326d0ce06000906b12ad42581cd661e91c026000b000f0ad107a4076406e12c032507063129942481cc961dc9000122131d40bf560001be23b087170c05311ed41ad1bd061681b9c46c6700016460eb16a6d1ea33dd27000b893f086f1251062405e30561217600011fd31b70bc16000904b11d9419d1bb3615b1b7c468f7000c00011a441790b8d61411b68366b700016120e9f6a6681071597349b1e9860001e6e4dbc79c9c000f0c311664144311a171a600015b660ed156234741e866000900014e234200e7760001e603da179b91e274d913c868000f044143843911e3c62fd1e104d7670001d3b3c700f75600099311cc44c241f676b041f3d4e797000c000f0d1f157f191f1b3
def t58 : Tab := dp20Read 10 4 0x100240024002004660021045303e70001040403d30368002103a40383035114360001138310b05386000902ef00010024032403011303105702d11244100152460d5900010f430d00402600013f60d8a631080a7d026f0d41002402a302810f2600010ec30ca03ee6000902510d940c413db60a213c233041d7e60009000e00010be40b103ad609c13a732f17000136d32eb0d7460001d643c997242c07c131842b11d4f623c1c9160001c503b7a0eed600098ebf019f0f9f15c10024002302200d7600010d630b7702010c940b613a46097900010b640a903916096138432dd7000134a32d00d5760001d483c8b7236c077f099109e4096308913596000133232bd0d446000907612f842961d3062291c776000b000125c32020c6460001c3a3b6171a21be84b341ee36a8e9000f050f11a1082407e407612eb3285706912c4426b1cf162099000124431ef0c2e60001c1a3b2c7195c058120d41c81c0b617b1bcc47377000169b0ed66a811ec73dff7000b89ff08611c0418e0bc561541b9436d6700016610ec26a79811115e634d51eb660001e9b4dea79e0c000151d344f0e9960001e843dd679d31e474db33ca580001d5b3c8e0f8a60001f7d3e827b0dc939f0cdf13df186f1b2
def t59 : Tab := dp20Read 9 5 0x1002400240020015600210143013700010024012005e60119002100240023010105c60001058304e01816000900ff000100240023002005860001056304c700e1051404a117a60409000104840450171603e116c312b70001159312605a16000158e344a70e8c034f092f10b10024002400210506002104d40467000104640430168603c116131247000c00c103e403c303911596000114f311d058460009032113a4113156f60e314376000b000f0ad100240344032113d310e702f1130410b155060dc900010fe30d90422600014150dbb632680acd02810e340cc13fa60a913e733191dae60009000139233060d9e60001d803cc2724f1ca43b817000f015f0d1f148f187
def t60 : Tab := dp20Read 11 3 0x10f540ed40d5158c60b3154c44997000151244590edb63ae1ec43e4d7000c0931498441f336e1eb760001e4162db1e043d75176360009000f04913a5432d0e1862971df03d6270000d3107626000175d3fd27c76b92a1cd317576c461fcf60001fc13f7a07b260009b0ef000f0f1132642b432441da660000cf8075b600081dd1cbc17556c171fce6000a0001c58074b6bca0fc360001fbf3f6f7b021fa34f6417b06e979000f0831bd84b271fa76ac61f9c4f3e70001f684f1907ac6e7c17a63ffa7000ca311ebd3e4917a1600017924ff67d2d17784fee3fb317c66000a000f073f10af175123741d50c7a61851c53174a6b9580001c1307456b770fb860001fac3f407ab8d8ac1bc847031fa46ab71f8f4f3070001f584f0607a86e65179e3ff57000ca1df08a173846010f8264f91f773ef970001f4a4eee07a46e489a031eaf3e2b179c6000178d4ff37d0ac0001e4c3dcd078f600017873fed7cec17744fe93fad80001fdb3f9f07c3600017be3ffc7eb4cb4af0d0f14515dd44db34071f2760001f114ea079c21e7f3de41797600090001e363db8078b600017843fea7cb1176f4fe53f988000f0461d2417776c8517694fdd70001fd63f9607c160009b211fbc4f7417bc6e9e17b14ffb7000c000f0b41c8707586bcf17533fca70001fc93f6c7ae31fb44f5f17ba6e8890001f7e4f1f07b56e6217ae3ff7700017994ff207c56f9b9d01f0721f174ea43df9179f600017914ff07cc717734fe33f9717c26000a000174e4fcb3f6d07bd600017b63feb7e35179d4fe117b76ef39000f085f0fbf164f196f1b7
def t61 : Tab := dp20Read 10 4 0x10024053304f01f9600011e531a8704511cd41940bba073a60008157b00011a4417c0ba761431b8436a770001b2636560f4b60001f3f3eb37a6ec10af09e11774153312b1b5b6000171b362d0f41600090f6168a45a61f3264dc1f1c4eab7000c00015f345110f2164551f0b3e9670001e8b077e6ddf89e21e503dc4177c6000176e4fdf7cc6c000f0cef136113e4126310206d76000168c359b70db162445501f1b6477900015c144e80f14642c1f003e8c70001e7d077d6dc789d5f02a151a447e33c01ee260001e69632c1e3a3dba1776600090000d7907706000176a3fdc7cc51fda3f8e7000e958f0e713d843470e2a62b71e0d3d7870000d52076d600017683fd77c7eb9431cf017606c551fd560001fcd3f8b07b960009b2af0001c7b074f6be00fc660001fc23f737b181faa4f6b17b46ea790001f764f2507af6e9117a93ffe700017964ff93fbb8d43f048f0f2f15ff195
def t62 : Tab := dp20Read 11 4 0x100240024002300210e4600010c9601d10cc40bf40ae800010bb40b140a41435338a709313fb437c1e0662db9000f02310a040963089136b6000134232cd0d406000907812fc42a41d2e62390c71174060008000d000f0b410894085407b131a32ae706e12e542931d1e622b9000125e32100c5960000c4c073f60000f956b70a1b2f014122741db0c38073e600081971c0c3b591f8d600090001bab37210f8560001f7f3ef87aa71f554ee917936e339000f06ef0ebf15a106e406a3060125d6000123631f10c2a60009053121041ca0c15073c600081891be93b371f8660009000f01911d641a40bf361621bd6373470001b8a36ea0f7b60001f723ee57a8dc12b1736462e1f6565481f454ede70001eb7078c6e2517863fe87000b9faf086f11c1192416a31391b8260001b4b36660f626000910416f645f41f5964fe1f344ec87000c000165245620f3c648c1f293eb970001ea907886e0c89f31e6a3df11783600017754fe47cdac000f0cf156844af33ee1ef760001e7a634d1e563dc8177f600090000d93077a600017723fe07ccc1fde3f9d7000e96c1d0b17646c811fd960001fd03f9307bf60009b541fb24f7117b86ebc17ad4fff7000c000f0aff146f188f1b0
def t63 : Tab := dp20Read 10 4 0x100240024002011d6026111430f97000110540f030d5802410f040e130cc1504600014e034160e68600090b1f00010d640cc40bd14c6340170a8148843f21e5e6337900013b433280dac60001da207496cdd827cd08df0d510b240a8309913c36000139a33130d9c60009084134f42ea1d95626d1d6b3cd4174760009000e00012fa429f32441d583cc170000ca0074460000fae6bd2a1d61c563bbb1fa660001f9a3f2d07a060009ac7e000f0e8f1561092408e308403646000134b32d47075131542bb1d666248900012da4285322f1d343cad70000c84074360000fa56bb1a1c6f051124a41f90c740742600081ad1c3d3b961fa1600090001bd93b4d0f9e60001f903f1e7abb1f6e4f05179b6e539000f06ff0eb11f641bb0c1e61771bfa3b5270001bbc37300f9260001f873eff7aacc13a1b6246831f7c65771f604ef470001ed807986e4417903fef7000ba1af08616a345a70f5164c21f373ed170001eba07956e1e89f81e803e02178a600017814fec7d19c0001e223da90780600017793fe67ce71fe23fab70001fd33fa007c0600017bb37897ececb74f0b3f137f182f1a3
def t64 : Tab := dp20Read 9 5 0x10024002400200506002104d30477000104840440179603e90021041403f303b117260001166313305f460009035f00010024038303601626000115d312c70321148412715d660f690001129411205b760f115a234907000155f347b0e9560001e8f3de37380c0c2f09bf10c10024002402f1144602d11364117700011204109059060ea157a34727000c029110240f330dc155c60001538345c0e87600090bd14db44381e7b636b1dd96000b000f0ad10df40d540c614f7342870af14b8441a1e706355900013db33470dc960001dbe07506cef8291d092137243081da562831d883ce3174c600090000cbd074860000fb76be61fb13f337000d90ff0aff13bf184
def t65 : Tab := dp20Read 10 4 0x10024002400210616002105c405570001054405001b7604911af31657000c00e104a4048304411a560001198315d06d96000903d1178415016b96117168335431ee160009000e000f0d11002403e303c018760001182314b7038116c4146168d610f9000114b4130066c610a16563523700015f4350d0ed960001ed33e3f73f5c0d5f09c1120410f30f4160a600015c934ec0ecc600090d0156144ab1ec363df1e346000b0001443339e0e2460001e0b075f6d5182ed1dcc3d35175a60001fc86c3cb000f09ff11ff17c10024002403211586030114a412870001133411a060860f815f134d77000c02c1114410330ea15d26000159034c00eb8600090c8152a447e1eb063bf1e216000b000f0ad10ee40e440d3154b348a70ba1504445f1ea163a890001418337d0e1460001df507596d2982d7d09a13ac43361de162ac1daa3d1c1756600090000cde075160000fc46c261fc03f5c7000d91df0aff13c10be40b430a31403600013d333470dcf6000908c138643171dc162951d963d00175260009000e000132c42ca32651d853ce970000cc9074d60000fbd6c0fa1f41c8c3bdb1fba60001fa93f4d07aa60009aeae000f0e9126d42180c970746600081c41c623bbf1fb0600090001c103b760fa860001fa23f387ad81f844f2417a56e739000f0701b8f46d81f8c65c41f704f1570001ee807a36e63179a3ff47000ba291e9d3e291794600017854ff17d361fe73fb517c460009000f049f0f4f160f194f1b6
def t66 : Tab := dp20Read 9 5 0x100240024002101c6002101a4019700010024017007e6016107b30697000c002100240023014107860001073306601fa600090131068406111ef605411dc31891b3260009000e000f0d1100240023002006f6000106d306070111065405e11e160519000105a405601d6604f11ce317e700011b6317607356000171d0f106581812ad042f0aa104d404b304711b6600011a9316b0710600090401188415e16ef612216c135691f0860009000e000115a413d06a061151693354870001631353b0efb60001ee43e5c740dc0dd159b44d91eda64001e5160001e1f07656d69175e37417000b99df073f10df15df189
def t67 : Tab := dp20Read 11 4 0x10024002300200756000107430657012106c40641209605590001060405c01fd605411f5319f700011d231970b7f60001b710f31661f8145d045f0ab10524050304c11db600011c4318b0b6c6000904411a241741b56613d173235fc1f2b60009000e000117141520b276126170135da7000168f35920f2060001f0a3e81748ac0f315f545201efd64421edd4e7570001e4b07716d99176c3fd87000b9b5f086f11bf15e10024042304001a96000119a3169703c1184415a16fa612990001161414406d7611a16c135787000164e35620f0f60001ef13e6b7436c0ebf09d113441213104167160001621353f0eec600090dc15b844ef1ee764201ec94e5f7000c000151b448633d01ebb3e5a70001e32076b6d8c831e1dfe3d6e176660001fd46c73b000f0aef12610fe40f430e105d56000159b34d970c61555449f1ec563e7900014e5445933ad1eaa3e3970001e1d07676d638308f01613e943671e0f62ce1de63d551761600090000d15075c60000fd16c521fcc3f787000d934f0af135f42f732881db73d1770000cfb075460000fc76c3fa20a1cb03c251fc560001fb93f6a07b360009b0ae0001c3b3ba80fb660001faf3f5b7af01f914f4417ab6ea590001f574f0707a76e8517a23ffd7000178e4ff83fbe8d4df047f0eff15bf193f1b5
def t68 : Tab := dp20Read 9 5 0x100240024002002660021025302270001022402100b3601e90021002401e301d10af60001093601ac00010024002301a00a7600010a4308f7019109c408c30778000108c408402cb607412c33241700012a342391c9e073b6bc081bfb05ff088f0f5100240024002109860161094408470001080307002356000901510784074306c129f60001229605c125c421931b71c724bb67000b000f08610644060020d6058120931ab700011e631a70b9d60001b900f486652814dd04811b441841b7961491b40362f1f3b6000900016d235c40f2f60001f1a3e9a74ad1eea4e8a177b6daf9000f052f0e7f139f180
def t69 : Tab := dp20Read 11 5 0xd50001002300c700010024002300b8000100240023002003a600010393032700ad00010024002400210386002103640317000102f402a7009f019100240024002003560021034302f70001031402e00fd60299002102c402b302810f8600010ce6023c00010024026302500ed600010ea30c9702210df40c630a5800010cc40bb03ef60a213e43325700013bc431a2dab626c9082f04bf0f0f159100240024002300210306000102e402b7002102a4029302610ec6000a0001025402400c4602110c030a17000c00210024002402010d9601f10d340bb700010b5409d701c10b040a8309713b560001307607f136d42f232611d964cdc7000b000f086f0f310024002301b00ad600010ab3094701a10a34092307b80001092408a02e4607912dc3254700012bf424c1cce073d6bf881ccb062f089107d4079307112b66000123b60601276422f31c41c904bee7000b00011fb31b80bd960001baf0f5e66d281551b6b36631f5460001f2c3ea6078260009a5ee000f0b2f11ff178f1a0
def T : Tab := (n 1 (n 4194401 (n 1 (n 4194337 (n 1 (n 4194337 (n 1 t0 t1) (n 2 t2 t3)) (n 4194338 (n 4194338 t4 t5) (n 3 t6 t7))) (n 2 (n 2 (n 2 t8 t9) (n 4194403 t10 t11)) (n 4194403 (n 3 t12 t13) t14))) (n 4194402 (n 4194402 (n 4194402 (n 4194402 t15 t16) (n 3 t17 t18)) (n 3 (n 12583139 t19 t20) t21)) (n 3 (n 12582947 (n 3 t22 t23) t24) (n 4194340 t25 t26)))) (n 2 (n 2 (n 2 (n 2 (n 2 t27 t28) (n 12583203 t29 t30)) (n 12583139 (n 3 t31 t32) t33)) (n 12582947 (n 3 (n 33554979 t34 t35) t36) t37)) (n 4194339 (n 3 (n 25165859 t38 t39) t40) t41))) (n 2 (n 12582946 (n 8388834 (n 8388898 (n 8388962 (n 8389026 t42 t43) (n 3 t44 t45)) (n 3 (n 41943843 t46 t47) t48)) (n 3 (n 33554979 (n 3 t49 t50) t51) (n 20971556 t52 t53))) (n 3 (n 25165859 (n 3 (n 88081955 t54 t55) t56) t57) (n 4194340 t58 t59))) (n 3 (n 16777251 (n 3 (n 58721315 (n 3 t60 t61) t62) (n 37748772 t63 t64)) (n 4 t65 t66)) (n 4 (n 20971556 t67 t68) t69))))
def O : List (List Nat × Nat) := [([3,3,3,3,3,3,3,3,3,3,4], 6020), ([3,3,3,3,3,3,3,3,4], 1200), ([3,3,3,3,3,3,3,3,4,4,4], 11760), ([3,3,3,3,3,3,3,3,6], 1728), ([3,3,3,3,3,3,3,4,4,5], 6552), ([3,3,3,3,3,3,3,4,5], 2016), ([3,3,3,3,3,3,3,5], 640), ([3,3,3,3,3,3,4], 231), ([3,3,3,3,3,3,4,4], 720), ([3,3,3,3,3,3,4,4,4], 2223), ([3,3,3,3,3,3,5,5], 1080), ([3,3,3,3,3,4,4,4,5], 3765), ([3,3,3,3,3,4,4,5], 1215), ([3,3,3,3,3,4,4,7], 1568), ([3,3,3,3,3,4,5,6], 1782), ([3,3,3,3,4,4,4,4], 1280), ([3,3,3,3,4,4,4,4,4], 4032), ([3,3,3,3,4,4,4,4,6], 6000), ([3,3,3,3,4,4,5,5], 2025), ([3,3,3,3,4,4,6], 585), ([3,3,3,4,4,4,4,4,5], 6776), ([3,3,3,4,4,4,4,5], 2112), ([3,3,3,4,4,4,4,7], 2800), ([3,3,3,4,4,4,5], 657), ([3,3,3,4,4,4,5,6], 3096), ([3,3,3,4,4,5,6], 960), ([3,3,4,4,4,4], 225), ([3,3,4,4,4,4,4,6], 3256), ([3,3,4,4,4,4,5,5], 3480), ([3,3,4,4,4,4,6], 1024), ([3,3,4,4,4,5,5,6], 5088), ([3,4,4,4,4,5,6], 1648)]
def U : List Nat := [1,1,2,3,5,8,16,24,45,81,135,231,432,720,1280,2306,4106,7346,13173,23617]
def tops20 : List (List Nat) := [[4,4,4,4,4,4,4,4,4,4], [3,3,3,3,4,4,4,4,4,4,4]]
def F := chkE T O
def k0 : t0.allR F [1,1,1,1,1,1,1] 0 46 = true := by decide +kernel
def k1 : t0.allR F [1,1,1,1,1,1,1] 46 49 = true := by decide +kernel
def k2 : t0.allR F [1,1,1,1,1,1,1] 95 46 = true := by decide +kernel
def k3 : t0.allFrom F [1,1,1,1,1,1,1] 141 = true := by decide +kernel
def k4 : t1.allR F [1,1,1,1,1,1] 0 46 = true := by decide +kernel
def k5 : t1.allR F [1,1,1,1,1,1] 46 50 = true := by decide +kernel
def k6 : t1.allR F [1,1,1,1,1,1] 96 52 = true := by decide +kernel
def k7 : t1.allFrom F [1,1,1,1,1,1] 148 = true := by decide +kernel
def k8 : t2.allR F [2,1,1,1,1,1] 0 46 = true := by decide +kernel
def k9 : t2.allR F [2,1,1,1,1,1] 46 46 = true := by decide +kernel
def k10 : t2.allR F [2,1,1,1,1,1] 92 49 = true := by decide +kernel
def k11 : t2.allFrom F [2,1,1,1,1,1] 141 = true := by decide +kernel
def k12 : t3.allR F [1,1,1,1,1] 0 51 = true := by decide +kernel
def k13 : t3.allR F [1,1,1,1,1] 51 60 = true := by decide +kernel
def k14 : t3.allFrom F [1,1,1,1,1] 111 = true := by decide +kernel
def k15 : t4.allR F [2,2,1,1,1,1] 0 46 = true := by decide +kernel
def k16 : t4.allR F [2,2,1,1,1,1] 46 50 = true := by decide +kernel
def k17 : t4.allR F [2,2,1,1,1,1] 96 46 = true := by decide +kernel
def k18 : t4.allR F [2,2,1,1,1,1] 142 53 = true := by decide +kernel
def k19 : t4.allFrom F [2,2,1,1,1,1] 195 = true := by decide +kernel
def k20 : t5.allR F [2,1,1,1,1] 0 47 = true := by decide +kernel
def k21 : t5.allR F [2,1,1,1,1] 47 53 = true := by decide +kernel
def k22 : t5.allFrom F [2,1,1,1,1] 100 = true := by decide +kernel
def k23 : t6.allR F [3,1,1,1,1] 0 51 = true := by decide +kernel
def k24 : t6.allR F [3,1,1,1,1] 51 60 = true := by decide +kernel
def k25 : t6.allR F [3,1,1,1,1] 111 60 = true := by decide +kernel
def k26 : t6.allFrom F [3,1,1,1,1] 171 = true := by decide +kernel
def k27 : t7.allR F [1,1,1,1] 0 74 = true := by decide +kernel
def k28 : t7.allFrom F [1,1,1,1] 74 = true := by decide +kernel
def k29 : t8.allR F [2,2,2,1,1,1] 0 46 = true := by decide +kernel
def k30 : t8.allR F [2,2,2,1,1,1] 46 46 = true := by decide +kernel
def k31 : t8.allR F [2,2,2,1,1,1] 92 49 = true := by decide +kernel
def k32 : t8.allFrom F [2,2,2,1,1,1] 141 = true := by decide +kernel
def k33 : t9.allR F [2,2,1,1,1] 0 45 = true := by decide +kernel
def k34 : t9.allR F [2,2,1,1,1] 45 48 = true := by decide +kernel
def k35 : t9.allR F [2,2,1,1,1] 93 57 = true := by decide +kernel
def k36 : t9.allFrom F [2,2,1,1,1] 150 = true := by decide +kernel
def k37 : t10.allR F [3,2,1,1,1] 0 47 = true := by decide +kernel
def k38 : t10.allR F [3,2,1,1,1] 47 51 = true := by decide +kernel
def k39 : t10.allR F [3,2,1,1,1] 98 54 = true := by decide +kernel
def k40 : t10.allFrom F [3,2,1,1,1] 152 = true := by decide +kernel
def k41 : t11.allR F [2,1,1,1] 0 62 = true := by decide +kernel
def k42 : t11.allFrom F [2,1,1,1] 62 = true := by decide +kernel
def k43 : t12.allR F [3,3,1,1,1] 0 51 = true := by decide +kernel
def k44 : t12.allR F [3,3,1,1,1] 51 60 = true := by decide +kernel
def k45 : t12.allR F [3,3,1,1,1] 111 60 = true := by decide +kernel
def k46 : t12.allFrom F [3,3,1,1,1] 171 = true := by decide +kernel
def k47 : t13.allR F [3,1,1,1] 0 60 = true := by decide +kernel
def k48 : t13.allFrom F [3,1,1,1] 60 = true := by decide +kernel
def k49 : t14.allR F [1,1,1] 0 72 = true := by decide +kernel
def k50 : t14.allFrom F [1,1,1] 72 = true := by decide +kernel
def k51 : t15.allR F [2,2,2,2,1,1] 0 46 = true := by decide +kernel
def k52 : t15.allR F [2,2,2,2,1,1] 46 50 = true := by decide +kernel
def k53 : t15.allR F [2,2,2,2,1,1] 96 46 = true := by decide +kernel
def k54 : t15.allR F [2,2,2,2,1,1] 142 53 = true := by decide +kernel
def k55 : t15.allFrom F [2,2,2,2,1,1] 195 = true := by decide +kernel
def k56 : t16.allR F [2,2,2,1,1] 0 47 = true := by decide +kernel
def k57 : t16.allR F [2,2,2,1,1] 47 53 = true := by decide +kernel
def k58 : t16.allFrom F [2,2,2,1,1] 100 = true := by decide +kernel
def k59 : t17.allR F [3,2,2,1,1] 0 45 = true := by decide +kernel
def k60 : t17.allR F [3,2,2,1,1] 45 48 = true := by decide +kernel
def k61 : t17.allR F [3,2,2,1,1] 93 49 = true := by decide +kernel
def k62 : t17.allFrom F [3,2,2,1,1] 142 = true := by decide +kernel
def k63 : t18.allR F [2,2,1,1] 0 60 = true := by decide +kernel
def k64 : t18.allFrom F [2,2,1,1] 60 = true := by decide +kernel
def k65 : t19.allR F [3,3,2,1,1] 0 47 = true := by decide +kernel
def k66 : t19.allR F [3,3,2,1,1] 47 51 = true := by decide +kernel
def k67 : t19.allR F [3,3,2,1,1] 98 54 = true := by decide +kernel
def k68 : t19.allFrom F [3,3,2,1,1] 152 = true := by decide +kernel
def k69 : t20.allR F [3,2,1,1] 0 49 = true := by decide +kernel
def k70 : t20.allFrom F [3,2,1,1] 49 = true := by decide +kernel
def k71 : t21.allR F [2,1,1] 0 64 = true := by decide +kernel
def k72 : t21.allR F [2,1,1] 64 81 = true := by decide +kernel
def k73 : t21.allFrom F [2,1,1] 145 = true := by decide +kernel
def k74 : t22.allR F [3,3,3,1,1] 0 51 = true := by decide +kernel
def k75 : t22.allR F [3,3,3,1,1] 51 60 = true := by decide +kernel
def k76 : t22.allR F [3,3,3,1,1] 111 60 = true := by decide +kernel
def k77 : t22.allFrom F [3,3,3,1,1] 171 = true := by decide +kernel
def k78 : t23.allR F [3,3,1,1] 0 60 = true := by decide +kernel
def k79 : t23.allFrom F [3,3,1,1] 60 = true := by decide +kernel
def k80 : t24.allR F [3,1,1] 0 60 = true := by decide +kernel
def k81 : t24.allR F [3,1,1] 60 73 = true := by decide +kernel
def k82 : t24.allFrom F [3,1,1] 133 = true := by decide +kernel
def k83 : t25.allR F [4,1,1] 0 80 = true := by decide +kernel
def k84 : t25.allFrom F [4,1,1] 80 = true := by decide +kernel
def k85 : t26.allFrom F [1,1] 0 = true := by decide +kernel
def k86 : t27.allR F [2,2,2,2,2,1] 0 46 = true := by decide +kernel
def k87 : t27.allR F [2,2,2,2,2,1] 46 46 = true := by decide +kernel
def k88 : t27.allR F [2,2,2,2,2,1] 92 49 = true := by decide +kernel
def k89 : t27.allFrom F [2,2,2,2,2,1] 141 = true := by decide +kernel
def k90 : t28.allR F [2,2,2,2,1] 0 45 = true := by decide +kernel
def k91 : t28.allR F [2,2,2,2,1] 45 48 = true := by decide +kernel
def k92 : t28.allR F [2,2,2,2,1] 93 57 = true := by decide +kernel
def k93 : t28.allFrom F [2,2,2,2,1] 150 = true := by decide +kernel
def k94 : t29.allR F [3,2,2,2,1] 0 47 = true := by decide +kernel
def k95 : t29.allR F [3,2,2,2,1] 47 51 = true := by decide +kernel
def k96 : t29.allR F [3,2,2,2,1] 98 54 = true := by decide +kernel
def k97 : t29.allFrom F [3,2,2,2,1] 152 = true := by decide +kernel
def k98 : t30.allR F [2,2,2,1] 0 62 = true := by decide +kernel
def k99 : t30.allFrom F [2,2,2,1] 62 = true := by decide +kernel
def k100 : t31.allR F [3,3,2,2,1] 0 45 = true := by decide +kernel
def k101 : t31.allR F [3,3,2,2,1] 45 48 = true := by decide +kernel
def k102 : t31.allR F [3,3,2,2,1] 93 49 = true := by decide +kernel
def k103 : t31.allFrom F [3,3,2,2,1] 142 = true := by decide +kernel
def k104 : t32.allR F [3,2,2,1] 0 49 = true := by decide +kernel
def k105 : t32.allR F [3,2,2,1] 49 57 = true := by decide +kernel
def k106 : t32.allFrom F [3,2,2,1] 106 = true := by decide +kernel
def k107 : t33.allR F [2,2,1] 0 60 = true := by decide +kernel
def k108 : t33.allR F [2,2,1] 60 73 = true := by decide +kernel
def k109 : t33.allFrom F [2,2,1] 133 = true := by decide +kernel
def k110 : t34.allR F [3,3,3,2,1] 0 47 = true := by decide +kernel
def k111 : t34.allR F [3,3,3,2,1] 47 51 = true := by decide +kernel
def k112 : t34.allR F [3,3,3,2,1] 98 54 = true := by decide +kernel
def k113 : t34.allFrom F [3,3,3,2,1] 152 = true := by decide +kernel
def k114 : t35.allR F [3,3,2,1] 0 49 = true := by decide +kernel
def k115 : t35.allFrom F [3,3,2,1] 49 = true := by decide +kernel
def k116 : t36.allR F [3,2,1] 0 54 = true := by decide +kernel
def k117 : t36.allR F [3,2,1] 54 57 = true := by decide +kernel
def k118 : t36.allFrom F [3,2,1] 111 = true := by decide +kernel
def k119 : t37.allR F [2,1] 0 67 = true := by decide +kernel
def k120 : t37.allR F [2,1] 67 73 = true := by decide +kernel
def k121 : t37.allFrom F [2,1] 140 = true := by decide +kernel
def k122 : t38.allR F [3,3,3,1] 0 57 = true := by decide +kernel
def k123 : t38.allR F [3,3,3,1] 57 67 = true := by decide +kernel
def k124 : t38.allR F [3,3,3,1] 124 67 = true := by decide +kernel
def k125 : t38.allFrom F [3,3,3,1] 191 = true := by decide +kernel
def k126 : t39.allR F [3,3,1] 0 67 = true := by decide +kernel
def k127 : t39.allFrom F [3,3,1] 67 = true := by decide +kernel
def k128 : t40.allR F [3,1] 0 73 = true := by decide +kernel
def k129 : t40.allR F [3,1] 73 83 = true := by decide +kernel
def k130 : t40.allFrom F [3,1] 156 = true := by decide +kernel
def k131 : t41.allR F [1] 0 92 = true := by decide +kernel
def k132 : t41.allR F [1] 92 122 = true := by decide +kernel
def k133 : t41.allFrom F [1] 214 = true := by decide +kernel
def k134 : t42.allR F [2,2,2,2,2,2] 0 12 = true := by decide +kernel
def k135 : t42.allR F [2,2,2,2,2,2] 12 12 = true := by decide +kernel
def k136 : t42.allR F [2,2,2,2,2,2] 24 11 = true := by decide +kernel
def k137 : t42.allR F [2,2,2,2,2,2] 35 15 = true := by decide +kernel
def k138 : t42.allR F [2,2,2,2,2,2] 50 13 = true := by decide +kernel
def k139 : t42.allR F [2,2,2,2,2,2] 63 16 = true := by decide +kernel
def k140 : t42.allR F [2,2,2,2,2,2] 79 18 = true := by decide +kernel
def k141 : t42.allR F [2,2,2,2,2,2] 97 15 = true := by decide +kernel
def k142 : t42.allR F [2,2,2,2,2,2] 112 13 = true := by decide +kernel
def k143 : t42.allR F [2,2,2,2,2,2] 125 16 = true := by decide +kernel
def k144 : t42.allR F [2,2,2,2,2,2] 141 20 = true := by decide +kernel
def k145 : t42.allR F [2,2,2,2,2,2] 161 19 = true := by decide +kernel
def k146 : t42.allR F [2,2,2,2,2,2] 180 24 = true := by decide +kernel
def k147 : t42.allFrom F [2,2,2,2,2,2] 204 = true := by decide +kernel
def k148 : t43.allR F [2,2,2,2,2] 0 13 = true := by decide +kernel
def k149 : t43.allR F [2,2,2,2,2] 13 16 = true := by decide +kernel
def k150 : t43.allR F [2,2,2,2,2] 29 20 = true := by decide +kernel
def k151 : t43.allR F [2,2,2,2,2] 49 21 = true := by decide +kernel
def k152 : t43.allR F [2,2,2,2,2] 70 26 = true := by decide +kernel
def k153 : t43.allR F [2,2,2,2,2] 96 27 = true := by decide +kernel
def k154 : t43.allFrom F [2,2,2,2,2] 123 = true := by decide +kernel
def k155 : t44.allR F [3,2,2,2,2] 0 12 = true := by decide +kernel
def k156 : t44.allR F [3,2,2,2,2] 12 14 = true := by decide +kernel
def k157 : t44.allR F [3,2,2,2,2] 26 16 = true := by decide +kernel
def k158 : t44.allR F [3,2,2,2,2] 42 21 = true := by decide +kernel
def k159 : t44.allR F [3,2,2,2,2] 63 17 = true := by decide +kernel
def k160 : t44.allR F [3,2,2,2,2] 80 24 = true := by decide +kernel
def k161 : t44.allR F [3,2,2,2,2] 104 22 = true := by decide +kernel
def k162 : t44.allR F [3,2,2,2,2] 126 26 = true := by decide +kernel
def k163 : t44.allFrom F [3,2,2,2,2] 152 = true := by decide +kernel
def k164 : t45.allR F [2,2,2,2] 0 24 = true := by decide +kernel
def k165 : t45.allR F [2,2,2,2] 24 32 = true := by decide +kernel
def k166 : t45.allR F [2,2,2,2] 56 40 = true := by decide +kernel
def k167 : t45.allFrom F [2,2,2,2] 96 = true := by decide +kernel
def k168 : t46.allR F [3,3,2,2,2] 0 13 = true := by decide +kernel
def k169 : t46.allR F [3,3,2,2,2] 13 16 = true := by decide +kernel
def k170 : t46.allR F [3,3,2,2,2] 29 20 = true := by decide +kernel
def k171 : t46.allR F [3,3,2,2,2] 49 21 = true := by decide +kernel
def k172 : t46.allR F [3,3,2,2,2] 70 26 = true := by decide +kernel
def k173 : t46.allR F [3,3,2,2,2] 96 24 = true := by decide +kernel
def k174 : t46.allR F [3,3,2,2,2] 120 34 = true := by decide +kernel
def k175 : t46.allFrom F [3,3,2,2,2] 154 = true := by decide +kernel
def k176 : t47.allR F [3,2,2,2] 0 26 = true := by decide +kernel
def k177 : t47.allR F [3,2,2,2] 26 33 = true := by decide +kernel
def k178 : t47.allFrom F [3,2,2,2] 59 = true := by decide +kernel
def k179 : t48.allR F [2,2,2] 0 31 = true := by decide +kernel
def k180 : t48.allR F [2,2,2] 31 40 = true := by decide +kernel
def k181 : t48.allR F [2,2,2] 71 57 = true := by decide +kernel
def k182 : t48.allFrom F [2,2,2] 128 = true := by decide +kernel
def k183 : t49.allR F [3,3,3,2,2] 0 12 = true := by decide +kernel
def k184 : t49.allR F [3,3,3,2,2] 12 14 = true := by decide +kernel
def k185 : t49.allR F [3,3,3,2,2] 26 16 = true := by decide +kernel
def k186 : t49.allR F [3,3,3,2,2] 42 21 = true := by decide +kernel
def k187 : t49.allR F [3,3,3,2,2] 63 17 = true := by decide +kernel
def k188 : t49.allR F [3,3,3,2,2] 80 24 = true := by decide +kernel
def k189 : t49.allR F [3,3,3,2,2] 104 22 = true := by decide +kernel
def k190 : t49.allR F [3,3,3,2,2] 126 26 = true := by decide +kernel
def k191 : t49.allFrom F [3,3,3,2,2] 152 = true := by decide +kernel
def k192 : t50.allR F [3,3,2,2] 0 23 = true := by decide +kernel
def k193 : t50.allR F [3,3,2,2] 23 29 = true := by decide +kernel
def k194 : t50.allR F [3,3,2,2] 52 34 = true := by decide +kernel
def k195 : t50.allFrom F [3,3,2,2] 86 = true := by decide +kernel
def k196 : t51.allR F [3,2,2] 0 26 = true := by decide +kernel
def k197 : t51.allR F [3,2,2] 26 32 = true := by decide +kernel
def k198 : t51.allR F [3,2,2] 58 40 = true := by decide +kernel
def k199 : t51.allR F [3,2,2] 98 56 = true := by decide +kernel
def k200 : t51.allFrom F [3,2,2] 154 = true := by decide +kernel
def k201 : t52.allR F [4,2,2] 0 32 = true := by decide +kernel
def k202 : t52.allR F [4,2,2] 32 41 = true := by decide +kernel
def k203 : t52.allR F [4,2,2] 73 54 = true := by decide +kernel
def k204 : t52.allFrom F [4,2,2] 127 = true := by decide +kernel
def k205 : t53.allR F [2,2] 0 68 = true := by decide +kernel
def k206 : t53.allFrom F [2,2] 68 = true := by decide +kernel
def k207 : t54.allR F [3,3,3,3,2] 0 13 = true := by decide +kernel
def k208 : t54.allR F [3,3,3,3,2] 13 16 = true := by decide +kernel
def k209 : t54.allR F [3,3,3,3,2] 29 20 = true := by decide +kernel
def k210 : t54.allR F [3,3,3,3,2] 49 21 = true := by decide +kernel
def k211 : t54.allR F [3,3,3,3,2] 70 26 = true := by decide +kernel
def k212 : t54.allR F [3,3,3,3,2] 96 24 = true := by decide +kernel
def k213 : t54.allR F [3,3,3,3,2] 120 34 = true := by decide +kernel
def k214 : t54.allFrom F [3,3,3,3,2] 154 = true := by decide +kernel
def k215 : t55.allR F [3,3,3,2] 0 26 = true := by decide +kernel
def k216 : t55.allR F [3,3,3,2] 26 33 = true := by decide +kernel
def k217 : t55.allFrom F [3,3,3,2] 59 = true := by decide +kernel
def k218 : t56.allR F [3,3,2] 0 29 = true := by decide +kernel
def k219 : t56.allR F [3,3,2] 29 33 = true := by decide +kernel
def k220 : t56.allR F [3,3,2] 62 46 = true := by decide +kernel
def k221 : t56.allFrom F [3,3,2] 108 = true := by decide +kernel
def k222 : t57.allR F [3,2] 0 30 = true := by decide +kernel
def k223 : t57.allR F [3,2] 30 43 = true := by decide +kernel
def k224 : t57.allR F [3,2] 73 54 = true := by decide +kernel
def k225 : t57.allR F [3,2] 127 65 = true := by decide +kernel
def k226 : t57.allFrom F [3,2] 192 = true := by decide +kernel
def k227 : t58.allR F [4,2] 0 40 = true := by decide +kernel
def k228 : t58.allR F [4,2] 40 56 = true := by decide +kernel
def k229 : t58.allR F [4,2] 96 71 = true := by decide +kernel
def k230 : t58.allFrom F [4,2] 167 = true := by decide +kernel
def k231 : t59.allFrom F [2] 0 = true := by decide +kernel
def k232 : t60.allR F [3,3,3,3,3] 0 4 = true := by decide +kernel
def k233 : t60.allR F [3,3,3,3,3] 4 2 = true := by decide +kernel
def k234 : t60.allR F [3,3,3,3,3] 6 3 = true := by decide +kernel
def k235 : t60.allR F [3,3,3,3,3] 9 3 = true := by decide +kernel
def k236 : t60.allR F [3,3,3,3,3] 12 4 = true := by decide +kernel
def k237 : t60.allR F [3,3,3,3,3] 16 4 = true := by decide +kernel
def k238 : t60.allR F [3,3,3,3,3] 20 6 = true := by decide +kernel
def k239 : t60.allR F [3,3,3,3,3] 26 4 = true := by decide +kernel
def k240 : t60.allR F [3,3,3,3,3] 30 4 = true := by decide +kernel
def k241 : t60.allR F [3,3,3,3,3] 34 5 = true := by decide +kernel
def k242 : t60.allR F [3,3,3,3,3] 39 7 = true := by decide +kernel
def k243 : t60.allR F [3,3,3,3,3] 46 6 = true := by decide +kernel
def k244 : t60.allR F [3,3,3,3,3] 52 6 = true := by decide +kernel
def k245 : t60.allR F [3,3,3,3,3] 58 8 = true := by decide +kernel
def k246 : t60.allR F [3,3,3,3,3] 66 8 = true := by decide +kernel
def k247 : t60.allR F [3,3,3,3,3] 74 13 = true := by decide +kernel
def k248 : t60.allR F [3,3,3,3,3] 87 5 = true := by decide +kernel
def k249 : t60.allR F [3,3,3,3,3] 92 7 = true := by decide +kernel
def k250 : t60.allR F [3,3,3,3,3] 99 8 = true := by decide +kernel
def k251 : t60.allR F [3,3,3,3,3] 107 12 = true := by decide +kernel
def k252 : t60.allR F [3,3,3,3,3] 119 10 = true := by decide +kernel
def k253 : t60.allR F [3,3,3,3,3] 129 17 = true := by decide +kernel
def k254 : t60.allR F [3,3,3,3,3] 146 7 = true := by decide +kernel
def k255 : t60.allR F [3,3,3,3,3] 153 8 = true := by decide +kernel
def k256 : t60.allR F [3,3,3,3,3] 161 11 = true := by decide +kernel
def k257 : t60.allR F [3,3,3,3,3] 172 12 = true := by decide +kernel
def k258 : t60.allR F [3,3,3,3,3] 184 16 = true := by decide +kernel
def k259 : t60.allR F [3,3,3,3,3] 200 18 = true := by decide +kernel
def k260 : t60.allFrom F [3,3,3,3,3] 218 = true := by decide +kernel
def k261 : t61.allR F [3,3,3,3] 0 11 = true := by decide +kernel
def k262 : t61.allR F [3,3,3,3] 11 10 = true := by decide +kernel
def k263 : t61.allR F [3,3,3,3] 21 13 = true := by decide +kernel
def k264 : t61.allR F [3,3,3,3] 34 16 = true := by decide +kernel
def k265 : t61.allR F [3,3,3,3] 50 19 = true := by decide +kernel
def k266 : t61.allR F [3,3,3,3] 69 25 = true := by decide +kernel
def k267 : t61.allR F [3,3,3,3] 94 30 = true := by decide +kernel
def k268 : t61.allFrom F [3,3,3,3] 124 = true := by decide +kernel
def k269 : t62.allR F [3,3,3] 0 9 = true := by decide +kernel
def k270 : t62.allR F [3,3,3] 9 13 = true := by decide +kernel
def k271 : t62.allR F [3,3,3] 22 18 = true := by decide +kernel
def k272 : t62.allR F [3,3,3] 40 25 = true := by decide +kernel
def k273 : t62.allR F [3,3,3] 65 24 = true := by decide +kernel
def k274 : t62.allR F [3,3,3] 89 35 = true := by decide +kernel
def k275 : t62.allFrom F [3,3,3] 124 = true := by decide +kernel
def k276 : t63.allR F [4,3,3] 0 13 = true := by decide +kernel
def k277 : t63.allR F [4,3,3] 13 14 = true := by decide +kernel
def k278 : t63.allR F [4,3,3] 27 19 = true := by decide +kernel
def k279 : t63.allR F [4,3,3] 46 27 = true := by decide +kernel
def k280 : t63.allR F [4,3,3] 73 38 = true := by decide +kernel
def k281 : t63.allR F [4,3,3] 111 46 = true := by decide +kernel
def k282 : t63.allFrom F [4,3,3] 157 = true := by decide +kernel
def k283 : t64.allR F [3,3] 0 48 = true := by decide +kernel
def k284 : t64.allFrom F [3,3] 48 = true := by decide +kernel
def k285 : t65.allR F [4,3] 0 13 = true := by decide +kernel
def k286 : t65.allR F [4,3] 13 22 = true := by decide +kernel
def k287 : t65.allR F [4,3] 35 34 = true := by decide +kernel
def k288 : t65.allR F [4,3] 69 43 = true := by decide +kernel
def k289 : t65.allR F [4,3] 112 54 = true := by decide +kernel
def k290 : t65.allFrom F [4,3] 166 = true := by decide +kernel
def k291 : t66.allFrom F [3] 0 = true := by decide +kernel
def k292 : t67.allR F [4,4] 0 16 = true := by decide +kernel
def k293 : t67.allR F [4,4] 16 28 = true := by decide +kernel
def k294 : t67.allR F [4,4] 44 52 = true := by decide +kernel
def k295 : t67.allFrom F [4,4] 96 = true := by decide +kernel
def k296 : t68.allFrom F [4] 0 = true := by decide +kernel
def k297 : t69.allFrom F [] 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_ok : Tab.all (chkE T O) T = true :=
  all_top (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k0 (all_step k1 (all_step k2 k3))) (all_step k4 (all_step k5 (all_step k6 k7)))) (all_n rfl (all_step k8 (all_step k9 (all_step k10 k11))) (all_step k12 (all_step k13 k14)))) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k15 (all_step k16 (all_step k17 (all_step k18 k19)))) (all_step k20 (all_step k21 k22))) (all_n rfl (all_step k23 (all_step k24 (all_step k25 k26))) (all_step k27 k28)))) (all_n rfl (all_n rfl (all_n rfl (all_step k29 (all_step k30 (all_step k31 k32))) (all_step k33 (all_step k34 (all_step k35 k36)))) (all_n (by decide +kernel) (all_step k37 (all_step k38 (all_step k39 k40))) (all_step k41 k42))) (all_n (by decide +kernel) (all_n rfl (all_step k43 (all_step k44 (all_step k45 k46))) (all_step k47 k48)) (all_step k49 k50)))) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k51 (all_step k52 (all_step k53 (all_step k54 k55)))) (all_step k56 (all_step k57 k58))) (all_n rfl (all_step k59 (all_step k60 (all_step k61 k62))) (all_step k63 k64))) (all_n rfl (all_n (by decide +kernel) (all_step k65 (all_step k66 (all_step k67 k68))) (all_step k69 k70)) (all_step k71 (all_step k72 k73)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k74 (all_step k75 (all_step k76 k77))) (all_step k78 k79)) (all_step k80 (all_step k81 k82))) (all_n (by decide +kernel) (all_step k83 k84) k85)))) (all_n rfl (all_n rfl (all_n rfl (all_n rfl (all_n rfl (all_step k86 (all_step k87 (all_step k88 k89))) (all_step k90 (all_step k91 (all_step k92 k93)))) (all_n (by decide +kernel) (all_step k94 (all_step k95 (all_step k96 k97))) (all_step k98 k99))) (all_n (by decide +kernel) (all_n rfl (all_step k100 (all_step k101 (all_step k102 k103))) (all_step k104 (all_step k105 k106))) (all_step k107 (all_step k108 k109)))) (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k110 (all_step k111 (all_step k112 k113))) (all_step k114 k115)) (all_step k116 (all_step k117 k118))) (all_step k119 (all_step k120 k121)))) (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k122 (all_step k123 (all_step k124 k125))) (all_step k126 k127)) (all_step k128 (all_step k129 k130))) (all_step k131 (all_step k132 k133))))) (all_n rfl (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k134 (all_step k135 (all_step k136 (all_step k137 (all_step k138 (all_step k139 (all_step k140 (all_step k141 (all_step k142 (all_step k143 (all_step k144 (all_step k145 (all_step k146 k147))))))))))))) (all_step k148 (all_step k149 (all_step k150 (all_step k151 (all_step k152 (all_step k153 k154))))))) (all_n rfl (all_step k155 (all_step k156 (all_step k157 (all_step k158 (all_step k159 (all_step k160 (all_step k161 (all_step k162 k163)))))))) (all_step k164 (all_step k165 (all_step k166 k167))))) (all_n rfl (all_n (by decide +kernel) (all_step k168 (all_step k169 (all_step k170 (all_step k171 (all_step k172 (all_step k173 (all_step k174 k175))))))) (all_step k176 (all_step k177 k178))) (all_step k179 (all_step k180 (all_step k181 k182))))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k183 (all_step k184 (all_step k185 (all_step k186 (all_step k187 (all_step k188 (all_step k189 (all_step k190 k191)))))))) (all_step k192 (all_step k193 (all_step k194 k195)))) (all_step k196 (all_step k197 (all_step k198 (all_step k199 k200))))) (all_n (by decide +kernel) (all_step k201 (all_step k202 (all_step k203 k204))) (all_step k205 k206)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k207 (all_step k208 (all_step k209 (all_step k210 (all_step k211 (all_step k212 (all_step k213 k214))))))) (all_step k215 (all_step k216 k217))) (all_step k218 (all_step k219 (all_step k220 k221)))) (all_step k222 (all_step k223 (all_step k224 (all_step k225 k226))))) (all_n (by decide +kernel) (all_step k227 (all_step k228 (all_step k229 k230))) k231))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k232 (all_step k233 (all_step k234 (all_step k235 (all_step k236 (all_step k237 (all_step k238 (all_step k239 (all_step k240 (all_step k241 (all_step k242 (all_step k243 (all_step k244 (all_step k245 (all_step k246 (all_step k247 (all_step k248 (all_step k249 (all_step k250 (all_step k251 (all_step k252 (all_step k253 (all_step k254 (all_step k255 (all_step k256 (all_step k257 (all_step k258 (all_step k259 k260)))))))))))))))))))))))))))) (all_step k261 (all_step k262 (all_step k263 (all_step k264 (all_step k265 (all_step k266 (all_step k267 k268)))))))) (all_step k269 (all_step k270 (all_step k271 (all_step k272 (all_step k273 (all_step k274 k275))))))) (all_n (by decide +kernel) (all_step k276 (all_step k277 (all_step k278 (all_step k279 (all_step k280 (all_step k281 k282)))))) (all_step k283 k284))) (all_n rfl (all_step k285 (all_step k286 (all_step k287 (all_step k288 (all_step k289 k290))))) k291)) (all_n rfl (all_n (by decide +kernel) (all_step k292 (all_step k293 (all_step k294 k295))) k296) k297))))
def u_ok : uOK U = true := by decide +kernel
def coarse0 : coarseOK T 0 1 = true := by decide +kernel
def coarse1 : coarseOK T 1 1 = true := by decide +kernel
def coarse2 : coarseOK T 2 2 = true := by decide +kernel
def coarse3 : coarseOK T 3 3 = true := by decide +kernel
def coarse4 : coarseOK T 4 5 = true := by decide +kernel
def coarse5 : coarseOK T 5 8 = true := by decide +kernel
def coarse6 : coarseOK T 6 16 = true := by decide +kernel
def coarse7 : coarseOK T 7 24 = true := by decide +kernel
def coarse8 : coarseOK T 8 45 = true := by decide +kernel
def coarse9 : coarseOK T 9 81 = true := by decide +kernel
def coarse10 : coarseOK T 10 135 = true := by decide +kernel
def coarse11 : coarseOK T 11 231 = true := by decide +kernel
def coarse12 : coarseOK T 12 432 = true := by decide +kernel
def coarse13 : coarseOK T 13 720 = true := by decide +kernel
def coarse14 : coarseOK T 14 1280 = true := by decide +kernel
def coarse15 : coarseOK T 15 2306 = true := by decide +kernel
def coarse16 : coarseOK T 16 4106 = true := by decide +kernel
def coarse17 : coarseOK T 17 7346 = true := by decide +kernel
def coarse18 : coarseOK T 18 13173 = true := by decide +kernel
def coarse19 : coarseOK T 19 23617 = true := by decide +kernel
def top_ok20 : topOK T 20 39918 tops20 = true := by decide +kernel
end A340708F.DP.Gen

namespace A340708F
open Finset OMA.S_oeis_a340708
namespace Final
open DP

theorem o_nil {V : Type} [Fintype V] [DecidableEq V] :
    ∀ e ∈ ([] : List (List ℕ × ℕ)), ∀ n, SB V n ↑e.1 e.2 :=
  fun _ h => absurd h List.not_mem_nil

theorem o_cons {V : Type} [Fintype V] [DecidableEq V] {d : List ℕ} {s : ℕ} {l : List (List ℕ × ℕ)}
    (h : ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
      degs w A = (d : Multiset ℕ) → tau w A g ≤ (s : ℤ))
    (ht : ∀ e ∈ l, ∀ n, SB V n ↑e.1 e.2) : ∀ e ∈ (d, s) :: l, ∀ n, SB V n ↑e.1 e.2 := by
  intro e he n
  rcases List.mem_cons.mp he with h1 | h1
  · rw [h1]
    intro w A g hw hs hg _ hd
    exact h w A g hw hs hg hd
  · exact ht e h1 n

theorem oracle_ok {V : Type} [Fintype V] [DecidableEq V] :
    ∀ e ∈ DP.Gen.O, ∀ n, SB V n ↑e.1 e.2 :=
  o_cons (d := [3,3,3,3,3,3,3,3,3,3,4]) (s := 6020)
    (Enum.G43333333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,3,3,4]) (s := 1200)
    (Enum.G433333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,3,3,4,4,4]) (s := 11760)
    (Enum.G44433333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,3,3,6]) (s := 1728)
    (Enum.G633333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,3,4,4,5]) (s := 6552)
    (Enum.G5443333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,3,4,5]) (s := 2016)
    (Enum.G543333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,3,5]) (s := 640)
    (Enum.G53333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,4]) (s := 231)
    (Enum.G4333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,4,4]) (s := 720)
    (Enum.G44333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,4,4,4]) (s := 2223)
    (Enum.G444333333.sb V) (
  o_cons (d := [3,3,3,3,3,3,5,5]) (s := 1080)
    (Enum.G55333333.sb V) (
  o_cons (d := [3,3,3,3,3,4,4,4,5]) (s := 3765)
    (Enum.G544433333.sb V) (
  o_cons (d := [3,3,3,3,3,4,4,5]) (s := 1215)
    (Enum.G54433333.sb V) (
  o_cons (d := [3,3,3,3,3,4,4,7]) (s := 1568)
    (Enum.G74433333.sb V) (
  o_cons (d := [3,3,3,3,3,4,5,6]) (s := 1782)
    (Enum.G65433333.sb V) (
  o_cons (d := [3,3,3,3,4,4,4,4]) (s := 1280)
    (Enum.G44443333.sb V) (
  o_cons (d := [3,3,3,3,4,4,4,4,4]) (s := 4032)
    (Enum.G444443333.sb V) (
  o_cons (d := [3,3,3,3,4,4,4,4,6]) (s := 6000)
    (Enum.G644443333.sb V) (
  o_cons (d := [3,3,3,3,4,4,5,5]) (s := 2025)
    (Enum.G55443333.sb V) (
  o_cons (d := [3,3,3,3,4,4,6]) (s := 585)
    (Enum.G6443333.sb V) (
  o_cons (d := [3,3,3,4,4,4,4,4,5]) (s := 6776)
    (Enum.G544444333.sb V) (
  o_cons (d := [3,3,3,4,4,4,4,5]) (s := 2112)
    (Enum.G54444333.sb V) (
  o_cons (d := [3,3,3,4,4,4,4,7]) (s := 2800)
    (Enum.G74444333.sb V) (
  o_cons (d := [3,3,3,4,4,4,5]) (s := 657)
    (Enum.G5444333.sb V) (
  o_cons (d := [3,3,3,4,4,4,5,6]) (s := 3096)
    (Enum.G65444333.sb V) (
  o_cons (d := [3,3,3,4,4,5,6]) (s := 960)
    (Enum.G6544333.sb V) (
  o_cons (d := [3,3,4,4,4,4]) (s := 225)
    (Enum.G444433.sb V) (
  o_cons (d := [3,3,4,4,4,4,4,6]) (s := 3256)
    (Enum.G64444433.sb V) (
  o_cons (d := [3,3,4,4,4,4,5,5]) (s := 3480)
    (Enum.G55444433.sb V) (
  o_cons (d := [3,3,4,4,4,4,6]) (s := 1024)
    (Enum.G6444433.sb V) (
  o_cons (d := [3,3,4,4,4,5,5,6]) (s := 5088)
    (Enum.G65544433.sb V) (
  o_cons (d := [3,4,4,4,4,5,6]) (s := 1648)
    (Enum.G6544443.sb V) (
  o_nil))))))))))))))))))))))))))))))))

theorem good_all {V : Type} [Fintype V] [DecidableEq V] (n : ℕ) :
    Good V DP.Gen.T n :=
  good DP.Gen.all_ok oracle_ok n

theorem coarse_all : ∀ m, m < DP.Gen.U.length → coarseOK DP.Gen.T m (DP.Gen.U.getD m 0) = true
  | 0, _ => DP.Gen.coarse0
  | 1, _ => DP.Gen.coarse1
  | 2, _ => DP.Gen.coarse2
  | 3, _ => DP.Gen.coarse3
  | 4, _ => DP.Gen.coarse4
  | 5, _ => DP.Gen.coarse5
  | 6, _ => DP.Gen.coarse6
  | 7, _ => DP.Gen.coarse7
  | 8, _ => DP.Gen.coarse8
  | 9, _ => DP.Gen.coarse9
  | 10, _ => DP.Gen.coarse10
  | 11, _ => DP.Gen.coarse11
  | 12, _ => DP.Gen.coarse12
  | 13, _ => DP.Gen.coarse13
  | 14, _ => DP.Gen.coarse14
  | 15, _ => DP.Gen.coarse15
  | 16, _ => DP.Gen.coarse16
  | 17, _ => DP.Gen.coarse17
  | 18, _ => DP.Gen.coarse18
  | 19, _ => DP.Gen.coarse19
  | m + 20, h => by
    have h' : m + 20 < 20 := h
    omega

theorem ub {V : Type} [Fintype V] [DecidableEq V] (m : ℕ) (hm : m < 20) :
    UB V (fun k => DP.Gen.U.getD k 0) m :=
  ub_all good_all DP.Gen.u_ok coarse_all (by decide) m hm

theorem upper20 {LD : List (ℕ × ℕ)} (hD : DENH LD)
    (hm : ∀ p ∈ [(4444444444, 39918), (44444443333, 39918)], p ∈ LD) : ∀ d ∈ Denominators 20, d ≤ 39918 := by
  intro d hd
  obtain ⟨r, hr, rfl⟩ := hd
  obtain ⟨w, A, s, t, hw, hs, ht, hst, hc, hds, hres⟩ := bridge (by decide : 0 < 20) hr
  have h1 : UB (Vertex 20) (fun k => DP.Gen.U.getD k 0) (18 + 1) := ub (18 + 1) (by decide)
  have h0 : UB (Vertex 20) (fun k => DP.Gen.U.getD k 0) 18 := ub 18 (by decide)
  rcases top (m := 18) (t := 39918) (tops := DP.Gen.tops20) good_all h1 h0 (by decide)
    (by decide) DP.Gen.top_ok20 (by decide) hw ht hds with h | ⟨hsimple, dl, hdm, hdd⟩
  · exact den_le_of_tau_le hw hs ht hst hc hres (le_of_lt h)
  · have hdm' : dl ∈ [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4]] := hdm
    rcases List.mem_cons.mp hdm' with h' | hdm'
    · subst h'
      exact hD.get hw hsimple hs ht hst hc hres (n := 4444444444) (T := 39918)
        (hm _ (by decide)) (by norm_num) hdd
    rcases List.mem_cons.mp hdm' with h' | hdm'
    · subst h'
      exact hD.get hw hsimple hs ht hst hc hres (n := 44444443333) (T := 39918)
        (hm _ (by decide)) (by norm_num) hdd
    exact absurd hdm' List.not_mem_nil

end Final
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R1.H2 :=
  A340708F.Final.upper20 A340708F.Enum.den20 (fun _ h => h)
