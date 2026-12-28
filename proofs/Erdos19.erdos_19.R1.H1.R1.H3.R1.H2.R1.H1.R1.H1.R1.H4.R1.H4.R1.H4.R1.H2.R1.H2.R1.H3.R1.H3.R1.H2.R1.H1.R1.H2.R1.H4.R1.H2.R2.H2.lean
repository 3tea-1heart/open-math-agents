import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2

/-! Supply checked witnesses for a twelve-block meeting branch. -/

open E19TwelveZeroPlain42

namespace E19TwelveZeroPlain42.Group10005

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x227c505e0916ce47a3fccd122d9c94f9f99a245b3b38214c7c48b6774fa53af8916ce44f8b784122d9c916a0ebe245b391dec4c7c48b67252a098f8916cf1288e75f122d9f40694ebe245b3c5dc2e17c48b676a150c2f8916cf8a6a185f122d9c8a06751a245b392e0a8d7c48b67e45ec1af8916cf176f5191122d9da8516322245b3e29a2c64448b6714abafa88916cfcdaf5191122d9f9b0388d4245b3f20d36fa848b67145652be8916ce4a7ccf3d122d9f403ee77a245b3e24b019f448b67cff8f34b0916cf892b5316122d9f3560c42c245b3e24a7b12048b67) (Lean.RArray.leaf 0x44803cd4448b67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(43,0x198147de65d6d455c6d56991985d65544d24503ce34c2ca2481c61461440c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 3) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 3 data (by decide +kernel)

end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x23ff8e5b2516ce4ad81cb64a2d9dc8ea7174945b38f54ca82128b671e4fe1842516ce3f78c3084a2d9e2f97b090945b3e823f1d2128b6775790c242516cfa13218484a2d9c732db45a945b389a2cbee928b6712ebe45d2516ce28b0c8ba4a2d9e2f94e2f4945b3c5e12b3e928b6774fa567d2516cfa034acfa4a2d9c733e8602945b38a2d9eae928b67e70538bd2516ce2958cbba4a2d9f9b7291f4945b3e7feeef4d28b67e6c5dde9a516ce399695d54a2d9c7ee94acc945b3e81ea4e9928b67256bf7932516cfa020e0264a2d9f3fe80ccc945b3e7fcd4bfd28b67) (Lean.RArray.leaf 0x224baf410945b38e65b0d9528b67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(49,0x1c85971981f51e3d139d3ce71b6996175955034d244e40f38d30b2892071831440c20c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 5) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 5 data (by decide +kernel)

end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x894584fe7316cfa036c9fce62d9c900785f9cc5b392b730bf398b678be6473e7316cfa0907d7ce62d9dd5e59cf9cc5b3e84cb39f398b67245b09757316ce44fd6365e62d9e2f0ac65dcc5b3ba7d58cbb98b67d01ab1977316cfa029ff2ee62d9c89f5b443cc5b389a2cca1f98b67256bf8f9f316ce25d7cb87e62d9c5161970fcc5b3c5f29d11f98b678bc257e3f316cee9f4afc7e62d9f40695f8fcc5b39140d0bd798b67145b3ec3f316cfce0a7447e62d9c52b19d0fcc5b3f36e52f1f98b67e6c63903f316ce44fa95c9e62d9c95b14ab5cc5b3e8086596b98b67) (Lean.RArray.leaf 0x113b3e68c0c5b391fff4bab98b67256c69757316ceea507d7ce62d9dc9f3e5d5cc5b3913eb0d6798b6723ff8fc1f316ce4ad81f83e62d9dc8ea770fcc5b3922dca7f398b67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(64,0x56551392342228c26128946080169d71f79d71b6996175815135544c80524503ce34c24b289207185103081040040040), (19,0x29a204207e76db6a88209e66db697)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 6) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 6 data (by decide +kernel)

end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.leaf 0x1139a471aba2d9e2fbf8e35745b3b961a4b6ae8b6713459d785d16cf12026af0ba2d9d12ab1091745b38975f4fc2e8b67723aa1f85d16ce28b0d3f0ba2d9dd3e97061745b3c5f29f2c2e8b67d01a5c185d16ceeaf0bcb0ba2d9f42617961745b3a34341c6ae8b674756096d5d16ce8fe6071aba2d9dd5e9e235745b3e84d3c46ae8b678be7588d5d16cfce0eb11aba2d9d12aab571745b3a3b533be2e8b6747e869bc5d16cfa130d378ba2d9c52a67771745b3f36cee3e2e8b67)
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(34,0x19ace0f7b42b49ca307b9ac2b16a4a0e62948318820)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 32) :: unpack j (code / 32)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 9) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 9 data (by decide +kernel)

end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x8bc2b732ab16cee9f56e65562d9f406adccaac5b389a2cf6f958b67890136df2b16ce89558b16562d9c4bafad7cac5b3b91d51af958b6714586b5f2b16cee9f4bafe562d9e2f94fefcac5b3e80d2ebf958b6775785fbf2b16cfa130bf7e562d9d12a2dae8ac5b39d91ca73d58b673c9014e7ab16cf1775b3cf562d9f14de279eac5b3a2555761958b674686dea7ab16ce8ed9a2cf562d9d1fcd7a9eac5b3babd69d3d58b67d09ad3a7ab16cf17cf674f562d9f9c1ece9eac5b39ca358ce158b67476ac296ab16cfa0246f2d562d9cf23dca5aac5b3f36d1bcb558b67) (Lean.RArray.leaf 0x44a8ab562b16ce8bfcb2bd562d9e2735fa9eac5b3a3b56caf558b678bf03ea7ab16ce8c00a2cf562d9d9e8e859eac5b3b96d08b3d58b6774fcd167ab16cfa039a2cf562d9e24020de0ac5b389a275bc158b67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(60,0x2eba8ba4ba689e77669642a31868a181f79d71b55a6585d65544d244c2cb28740f38d30b2892071851030c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 10) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 10 data (by decide +kernel)

end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0xd04847274716ce8c00a86a8e2d9d9e8e90d51c5b3a3b66a1aa38b6774fcd4354716cf17cf6cea8e2d9f407350d51c5b3b96d0a1aa38b678bbadcb54716ced42f196a8e2d9f14de32d51c5b3a34343e0e38b6789cd27c1c716cf17dfcf838e2d9d136155ff1c5b3a2f4c6d0e38b6772c34da1c716ce8eac1b438e2d9dd39836871c5b3c5f3ae60e38b67d0060da1c716ceeaf4f9838e2d9f4269f3071c5b3a27782a5a38b67476b78cb4716cfa025db968e2d9c96fe772d1c5b3e26e3ee5a38b67234bb54b4716ce8fd2f6168e2d9f4265ec2d1c5b3f271cd85a38b67) (Lean.RArray.leaf 0x916e759d1c5b3c4976369e38b6789458d674716cf17cc9f4e8e2d9d13b2a0ab1c5b3a315f4a9a38b674686e1754716cf139b02ea8e2d9d1e61a54d1c5b3c5f820baa38b67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(54,0x8e9a279a59238a38a18207de75871b69a6585d65544d23cc4503ce34c2ca2480c81c6145103082040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 12) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 12 data (by decide +kernel)

end Prefix12

namespace Prefix17
def data : List Nat := [
  29287889001941863, 16463185375562599, 2863355847936871, 16076307338005351, 2662969853774695, 19688538848004967, 2712283594525543, 2712283594525543, 19694391185541991, 2712283594525543, 9925573970135911, 19393812194298727]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 17) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 17 data (by decide +kernel)

end Prefix17

namespace Prefix18
def data : List Nat := [
  29289240434412391, 16464536808033127, 16076310347877223, 29288084643613543, 19694586827213671, 19694586827213671, 16463381017234279, 10051102587587431, 2712286604397415, 9925769611807591, 2712286604397415, 16075227940621159, 9850716593425255, 9662876127431527,
  19694586827213671, 19394007835970407, 19369350965594983, 16162875409533799, 9925769611807591]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 18) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 18 data (by decide +kernel)

end Prefix18

namespace Prefix20
def data : List Nat := [
  19689125773020007, 5116915381144423, 19694592846957415, 19394013855714151, 19394013855714151, 16187923563252583, 9925775631551335]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 20) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 20 data (by decide +kernel)

end Prefix20

namespace Prefix24
def data : List Nat := [
  19394013855714151]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 24) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 24 data (by decide +kernel)

end Prefix24

namespace Prefix33
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 33) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 33 data (by decide +kernel)

end Prefix33

namespace Prefix34
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 34) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 34 data (by decide +kernel)

end Prefix34

namespace Prefix36
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 36) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 36 data (by decide +kernel)

end Prefix36

namespace Prefix40
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 40) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 40 data (by decide +kernel)

end Prefix40

namespace Prefix48
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 48) :=
  E19TwelveZeroPlain42.checked_data 1 0 0 0 4 48 data (by decide +kernel)

end Prefix48

theorem checked : ∀ m ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48], Classical.choose (E19TwelveZeroPlain42.prefix_goal 1 0 0 0 4 m) := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Prefix3.checked
  · exact Prefix5.checked
  · exact Prefix6.checked
  · exact Prefix9.checked
  · exact Prefix10.checked
  · exact Prefix12.checked
  · exact Prefix17.checked
  · exact Prefix18.checked
  · exact Prefix20.checked
  · exact Prefix24.checked
  · exact Prefix33.checked
  · exact Prefix34.checked
  · exact Prefix36.checked
  · exact Prefix40.checked
  · exact Prefix48.checked

end E19TwelveZeroPlain42.Group10005

namespace E19TwelveZeroPlain42.Group00005

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x227c505dcfb311e8ff3327d9894f9f9993eccce08531e9f6674fa53af4fb3113e2de0e7d98916a0ebd3ecc477b131e9f66252a098f4fb344a239d7a7d9b40694ebd3ecd1770b85e9f666a150c2f4fb3629a8617a7d988a0619f93ecc4b82a35e9f66e45ec1af4fb345dbd46427d99a85163213ecd8a68b1909f6614abafa84fb3736bd46427d9b9b0388d33ecdc834dbe99f66145652be4fb3129f33cf27d9b403ee7793ecd892c067c9f66cff8f34acfb3624ad4c567d9b3560c42b3ecd8929ec479f66) (Lean.RArray.leaf 0x11200f3509f66))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (49 * (i % 32))) % (2 ^ 49)
def encoded : List (Nat × Nat) := [(43,0x198147de65d6d455c6d56991985d65544d24503ce34c2ca2481c61461440c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 3) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 3 data (by decide +kernel)

end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x23ff8e5aebb312b6072d75d99c8ea7173aecc3d532a07d7661e4fe183ebb30fde30c1f5d9a2f97b08faecda08fc747d76675790c23ebb3684c8611f5d98732db459aecc268b2fb9d76612ebe45cebb30a2c322e75d9a2f94e2f3aecd1784acf9d76674fa567cebb3680d2b3e75d98733e2ae1aecc28b67ab9d766e70538bcebb30a5632ee75d9b9b7291f3aecd9ffbbbd2d766e6c5dde96bb30e65a57535d987ee94acbaecda07a93a5d766256bf792ebb36808380975d9b3fe80ccbaecd9ff352fed766) (Lean.RArray.leaf 0x224baf40faecc3996c364d766))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (49 * (i % 32))) % (2 ^ 49)
def encoded : List (Nat × Nat) := [(49,0x1c85971981f51e3d139d3ce71b6996175955034d244e40f38d30b2892071831440c20c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 5) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 5 data (by decide +kernel)

end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x894584fe39b3680db27f1cd98900785f8e6cc4adcc2fc73668be6473e39b368241f5f1cd99d5e59cf8e6cda132ce7c7366245b097539b3113f58d95cd9a2f0ac65ce6cce9f5632e7366d01ab19739b3680a7fcb9cd9889f5b442e6cc268b32877366256bf8f9b9b30975f2e1dcd985161970ee6cd17ca744773668bc257e3b9b33a7d2bf1dcd9b40695f8ee6cc450315657366145b3ec3b9b373829d11dcd9852b19d0ee6cdcdb94bc77366e6c63903b9b3113ea5725cd9895b14ab4e6cda021965a7366) (Lean.RArray.leaf 0x113b3e68b26cc47ffd2ea7366256c697539b33a941f5f1cd99c9f3e5d4e6cc44fac359736623ff8fc1b9b312b607e0dcd99c8ea770ee6cc48b729fc7366))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (49 * (i % 32))) % (2 ^ 49)
def encoded : List (Nat × Nat) := [(64,0x56551392342228c26128946080169d71f79d71b6996175815135544c80524503ce34c24b289207185103081040040040), (19,0x29a204207e76db6a88209e66db697)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 6) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 6 data (by decide +kernel)

end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.leaf 0x44e691c691d9a2fbf8e348ecce58692da476613459d7823b344809abc11d9912ab10908ecc25d7d3f04766723aa1f823b30a2c34fc11d99d3e970608ecd17ca7cb04766d01a5c1823b33abc2f2c11d9b426179608ecc8d0d071a47664756096d23b323f981c691d99d5e9e2348ecda134f11a47668be7588d23b37383ac4691d9912aab5708ecc8ed4cef8476647e869bc23b3684c34de11d9852a677708ecdcdb3b8f84766)
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (49 * (i % 32))) % (2 ^ 49)
def encoded : List (Nat × Nat) := [(34,0x19ace0f7b42b49ca307b9ac2b16a4a0e62948318820)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 32) :: unpack j (code / 32)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 9) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 9 data (by decide +kernel)

end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x8bc2b73271b33a7d5b9938d9b406adcc9c6cc268b3dbde366890136def1b3225562c578d984bafad7bc6cce47546bde36614586b5ef1b33a7d2ebf78d9a2f94fefbc6cda034bafde36675785fbef1b3684c2fdf78d9912a2dae7c6cc764729cee3663c9014e771b345dd6cf3b8d9b14de279dc6cc89555d85e3664686dea771b323b668b3b8d991fcd7a9dc6cceaf5a74ee366d09ad3a771b345f3d9d3b8d9b9c1ece9dc6cc728d6337e366476ac29671b368091bcb38d98f23dca59c6cdcdb46f2ce366) (Lean.RArray.leaf 0x44a8ab55f1b322ff2caf38d9a2735fa9dc6cc8ed5b2bce3668bf03ea771b3230028b3b8d999e8e859dc6cce5b422cee36674fcd16771b3680e68b3b8d9a24020ddfc6cc2689d6efe366))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (49 * (i % 32))) % (2 ^ 49)
def encoded : List (Nat × Nat) := [(60,0x2eba8ba4ba689e77669642a31868a181f79d71b55a6585d65544d244c2cb28740f38d30b2892071851030c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 10) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 10 data (by decide +kernel)

end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x67a3a4350db323b66a1a86d99d3f350d436cd17cf6cea1b66d01cd4350db3396d0a1a86d9a2eeb72d436ccd42f196a1b66c5378cb50db3234343e0c6d9a27349f0636cd17dfcf831b6644d8557f8db322f4c6d0c6d99cb0d368636cc8eac1b431b6674e60da18db345f3ae60c6d9b4018368636cceaf4f9831b66d09a7cc18db3227659c746d991e614a2c36cc89de0a961b66476b78cb0db3680976e586d9896fe772c36cd89b8fb961b66234bb54b0db323f4bd8586d9b4265ec2c36cdc9c736161b66) (Lean.RArray.leaf 0x113b3e68b26cc48b73ace1b66892ec6d38db344a2c6b386d9a2f993e9c36ccea508e4e1b6644eca82a8db32315f4a986d991a1b85d436cd139b02ea1b66479869530db345f820ba86d9b41211c9c36cc8c00a86a1b66))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (49 * (i % 32))) % (2 ^ 49)
def encoded : List (Nat × Nat) := [(64,0x9639e6b2baa3a698688679a59259238a28607da79d71c6da6585d655444e4d24503ce34c2ca2480c81c6145103082040), (2,0xb65)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 12) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 12 data (by decide +kernel)

end Prefix12

namespace Prefix17
def data : List Nat := [
  457623265625958, 257237271463782, 44739935094630, 251192302126950, 41608903935846, 307633419470694, 42379431135078, 42379431135078, 307724862244710, 42379431135078, 155087093253990, 303028315506534]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 17) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 17 data (by decide +kernel)

end Prefix17

namespace Prefix18
def data : List Nat := [
  457644381758310, 257258387596134, 251192349156198, 457626322527078, 307727919145830, 307727919145830, 257240328364902, 157048477901670, 42379478164326, 155090150155110, 42379478164326, 251175436542822, 153917446742886, 150982439461734,
  307727919145830, 303031372407654, 302646108808038, 252544928244582, 155090150155110]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 18) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 18 data (by decide +kernel)

end Prefix18

namespace Prefix20
def data : List Nat := [
  458017699928934, 307642590174054, 257631705766758, 157439855303526, 79951802800998, 251759445744486, 154308824144742, 458018846546790, 307728013204326, 307728013204326, 257632852384614, 157439855303526, 303031466466150, 303031466466150,
  252936305646438, 155090244213606, 252551042046822, 155090244213606, 154308824144742, 151569194275686]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 20) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 20 data (by decide +kernel)

end Prefix20

namespace Prefix24
def data : List Nat := [
  307728013204326, 157439855303526, 303031466466150, 302646202866534, 155090244213606, 154308824144742, 151569194275686]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 24) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 24 data (by decide +kernel)

end Prefix24

namespace Prefix33
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 33) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 33 data (by decide +kernel)

end Prefix33

namespace Prefix34
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 34) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 34 data (by decide +kernel)

end Prefix34

namespace Prefix36
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 36) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 36 data (by decide +kernel)

end Prefix36

namespace Prefix40
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 40) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 40 data (by decide +kernel)

end Prefix40

namespace Prefix48
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 48) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 0 4 48 data (by decide +kernel)

end Prefix48

theorem checked : ∀ m ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48], Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 0 4 m) := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Prefix3.checked
  · exact Prefix5.checked
  · exact Prefix6.checked
  · exact Prefix9.checked
  · exact Prefix10.checked
  · exact Prefix12.checked
  · exact Prefix17.checked
  · exact Prefix18.checked
  · exact Prefix20.checked
  · exact Prefix24.checked
  · exact Prefix33.checked
  · exact Prefix34.checked
  · exact Prefix36.checked
  · exact Prefix40.checked
  · exact Prefix48.checked

end E19TwelveZeroPlain42.Group00005

namespace E19TwelveZeroPlain42.Group00015

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x133960734dcb67736be867e9cb678a33e867e9cb67106061298dcb677360851e29cb674480242bb9cb67721023fe29cb670a157e37e9cb6708d7fac34dcb67129f3f534dcb67629a4067e9cb6762f56067e9cb67625b3f47e9cb671140cec34dcb670a16eab7e9cb670a58c4d7e9cb670ab3e4d7e9cb67625008d7e9cb6788d850d7e9cb6708cc97798dcb670fc640098dcb675fc1411e29cb670a0b876e29cb670a5897fe29cb670ab3b7fe29cb6788d823fe29cb670e67cf798dcb670a0a1aee29cb67624fdbfe29cb67113e2e010dcb670a144443a9cb67624a8963a9cb67) (Lean.RArray.leaf 0xa2b34e34dcb67113e289365cb67095e047139cb67336a287139cb6709a2850579cb67336b626579cb670a1449f5a9cb6708ca23910dcb670fc66ce34dcb67625104dc69cb6730b5e5955dcb676252715c69cb6712967167cdcb67629f81ec69cb670fc8d567cdcb671065cf87cdcb6762faa1ec69cb67737129ec69cb678a3929ec69cb674480510579cb67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (56 * (i % 32))) % (2 ^ 56)
def encoded : List (Nat × Nat) := [(64,0x51e79d30b21b71b6886476460810984d24974515934153d44d245038f3ce34c2c82852480c71c3185103081040041000), (64,0x820acb6db53082b1862ba8261899249248c329451465a109904279a588f3e48e28600984154925d141059541e3cf3df), (50,0xcc10414d8aad62ba9862642261055079b64161345538a0c302fbe0cf2c70bc10414ee62a082)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 3) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 3 data (by decide +kernel)

end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x8cc97798dcb670a589964f7cb670ab3b964f7cb677365c80977cb678a2dc80977cb67113e2e010dcb6708ca23910dcb671293e03df7cb670fc6443df7cb670e666cdff7cb6712951a3237cb670e67d3adf7cb6708d7fac34dcb67129686b237cb67680d3f4237cb6712e3974237cb67629a9b8237cb67133eb74237cb6762f5bb8237cb670fc8eab237cb67100ac4d237cb675fc1c91237cb671065e4d237cb67601ce91237cb678a290d1237cb6708cc9badf7cb670fbd876877cb67100a97f877cb675fc19c3877cb671065b7f877cb67601cbc3877cb678a28e03877cb67) (Lean.RArray.leaf 0xfc66ce34dcb67113e289365cb6711dda06b87cb67391c286b87cb67122d576fc7cb670a2b0c3df7cb67391d625fc7cb67449718ffc7cb670fc649eff7cb67680304d6b7cb67100d2d56b7cb67685181e6b7cb671293e5eff7cb670a2b11eff7cb6708cb34dff7cb670fc77e3237cb676251064337cb670a2c463237cb6744a24f6fc7cb67625272c337cb67740b4c7337cb671140cec34dcb670a2db2b237cb67629f835337cb670a5b2ec337cb670ab43ff237cb6762faa35337cb6773712b5337cb678a392b5337cb674496ec2607cb67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (56 * (i % 32))) % (2 ^ 56)
def encoded : List (Nat × Nat) := [(64,0x9a588e3a43a38a286011c7c479c09c75c6da6996185d15954544915144d24924503ce34d18c2ca249207185103082040), (64,0x555bb44327cccf269a69a699c71c11596bd556eb56b109a8a28a1966b4929ccaa59a595098b88e3898e9868a139e5950), (59,0x3d5d8638455b55bb4432c55badb109a58a589c7185d155148f283e79dbde57f3beb9618e11dd5b59676d565af)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 5) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 5 data (by decide +kernel)

end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x625273769ecb67740b4d269ecb670e67cf798dcb670a2db3659ecb6712e397f59ecb67629f84069ecb67133eb7f59ecb6762faa4069ecb6773712c069ecb678a392c069ecb6708cc97798dcb67100ac5859ecb670a5b2f769ecb671065e5859ecb670ab440a59ecb677365f5969ecb678a2df5969ecb67113e2e010dcb6708d55a010dcb67129f443b1ecb67113f6cdd1ecb6712a07e2f5ecb67625bc7ef5ecb671140d3ab1ecb6708d7ffab1ecb6712a1eaaf5ecb67680d6ccf5ecb6712e3c4cf5ecb67629ac90f5ecb67133ee4cf5ecb6762f5e90f5ecb678a34710f5ecb67) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x122d58232ecb670a2b39cb1ecb67391d63132ecb67680e68d3decb67680fd553decb6712e62d53decb676851af73decb6768accf73decb6708d698dd1ecb67625c6a405ecb670a1580521ecb671140cec34dcb6708d7fac34dcb6744a27cfceecb67629fb0e05ecb670fc6777d1ecb6762fad0e05ecb67737158e05ecb678a3958e05ecb670a16ecd21ecb67625dd6c05ecb67129f49ed1ecb670a2b3f7d1ecb67680d3ff59ecb6708ca23910dcb6712951ae59ecb670fc77ee59ecb67625106f69ecb670a2c46e59ecb6744a250232ecb67129687659ecb670fc8eb659ecb67) (Lean.RArray.leaf 0x1cc44f545f2b6711e8ff80ddcb67338c4f80ddcb67449719b32ecb670a2b34e34dcb67129f3f534dcb670fc671cb1ecb67122d84fceecb67338d8e5ceecb67113e289365cb6711e90468aecb67338c5468aecb67)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (56 * (i % 32))) % (2 ^ 56)
def encoded : List (Nat × Nat) := [(64,0x32649183c58e9d1a7099336689973264899305cb962a5099024408901e3870d183060516282880c1430910203860c1828406080810408080), (64,0xc19606561188408118ae04098025eb972d58ad58e1c3870e4ea9529502c5a74c992a4168cd9a3a74e9d2a55121427101f26689933668a17), (64,0x1ac952a52c15051629e0b16dc50a14f058b4e285257811cb468559860c8033b74e5d3904e070e1aa458b6e2850a6c2da8462d1a3468cd9b2), (64,0x4c952233668997265c80c18145050c0e5ca931224889119468d1e3058302244183228c0b11f4314da14180fc60c7ca1ea6483870e1c9d38d), (37,0x468f1828c19146057c29b0c18f942648a9e0a14f05257811c8a14d9a84621172a)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 6) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 6 data (by decide +kernel)

end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x5fc92d348bcb67736871348bcb674680a1c48bcb67740dc8c48bcb670e666cdff7cb670953e4bdcbcb6730926cbdcbcb6709a261cdcbcb670a0a24bdcbcb6734c11a100bcb6762510eac0bcb670a58a1cdcbcb67350f97200bcb6744802dcdcbcb670e67d98d87cb6711e046dfc7cb67391ecedfc7cb6709a502900bcb670a0b913dcbcb6734c286900bcb6762527b2c0bcb67629f8bbc0bcb670ab662900bcb67356ab7200bcb67467b60400bcb6762faabbc0bcb67740b54dc0bcb674482ce900bcb670a5b372c0bcb6745e13f200bcb67737133bc0bcb678a3933bc0bcb67) (Lean.RArray.leaf 0x4480ac1fc7cb67113f6287a5cb6711deda5fc7cb67391d625fc7cb67122d576fc7cb6712951a3237cb6762511a100bcb67629f97200bcb67449718ffc7cb674499818447cb6732392d348bcb6745d871348bcb67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (56 * (i % 32))) % (2 ^ 56)
def encoded : List (Nat × Nat) := [(64,0x80386081f79e75c6184826da6586185d609551308a48205140f38e10e34c08b0c30c22810ca2481c7185140103042040), (64,0x4e45d408a4ca5d408a0818e79e30a70a79eb0aaa689e658295391861809862309b6996186175825544c229328e38e8a0), (7,0x20829960a5)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 9) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 9 data (by decide +kernel)

end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x34cc7e0d32cb67625c72a932cb671140d98aaecb6711ebaadceecb67338efadceecb6709a5034372cb6744a4e5816ecb670a16f53af2cb6734cdea8d32cb67625ddf2932cb670a5b37df72cb6735122d31b2cb6745e3d531b2cb6762a22d31b2cb677373d531b2cb670ab6634372cb674680cf51b2cb6762fd4d31b2cb67740df651b2cb678ad8cf51b2cb670a58cf5af2cb6744805b5af2cb6709a28f5af2cb670a55f65af2cb67350fc4ad32cb67629fb94932cb670ab3ef5af2cb67356ae4ad32cb6745e16cad32cb6762fad94932cb677371614932cb678a39614932cb67) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x129f443b1ecb6734cb4418f2cb67625b4418f2cb6711ea3e5ceecb67338d8e5ceecb6712a07e2f5ecb67625c7e0d32cb674480531faecb67122d84fceecb67629fc4ad32cb674480acd32ecb670e66633de5cb6711dedb132ecb67391d63132ecb67122d58232ecb6712951ae59ecb6734c11ac372cb6745e13fd372cb6762511ac372cb67350f97d372cb67629f97d372cb67113e2e4565cb6711e90a1aaecb67338c5a1aaecb67129f49ed1ecb6734cb49caf2cb67625b49caf2cb6744a27cfceecb67113f6cdd1ecb67095f48baf2cb67336b6cbaf2cb670a1588baf2cb67) (Lean.RArray.leaf 0x113e289365cb6711e90468aecb67338c5468aecb67449719b32ecb67)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (56 * (i % 32))) % (2 ^ 56)
def encoded : List (Nat × Nat) := [(64,0x264cb15284c9922a50a142448a94264c911224020f1e3c70d1a3460a1224483161c186140c0891228483101c1830c041810a101830404080), (64,0x12244a74c0c1a5468908912244894880f83060cf070c890a23e80f9f3c8d12112244a03e0cf0b0e0c3070c74e1b3468d1a3468d1a3260b93), (64,0x160c3070c2c1860605bb76a901c38505bb780ddba47ef81837af1db76ee8f8306e5c37061db3162d573466c98b05eb96ac56a94a81224509), (25,0x3f060deba3e0c1b9061db2e60bd72d58ad006407cf20)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 10) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 10 data (by decide +kernel)

end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x252a35cb3d96cee9cc6af7032d9e2fc03e6e065b3e8031abdc0cb6775832f9b8196cfa1465f37032d9c89fb66e8f65b391dee4b540cb676704696a8196ce48b58715032d9e2512ce2a065b3929524b540cb6774fcfc0f0196cf17871f1e032d9f4073951c065b392e3a1c540cb676a203f8f0196cf8a80518e032d9c7aa47aaa065b3c497235540cb6720159eaa8196ceeb07129e032d9c9180143c065b3c499973dc0cb678949f50f0196cf17e0d29e032d9c9731b91c065b3e851b94380cb67201a6fb38196cfce20a50e032d9dd8e7253c065b3e8acd94380cb67) (Lean.RArray.leaf 0x44f8a24d972d9c8f482345765b3b38c5468aecb6713450e3f5d96cf1289f3f3bb2d9c94fa21d8f65b3ba7d441340cb67d01a88268196cece363973bb2d9c916c27e7765b392a07e2f5ecb67d01cfc0f0196ce47a8f973bb2d9f1500fe3c065b3c49719b32ecb671cccc67bcb96ce477b6c4cbb2d9dc8eb1899765b3922d58232ecb67))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (55 * (i % 32))) % (2 ^ 55)
def encoded : List (Nat × Nat) := [(64,0x7638a181f79d71b69658c3151961996175965965955134924913ce40f3ce34d3062ca1840892481c61450c51020c2040), (64,0x1a748f95d75f79d71b6943903ce2c6102a6992e1a9a64b86cb1c29a6fa69badb061ab9aaa69a131869e648f960824760), (8,0x1ad186ae84c6)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 12) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 12 data (by decide +kernel)

end Prefix12

namespace Prefix17
def data : List Nat := [
  27673720097852263, 14849016471472999, 5230490089409383, 16076382023437159, 5030104095247207, 19669434629868391, 5116403141561191, 5116403141561191, 19669434629868391, 5116403141561191, 5116403141561191, 19306432042617703, 27673720097852263, 14849016471472999,
  5230490089409383, 19669434629868391, 19669434629868391]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 17) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 17 data (by decide +kernel)

end Prefix17

namespace Prefix18
def data : List Nat := [
  27686244174711655, 14861540548332391, 14510866396269415, 27684895752112999, 19669630271540071, 19669630271540071, 14860192125733735, 5241665743670119, 5116598783232871, 5116598783232871, 5116598783232871, 14509517973670759, 5041279749507943, 8097166178397031,
  19669630271540071, 19318956119477095, 19281778182114151, 5116598783232871, 5116598783232871, 27686244174711655, 14861540548332391, 27684895752112999, 19669630271540071, 19669630271540071, 14860192125733735, 5241665743670119, 19669630271540071]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 18) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 18 data (by decide +kernel)

end Prefix18

namespace Prefix20
def data : List Nat := [
  19694678425258855, 5116598783232871, 19694678425258855, 19318956119477095, 19306435052489575, 5116598783232871, 5116598783232871, 19694678425258855, 19694678425258855]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 20) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 20 data (by decide +kernel)

end Prefix20

namespace Prefix24
def data : List Nat := [
  19306435052489575]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 24) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 24 data (by decide +kernel)

end Prefix24

namespace Prefix33
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 33) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 33 data (by decide +kernel)

end Prefix33

namespace Prefix34
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 34) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 34 data (by decide +kernel)

end Prefix34

namespace Prefix36
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 36) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 36 data (by decide +kernel)

end Prefix36

namespace Prefix40
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 40) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 40 data (by decide +kernel)

end Prefix40

namespace Prefix48
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 48) :=
  E19TwelveZeroPlain42.checked_data 0 0 0 1 4 48 data (by decide +kernel)

end Prefix48

theorem checked : ∀ m ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48], Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 0 1 4 m) := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Prefix3.checked
  · exact Prefix5.checked
  · exact Prefix6.checked
  · exact Prefix9.checked
  · exact Prefix10.checked
  · exact Prefix12.checked
  · exact Prefix17.checked
  · exact Prefix18.checked
  · exact Prefix20.checked
  · exact Prefix24.checked
  · exact Prefix33.checked
  · exact Prefix34.checked
  · exact Prefix36.checked
  · exact Prefix40.checked
  · exact Prefix48.checked

end E19TwelveZeroPlain42.Group00015

/-! Supply checked witnesses for a twelve-block meeting branch. -/

open E19TwelveZeroPlain42

namespace E19TwelveZeroPlain42.Group00205

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x10068a067d534da0790a98d9f54d368350aa61fb5534da11771387ed54d368725aee367d534da072ee6ed1f54d3680f57035835534da1120b3d61306d36861139039b5534da0296cdfd1306d368100d37f435534da1c84b0fd1306d3684499975835534da1c8a62fd0d54d3680ab4eb744c1b4da04cfac326d54d368453d6edf002508a0419badd0d54d368451bcb8f002508a1132bb990354d368122d61dfb5534da112016dbf306d36844a259dfb5534da1176fcbff306d36812df5c767d534da1c96a4c5a506d36811e04b9db5534da04a5a00e6d54d368336cd39dcc1b4da0285b90e7306d36860fcc839cc1b4da02acf7967306d368) (Lean.RArray.leaf 0x45f3dbb979534da1176f6715406d3683abd6bb979534da04b78c714c26af68452599c496fbf9a1139a517ee54d3683abd3edfb9534da11313c43ee54d36845d20b8fb9534da1c8314e3ec26af68726276c9bd534da1c95c4dfff54d36811dee4cfb5534da072e8d399f54d368338234cfb5534da19b285207854d3680f548f6fb5534da112fedfd0354d3681b69d3c67d534da0c8c74ebed54d3680fc8e439b5534da0ce0e6e76d54d36845d117afb5534da1c93edf19f54d368123002a1f5534da04b98dcf7d54d36844a4faa1f5534da04cffaaf7d54d3687234ef3df5534da0763bcd630094228345586d8c02508a1125c8dbed54d368)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x62faadef48d34d8a28e4d7bd234d3624680cf668c1b4da1d037d99a306d36835122eb2f5534da1178f5acbd54d3682454d0f521534da11a03434bd54d3681339629725ab4da1d037df4bd54d368452599c496f497a1131c4eb6354d36845d8736935534da11a028fe4d54d368740dcaf935534da22362632e96ad3681065de59b5534da180738a66d54d3688a290699b5534da18bd6d426d54d3688a343d09b5534da228cf87a7306d368449763e8b9534da04803d5c9e54d36844e6bfcd101b4da0e4fdf5c9e54d3683abd6a4d101b4da113415165e54d3682343713979534da0e5b42a65e54d36844804235501b4da1139b04e5e54d368) (Lean.RArray.branch 4 (Lean.RArray.leaf 0x44c713ac20d34d891761cd9f234d36273687367c8d34d891a028fdf234d362740dcaf7c8d34d8a2b628fdf234d362122d61de48d34d88ce08d339234d3623a7e7e2088d34d89a039caf2234d362680fdf3c88d34d8848c00a82234d36245f834c088d34d884b98dcf2234d3626851b95c88d34d8841977961234d36268acd95c88d34d8a28e6f1f2234d3620fc8e43848d34d883d5c0d5b234d36245f807e6c8d34d884034dfcb234d36268518c82c8d34d89a2b2b20b234d3628a2e5932c8d34d88ce0e6e71234d36268030f72c8d34d8847812e71234d36245e1415348d34d884a5a00e1234d362629f8def48d34d884cfac321234d362) (Lean.RArray.leaf 0x1125c8db9234d36245e1c7e088d34d88d4407f82234d36262a0147c88d34d89ce20a572234d36244d06824e0d34d88eb071302234d36244a4faa088d34d88d448bac6234d36262a22eb188d34d89178f5ac6234d3627373d6b188d34d884d058a82234d3623b1ce4c088d34d891a034346234d36262fd4eb188d34d89d037df46234d3628ad8d0d188d34d8912665d5b234d362))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(64,0x71b19151513151219151c151b1a0519181304131715151615151413120e110e120e11100e11100f0e0e0d0c0b0b0a0907070807060504020401030201010000), (64,0x1b2f2f2e292d2c291f281a27270426022b2626012a17262526231c1b2726292628270325252626022626012523240124232221200b0b20091f0b0b0c1c1e1d1c), (64,0x1c1e1d1c1c071b202929282612230b0a09090707080707062e2928263523201f0c1c1b12340b0c091c32330b0b0a200b0b0932310909300707081f0707060c1c), (64,0x4b272526264f4f4e4d192b15151913151510104c4b2a0417052a04041010104a4948484746464544434241403f3c3d3e3d3c3b3a393837360b2009091f0b0c09), (64,0x7272725252626262615235d5c0c0b0907072727255a265b5a265a2359575858575656551353531252515453345251500b1c313130052a270404041726261010), (64,0x7e7d7c7b7f7e7d7c7b7a7973787776646674626262757271606f6e7473727170706f6e6c6d6a696c6b6a69606068676662656463626160605f5e200b090b1c1d), (44,0x9279737991908f74748b73727272716a8e856f8d79738c7174748b88728a888988878685848483828281807e)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 3) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 3 data (by decide +kernel)

end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 3 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x45e3ea9c32c5fd85cdcf7ce0cb17f612256d3aee21b4da2270e24e6f97f3e8356bf61c32c5fd86270e24e7265dea862fbeab832c5fd862713d6e898942288a7d8bc83e29fd84e4d0d3280d4d3680f54ea8a03534da1125dfa280d4d36823f4a630cb534da0401b94832d4d3687271b630cb534da0eaf298680d4d36845f3161a03534da1c89296280d4d3680f29779803534da025ddde60686d36839359b9803534da0e47b4e60686d36866aec8341a1b4da03f7eb0d00d4d3680a2dac341a1b4da19b1640d00d4d36889c302ac7e5fcfa11a02df89cb17f6189c302ac89977aa1d042b1f9cb17f6189c46f2ce62508a229f631f9cb17f61) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x725ada9739534da089e3eb10854d3687212c55b1a1b4da04034e56c0d4d368725d7b5979534da1c9e4fb102d4d36872298d5b03534da089d96807854d36823b04e41e1534da19b240c8896ad36822556ce0e21b4da0e475b328686d36844cfea1e4ac5fd8425d84328686d36845f2bafa1a1b4da08fd12c43886d36845e149d9f2c5fd84eaf12be8686d36866f69321f81b4da1cec12c42eb17f610f2810ca03534da067af8ac7854d368226c34e0cb534da19b285207854d3684480b68a1a1b4da1c831c483886d36872233920cb534da029594628686d368720ddd8a1a1b4da0402146280d4d368226d9baecb534da1134a2b822b17f61) (Lean.RArray.leaf 0x3abd6a4d101b4da048b73cc9e54d36845f3285279534da08c00aa65e54d36844804235501b4da0cf474a65e54d368393f7d7279534da1176f6715406d36812de31c5309abda1149667125befe681d91cc5979534da0e5b42a65e54d368350bc6d979534da044fd4e54c26af6845272ed8c033f9a1139a517ee54d3683abd3edfb9534da117cebb7ee54d3680a54c78fb09abda0469d4b10854d36872793d57a21b4da089b65de9854d3682343713979534da0728d651d406d36844e6c13979534da117cf6ee5e54d3681e423777501b4da0eaf5aee5e54d36812df48d739534da1c969fddd406d36844d0545979534da11775bb65e54d368))) (Lean.RArray.branch 4 (Lean.RArray.leaf 0x682400c296d34d884198e5ca5b4d36268a7b50296d34d8a292c140a5b4d362393ca471c033f9a08edf5b54854d3681339629725ab4da0915343d4854d368452599c496f497a03d5c12fc0d4d36819edfce6e1534da0eb10bab50d4d36845fa9ead43534da07a8cb054854d36846812bed43534da04503439c96ad368740e52ed43534da1149cbb6300b25e8449998bf03534da119eef63c0d4d368740bb22b03534da02ad0b32e96ad368113eb6b225ab4da04ac2ec8896ad36888ef6d7403534da04198e5d00d4d36868a7b50403534da2292c14100d4d368449763e8b9534da04803d5c9e54d36844e6bfcd101b4da0e4d068a2e54d368) (Lean.RArray.branch 5 (Lean.RArray.leaf 0x68542eabd6d34d8917ea7aaf5b4d362738a9eabd6d34d8841a192f65b4d3623b1d3fdad6d34d891a04afaf5b4d36268af4eabd6d34d89d0394baf5b4d3628ad92bebd6d34d89126662f65b4d362100d395996d34d8917e025365b4d3627387fde996d34d8919eef6365b4d362740bb22996d34d8a293ff7a65b4d36222765a0074d34d88e4f951f0134d3620f54ea8896d34d888f3030f57b4d3623a940c2696d34d88e4d0d3225b4d3623a95461ad6d34d89a094eadb5b4d3620f29779696d34d8917e23f6b5b4d3626826a736d6d34d89a14851db5b4d36268ad3476d6d34d8a294211db5b4d36239359b9696d34d883f7eb0ca5b4d362) (Lean.RArray.leaf 0x1139cc07cbb4d3623982ac6aeed34d88e584246bbb4d36239342f5aeed34d89a094d46e7b4d36211a752c2b4d34d89125dfa225b4d3620f2810c896d34d883f7943225b4d3623ac21fdad6d34d8889e3eb0ad34d3623940faf044d34d883f7ef5225b4d3623a96b29ad6d34d88ec72e5365b4d3628a3935e9ad9b4d883d5c12f65b4d36219edfce574d34d88eb10baaf5b4d362))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(64,0x7081d1909090807060807081c1b1a1a181918181714161515140f1013100f121108060d10080f060e0d0c0b080a080807080607060908070605040301020100), (64,0x1e0807080b060706080821150d082224101022230f0e080f08110d220814060e210d1d200d0c0d0c0d0807080b061d0a1f0a0a091e0808070b06070808070808), (64,0xf36292b3534332b1632162b2916311628302e2f2e2d2c292b1515271415152a29160f0f28131027101012260f1115151414121216141225211d0d081d1f0a09), (64,0x111414254c4b4a15292b49482b472b2946162843444544434215412a0f13104010123f141214253e3c3d3c393c3c3b3a1614100f11393938381527151415370f), (64,0x5c5949545b495a47475259464652574458445756555441414052534040525150504f4e4d152b3216162e292b1527151415290f0f2813102710122613100f0f12), (64,0x6c6b6c6b6a38691537680f361616280b08060d0b0d08080b0608086665640b080806666666670b08080666666564475e5e63635d62626160595f495e41475d52), (64,0x140f2b161629161628150f10123e3e70767676767a70737370743c3c74733c733c787978797877767675733c74743c733a72707171706f6f6e6d3c396d3c6d39), (64,0x8b867f8a89888180858781878080868580847e8382818080847e7e83828180807f7e7e7d7c475e5d5e5d59597b1515140f2b161529160f2810124c3e4c4c1515), (64,0x8d86a984a8a8a7a2a2a2a2a6a59e9e85a09f95a09e9f9e9d9ca4a49999a3a2a2a19e95a0a09f9e9d9c9b9a9a999898979695939695949392919291908f8e8d8c), (36,0xb2b186b086af89ae8d8dac86ab8a8daa898688a984ada5a5858d8dac86ab8a8aaa898988)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 5) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 5 data (by decide +kernel)

end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 3 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x227798ddf2534da0e4fe631ca94d36866bede11e1534da0284234c7e06d36860f67131f81b4da08fd34ef7c94d36812dfe51df2534da089516e47e06d36834cdef9519c5fd848ebfcc87e06d3681e14bb21f81b4da1856d6c87e06d36844a2e2872a534da089e3feafc94d368122dea872a534da0eaf34e9ca94d36812e151872a534da0728adac7e06d3687271e3bdf2534da117cd0e9ca94d368723009872a534da04809de54a94d368133d0e2514977aa0e503fe54a94d36889263619b0977aa07a844f30349422889263619a55fcfa226055868349422812b8ac312a534da0d5a43868349422866d0f4312a534da04d059e5465ab761) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x2343713979534da1139b04e5e54d36845f3dbb979534da0eaf5aee5e54d36844d0545979534da11775bb65e54d368724fa42739534da089e3eb10854d3682343445fb9534da0728d651d406d36844e6945fb9534da117cebb7ee54d36866ca1481e1534da07908dddd406d3683abd3edfb9534da04b7d235ce54d368725a7f77501b4da11313c43ee54d36845d20b8fb9534da1c96b6a5ce54d368226d977a61534da07293439be06d36812e639582a534da1c948603ee54d3687234f1582a534da1c9e4fdddc94d36822765a01e1534da08ec13907854d3680919df91f81b4da0e59a4d3e206d368120110c72a534da072e5fac7854d368) (Lean.RArray.leaf 0x12b0bb2225ab4da04cfce5c4a94d36868a7e2912a534da2292cca44a94d368449763e8b9534da1128b1cc9e54d3681200f57279534da1139aff34406d3683abd6a4d101b4da048b73cc9e54d36845f3285279534da08c00aa65e54d368396d0a9979534da0e4fdf5c9e54d3680f54cfe8b9534da117cbede2e54d36822f4c74fb9534da1120108d5406d36822554f4fb09abda0e4d068a2e54d368113f5395309abda08fd0b5fec26af6845dbd9c5501b4da04b78c714c26af68452599c496fbf9a0e5869d3ee54d368720c538fb09abda029531e3ec26af68226b2391e1534da078545907854d36811a752c421534da1858cf5a2e06d368))) (Lean.RArray.branch 4 (Lean.RArray.leaf 0x393f98c5bdd34d88ea50e6cef74d362680dc16fbdd34d884809de4ef74d3623940ff93bdd34d884ae2b0bef74d36268242e4fbdd34d884cfce5bef74d36268a7e28fbdd34d8a292cca3ef74d362393141280033f9a08edf5b54854d3682454d0f521534da07a8cb054854d3681140d0e725ab4da08eb1ce2d854d3680a2d9f8ba5ab4da19abaee2e96ad3681339629725ab4da1a29d34ee96ad368452599c496f497a048c012f0a94d36844a4fcbc2a534da09152906d854d36888d898cba5ab4da072ee639b854d3683ac42f60aa534da117ea7d82a94d36846812ca0aa534da1d0394e82a94d3680ab42ccba5ab4da044fadac896ad368) (Lean.RArray.branch 5 (Lean.RArray.leaf 0x120110c5bdd34d884add4316f74d3623a9546ce3dd34d89a094eda8f74d36245f8908e3dd34d88eb088238f74d3626852152a3dd34d8889b65de3d34d362393597a684d34d884ae2f516f74d3623a96b34e3dd34d89a09a9fa8f74d3623b1ce6dabdd34d8a28e58ddb526d362123004babdd34d891293f2eaf74d36212e63956bdd34d89a150bd7cf74d362134164babdd34d88ec750238f74d36268af4f5f3dd34d8872ee6395d34d3623ac42f5f3dd34d8917ea7d7cf74d362738a9f5f3dd34d891a04b27cf74d362740e539f3dd34d8a2b64b27cf74d36222765a0074d34d88e4f951f0134d362122dea85bdd34d888f30e72a174d362) (Lean.RArray.leaf 0x44e730d295d34d88e60b67e0574d362680e6f3b85d34d88e5b1b460574d362393f935815d34d89a094d73c174d36211a752c2b4d34d89128b8a16f74d3623a7e803abdd34d89a039d35af74d3623ac1c6dabdd34d8889e3eb0ad34d3623a7fecbabdd34d8917e0db6af74d362680fe156bdd34d89a146eddaf74d36273882b76bdd34d89a2b36ddaf74d3627371be96bdd34d8872e5fac1d34d362))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(64,0x180a0a03161716160315030315080301140101110f0e0f130b12110a030f0e10100f0e0c0d030c010b0a0a090803060307070303060301020105040302010000), (64,0x292827262525110e20111313240c0c212221211e231e1e1f1e151e1e221611131319191f2111110e201111131f1e0c0c1d1a101c1010191b0c0d1a100c190d12), (64,0x3d1e303c323c3c3b3a113b130c1a103a1019390c0d3829292727111f21373621351e1f341e3330313231302f112e131319192d19192c20100c0d2b292a292627), (64,0x4321231e1e1e16161f21110e201113131f131319191c2419421f21110e1120131f0c0c1d1a101c10191b1a100c0c190d0c0d41384038111f213f363e213e1e1f), (64,0x573f563b3e555452533f533e3e4b523d3d3c3c37512e35504d4f4c37464e374635354d4c34344b4a314931484737462e353444312d3144452e2d2d4411112123), (64,0x276861636361626267666564266362636261256011245f0c1e1e1d08035e0a08080303030103015e5d5c5e5e5d5c3e3e56565b56565a5a555559595258525252), (64,0x6969292929292927736d737373721111200c211e211f1e1e33111319192b2b716a6a6a69706f64646e6529296564296427686d686c686b6a6a69642965652964), (64,0x5655555655525251504c4c7511111111130c0c211e111f1e13211e111f1e0c1d1019414138384141411111130c211e1e1f1e1e110c10193838716a6a6a697471), (64,0x93938b8b92919190888f89898e88878d8c86868b8585848a8988878685868584838281807e7e797f7e797a797d7c7b7b7a7a7a797a79787776787877763e3e56), (64,0xaa81a6a9a4a8a891919096a7a6a6a58fa48f8f8fa4a38d93a2a2a2a18181a09b9f7f9f9e9d9d9c819b9a99989897919191909695888894898e8f89888e88878d), (56,0xb3b3b2b29b9bb0a6afabb1b09baf9dae81818181ac9b9b9f7f819e9d9b9c9f7f819e9d9b9c9a99ad9595959495948181aca69f7f7f9eaba6)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 6) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 6 data (by decide +kernel)

end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x1200f57279534da1139aff34406d36839341a28b9534da0eaf5a934406d36845f3285279534da08c00aa65e54d3682343713979534da0e5b42a65e54d36844804235501b4da1139b04e5e54d368393f7d7279534da117cf6ee5e54d368113f5395309abda1176f6715406d3683abd6bb979534da04b78c714c26af68452599c496fbf9a113415165e54d36845dd6ed979534da1149cbb6300cfe6823f4a630cb534da0401b94832d4d36845f3cc4e9f534da1c9c6d8c32d4d368234361ce9f534da089b0d3832d4d3681e424b16941b4da0eaf5713a7d4d36812df5c767d534da1c96a4c5a506d36845d228fe9f534da1c96bb8d9f54d368) (Lean.RArray.leaf 0x45f2baeee3ab4da08bd392fa7d4d3683961c4be9f534da1139ac73a7d4d368391d6cbee3ab4da044fdb39b06ad36844c50e7e9f534da089b66ebb2d4c8283940fae08b7c3d848d180a437d4d36809a504b3e3ab4da113a54a437d4d3682256d3aee21b20a0e9ffaa433df0f61680fdf2ccf7c3d848ff0dcb37d4d3680a5b394fe3ab4da1c9e51cb37d4d368244f655ee21b20a0ec7392c33df0f61467b6263e3ab4da1a2b365333df0f61740b56ffe3ab4da228e4d77e3df0f6144c728b39f534da06dc4e53e7d4d36872571d4f9f534da1120b42cf8ead3687212c54fe3ab4da228e6f1b33df0f61122dcf3279534da1125d8fa2e54d368)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x44e9528f72d34d888eb244f4cb4d3623a7fea8fb72b4d8917eaca3dcb4d362680fdf2bb72b4d88eb110a3dcb4d36223fc372b72d34d89a150dcadcb4d36273b8372b72d34d89c9e51cadcb4d3623b1ce4afb72b4d891a02e508cb4d3622457628f72d34d89a2b3652edcad3627410adde32d34d8a28e4d779dcad36244c728b232d34d886dc4e538cb4d36273b6146b72d34d891a04ff3dcb4d3627411346b72d34d8a28e6f1aedcad36222fd5198c033f9a0e4f291c700cfe683a072bb8c033f9a048bfb62c46ad36845fa9d35a3ab4da0eb10b4d68ead36812e62d5d81ab4da2270ca795d99c26889c49665d2f497a0268ba9fb8ead368) (Lean.RArray.branch 4 (Lean.RArray.leaf 0x45f80c1b32d34d888c5c197cbb4d36239342f5aeed34d88e586f207bb4d36223cd46319ed34d88e9cc7c2ccb4d3626825351b9ed34d89a14b090a7b4d3623982b21ceed34d88e6154b7cbb4d36239610ecceed34d8917e04734cb4d362226c34df5ed34d888bd392f4cb4d3623934350ceed34d888d0d8734cb4d3623961c4bd32d34d89139ac734cb4d36223ab24bd32d34d88e9cc92f4cb4d36245f9460f72d34d89a07f31bd7b4d36223f9a1cd32d34d88eb0b583dcb4d3626852caab72d34d89131439f4cb4d36246261fcf72d34d8889b68633bb4d362231872df2ed34d88e503eb7dccad3622346028f72d34d88e58ca407bb4d362) (Lean.RArray.leaf 0x3982ac6aeed34d89139cc07cbb4d3623983e65f2ed34d888d0f807cbb4d3623961091aeed34d8913141907bb4d362))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(64,0x2b2a29292827262524232221201b1f1f1e1d151c190e1b131a191817161315141310111211100f0e0d0c07040607060b01040a00090806070603050403020100), (64,0xb04040a090836463434453030443430432e2e42410740393f063e3b073d3c063b093a030404033901003833373635273433322431302f26302f25262e2d2c2b), (64,0x5e5d5c5b595a4e5958574e5653555453525151504f4e4d4c4b4a162121201b1f1519210e1b1a151849151448114707403c3f073d3c09063e3b073d3c063b093a), (64,0x74706f6e6b737271706f6e6d6c6b6a69686567654d61765f5f5c59595a5f59585656535370756674737271706f6e6d6c6b6a6968686766654d64636261604f5f), (23,0x848285847f836b8281807f7e7d7c7b7a6b79687870776e)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 9) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 9 data (by decide +kernel)

end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x45f3dbb979534da0eaf5aee5e54d36845f2fb78b9534da08bd31d3ee54d3682343445fb9534da0e5869d3ee54d36844804235501b4da1139a517ee54d36822554f4fb09abda0e4d068a2e54d36845f3aedfb9534da044fd4e54c26af6823f42d7fb09abda1176f6715406d3683abd3edfb9534da04b78c714c26af68452599c496fbf9a11313c43ee54d36845d20b8fb9534da1c8314e3ec26af681d91ea7bc6534da089de6377c94d36823f4d3bdf2534da04b7f9477c94d36845f3f9dbc6534da1c9c78ef7c94d36823438f5bc6534da04b7d71d9f54d3681e424b16941b4da0eaf6276f194d36845dd8cfbc6534da1c93edf19f54d368) (Lean.RArray.leaf 0x44e9534446534da08ff0df81194d36812e62d5d81ab4da1c9e51f81194d36889c329e5766709a2271259974bd25e8396d28bbc6534da1139b7d6f194d36844d0727bc6534da0765012c3194d36812280b4451ab4da1134a32c3194d368449d034451ab4da04b792c5b06ad3681e4a394cc6534da1c98a0533194d36823aff321f81b20a0d5ab9b42d9f0f6189c33039b09f09a2271272e834b25e8449763e8b9534da048b73cc9e54d36844a2c73279534da117cca149e54d3681200f57279534da1139aff34406d368393f7d7279534da0eaf5a934406d36844d0545979534da08d0dc4e5e54d368396d0a9979534da1139b04e5e54d368)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x24576342d9d34d888d0e3d69674d362396d28ba59d34d89139b7d69674d36245e2802f59d34d888fe73d69674d3623510d82f59d34d898a83332d674d36244d0727a59d34d8918971b3d674d3621d9404af59d34d89134a32bd674d36245e3ecaf59d34d88d44912bd674d36262a2394b59d34d887928e52d674d36273b5bb6b59d34d887a9592bd674d3624680e6cf59d34d898beb6dae78ad3627410db6b59d34d883d533fa2e54d36822f1ee4f0033f9a0e4c504a000cfe683a06fedf0033f9a0cf47c2ef194d368350be4fbc6534da08c0122ef194d368113f6ce6c1ab4da08d180d11194d368122fed8b11ab4da11293962c46ad368) (Lean.RArray.branch 4 (Lean.RArray.leaf 0x45f839a859d34d888c5c1c4a574d362393f935815d34d88e5b481fc574d36223cd46e505d34d88e9fa0c21674d362682535cf05d34d89a14b0bd8174d3623982dfaa15d34d8917e0fd69674d36233d1f0ba59d34d887647a9e9674d3621e482a7a59d34d8889de6372174d362230048ba59d34d88e4fe6428574d36223b688ba59d34d88e9fa22e9674d36245f946c2d9d34d89a07fe7f2174d3623ac2d6c2d9d34d89a14b2d7b674d36246262082d9d34d89ced8547b674d36223460342d9d34d88e6154e4a574d36245fab342d9d34d88eb110d0b674d36244e95342d9d34d888ff0df7b674d362685437ded9d34d89c9e51f7b674d362) (Lean.RArray.leaf 0xe60b67e0574d36244e730d295d34d88e60f9c4a574d3626851b5db85d34d888d0f834a574d362396c6d1815d34d891341a8fc574d362))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(64,0x272526252525242423222119201f101e121e1b0e1d171c1b1a19181716151413111211100f0e0d0c050502020b0801010a050a09010208000706050403020100), (64,0x20208070642413f42413f3f40403e3e3e3d3f3e3e3d3f3e3d3c3c3b3b3a370539380704020237010036353434333132313131302f2e2d2d2c2b2a2928272726), (64,0x504f4e4d4c4b4b202b2a2a29282725252523211f1e1b4a0e1d1c161a4916154811473805353833054605393807070b3937010845010a44430539380a43074309), (64,0x696a7271705e5d5c6f6e6d6c5a6b696a6968676766636365656262626463626160626463626160605f5f5f575e5d5c5b5a59565857564f55545350525050514f), (46,0x85858286857f84846d6d807c5b59838281807f7e7d7c7b7a6d796b785c5e775c765e755e5d5c6d6d745d576d736b)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 10) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 10 data (by decide +kernel)

end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x67a3a532f2a69b42343713979534da2273609cbca9a6d117cf6ee5e54d368757ad772f2a69b41d91cc5979534da1cb6854cbca9a6d113415165e54d3686a178db2f2a69b445dd6ed979534da22f97dbc5ca9a6d08bd31d3ee54d368468688bf72a69b43961a74fb9534da22627887dca9a6d1139a517ee54d36844aa9e9f61357b439341a28b9534da089fa9ca984d5ed117482e3ee54d368757a7dbf72a69b4720c538fb09abda22f9d76fdca9a6d029531e3ec26af6844ef31bbe4a69b423f4a630cb534da2270db2f2da9a6d04697c377c94d36889c3c7d704a69b423f4d3bdf2534da096ff28ef929a6d1c9c78ef7c94d368) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x727f26b02ba69b1396d207f15d34d8895ba59542e9a6c4786d2146174d362d04a6b9e0ba69b112e4d85185d34d8b429617b02e9a6c5139cc34a574d36244ef31b90ba69b111a5f0dc85d34d891361a6faf69a6c48f351b94174d36225bfca390ba69b123fa20a505d34d8b426ed9282e9a6c5ce112c94174d362730aa7252ba69b123ceb36505d34d8b38aa9b282e9a6c448b73cc9e54d3681ea99fd172a69b422f1ee4f0033f9a1c98a0940019fcd0e81bfb7c00cfe6844d869c196a69b444e9533eab1b4da11fe1bed558da6d1c9e51f6aac6d368892ec7d172a69b444a2c73279534da1c9fbeb93ca9a6d117cca149e54d368) (Lean.RArray.leaf 0x11a1c38f8ae9a6c5139b5c7c574d36267a3d0fe2ba69b123b6805185d34d8b150087dc2e9a6c48d0f834a574d3627305b3f02ba69b123cc39ca85d34d89cc1f3894ae9a6c48c5c1c4a574d362)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (61 * (i % 32))) % (2 ^ 61)
def encoded : List (Nat × Nat) := [(64,0x3a80f1f3a78c9d3a70e1b3668c9830586972c589902a4c910202458f284c911203c7091a2058c16205091010386020428108081030404000), (64,0x5a751a23a7961d407cc9c3864b1726ac8152424a0e24a8709522d4030610207081c3870204084089c38202080804c992a54a911a21c84e9e), (58,0x1c3871224c3910a3be8d19f3c7516243710a0b480fdf347af1dba72e1c366cddb3768d193364c5b366ad193364c582f5cb96ae)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 12) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 12 data (by decide +kernel)

end Prefix12

namespace Prefix17
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x3a731f0b32d34d89a039b3e8492d3621061f3f2eda55da224e96cde26957681061f3f2eda422a2270e24e726908a844e6c13979523fa1139ac73a7d48fe8122fed8ac32d2fa117ea74d554b4be889c329e5766d5da0268ba9fa54b4be8234361ce9f523fa1131439fa7d48fe845f2baee952d2fa089de398233a2f6109a2ea7e952bf4a1131439fa7d4412809a504b3952d2fa08d180a437d48fe844e95290df523fa08ed9f84343a2f61467b6263952bf4a1a039b3eb43a2f6123f9c4b0d0e8bd8517caebba54afd28467b6263952d2fa1a146ce6b43a2f617371302d90e8bd85131ca2ce7d48fe84482d0b3952d2fa1cdc6daeb43a2f61) (Lean.RArray.leaf 0x44e7301f2ed34d88e60ab1abbb4d3622343e01f2ed34d88e584246bbb4d36245f80c1b32d34d888c5c197cbb4d36239342f5aeed34d888ed9f840492d362))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(57,0x279668e59238a181f79975371d4dc6ce6995136115cc2cb59551349140f38d3022ca2412071851440c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 17) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 17 data (by decide +kernel)

end Prefix17

namespace Prefix18
def data : List Nat := [
  2481707756997400424, 1236027889142136104, 1236027889142156264, 1239795207639437288, 532833420235280360, 1239647266417184744, 2481706017291458408, 1236582668725603304, 1236582668725603304, 1241397904213839848, 1241397904213839848, 635430657867419624, 327631799205972968, 635430657867419624,
  1236027889142156264, 1241225306121211880, 635258059774791656, 327077019622525928, 1241225306121211880, 1241217022953820136, 2472091577550985064, 635258059774791656, 346422011958482792, 1241217022953820136, 1260460794516394850, 1036028566668890978, 635280452457124706, 1241247698803544930]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 18) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 18 data (by decide +kernel)

end Prefix18

namespace Prefix20
def data : List Nat := [
  1241397898194096104, 1240874716245561320, 1240874716245561320, 1241217022953820136, 1241217022953820136, 1241247698803544930]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 20) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 20 data (by decide +kernel)

end Prefix20

namespace Prefix24
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 24) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 24 data (by decide +kernel)

end Prefix24

namespace Prefix33
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 33) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 33 data (by decide +kernel)

end Prefix33

namespace Prefix34
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 34) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 34 data (by decide +kernel)

end Prefix34

namespace Prefix36
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 36) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 36 data (by decide +kernel)

end Prefix36

namespace Prefix40
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 40) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 40 data (by decide +kernel)

end Prefix40

namespace Prefix48
def data : List Nat := []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem checked : Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 48) :=
  E19TwelveZeroPlain42.checked_data 0 0 2 0 4 48 data (by decide +kernel)

end Prefix48

theorem checked : ∀ m ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48], Classical.choose (E19TwelveZeroPlain42.prefix_goal 0 0 2 0 4 m) := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Prefix3.checked
  · exact Prefix5.checked
  · exact Prefix6.checked
  · exact Prefix9.checked
  · exact Prefix10.checked
  · exact Prefix12.checked
  · exact Prefix17.checked
  · exact Prefix18.checked
  · exact Prefix20.checked
  · exact Prefix24.checked
  · exact Prefix33.checked
  · exact Prefix34.checked
  · exact Prefix36.checked
  · exact Prefix40.checked
  · exact Prefix48.checked

end E19TwelveZeroPlain42.Group00205

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2.H2 := by
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2.ofParts2
  · exact E19TwelveZeroPlain42.coverPart1 (E19TwelveZeroPlain42.Group10005.checked ) (E19TwelveZeroPlain42.Group00005.checked ) (E19TwelveZeroPlain42.Group00015.checked)
  · exact E19TwelveZeroPlain42.coverPart4 (E19TwelveZeroPlain42.Group00205.checked)
