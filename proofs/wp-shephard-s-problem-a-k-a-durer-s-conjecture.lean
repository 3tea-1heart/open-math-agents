import OMAStatements.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

-- Adapted and condensed from Robert D. Barish, Durer-Counterexample-Lean4,
-- https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4 (a7c6f17), Apache-2.0.
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture (E2 E3)
/- 
几何部分改编自 Barish 的固定轴反例。模板有 71 个顶点，其中 3 个在边界上。
将模板放在四面体的四个面上并沿竖直方向压缩。任一连通展开至少在一个模板上
仍连通，因而产生一片以边界为根的割边森林。几何估计给出两种充分的重叠判据。
下文对森林的子树做归纳，缩小可能的后代集合，再用位集归结排除所有剩余情形。
全部证书的算术检查在内核中进行。
-/
noncomputable section
namespace FlatDurer
def IsFace (S T: Finset E3): Prop :=
  T ⊆ S ∧ T.card = 3 ∧
    ∃ (n: E3) (c: ℝ),(∀ p ∈ T,inner ℝ n p = c) ∧ ∀ p ∈ S,p ∉ T → inner ℝ n p < c
open Classical in
def faces (S: Finset E3): Finset (Finset E3) :=
  S.powerset.filter (IsFace S)
def IsTriangulatedPolytope (S: Finset E3): Prop :=
  (∀ p ∈ S,p ∈ (convexHull ℝ (S: Set E3)).extremePoints ℝ) ∧
  (interior (convexHull ℝ (S: Set E3))).Nonempty ∧
  ∀ x ∈ frontier (convexHull ℝ (S: Set E3)),∃ T,IsFace S T ∧ x ∈ convexHull ℝ (T: Set E3)
def IsDevelopment (F: Finset (Finset E3)) (φ: Finset E3 → E3 → E2): Prop :=
  ∀ T ∈ F,∀ p ∈ T,∀ q ∈ T,dist (φ T p) (φ T q) = dist p q
def Hinged (φ: Finset E3 → E3 → E2) (T T' : Finset E3): Prop :=
  ∃ p q,p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ p ∈ T' ∧ q ∈ T' ∧ φ T p = φ T' p ∧ φ T q = φ T' q
def IsConnected (F: Finset (Finset E3)) (φ: Finset E3 → E3 → E2): Prop :=
  ∀ T ∈ F,∀ T' ∈ F,Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ Hinged φ A B) T T'
def tile (φ: Finset E3 → E3 → E2) (T: Finset E3): Set E2 :=
  convexHull ℝ (φ T '' (T: Set E3))
def Overlaps (F: Finset (Finset E3)) (φ: Finset E3 → E3 → E2): Prop :=
  ∃ T ∈ F,∃ T' ∈ F,T ≠ T' ∧ (interior (tile φ T) ∩ interior (tile φ T')).Nonempty
def IsNet (F: Finset (Finset E3)) (φ: Finset E3 → E3 → E2): Prop :=
  IsDevelopment F φ ∧ IsConnected F φ ∧ ¬ Overlaps F φ
def squeeze (u: E3) (s: ℝ) (x: E3): E3 :=
  x - ((1 - s) * inner ℝ u x) • u
open Classical in
def squeezed (S: Finset E3) (u: E3) (s: ℝ): Finset E3 :=
  S.image (squeeze u s)
def e₃: E3 := EuclideanSpace.single 2 1
end FlatDurer
namespace FlatDurer

-- 模板的整数坐标。平面和高度分别以二的不同次幂为单位。
def templateTable: List (ℤ × ℤ × ℤ) := [
  (0x0,0x0,0x0),
  (0x1000000000000000000000000000000000000000000,0x0,0x0),
  (0x0,0x1000000000000000000000000000000000000000000,0x0),
  (0x3834ecf1cc25d8041750f8b0b0cf0e23090c946802,0x70fbef6f8c91d29fc4dcd1aac579762ce5e025343b,0x100000000000000000000000000000000000000000000000000000000000000000000000000),
  (0x3834edc6b013e93aa3be50ea907772d57cbcb3ae7d,0x70fbeee7fd90cfdf7c5774cc87d9aed2874d3fe88c,0xfffffecfe491e75c579d73d111e461803b6292767274cbb64a936acb41eb1460fc7b831e0b),
  (0x3834edc83ee2429a3562a44d4d1221f90c7e9d11a6,0x70fbeee71c09edfef0c266e02eefa20b225f5bb9aa,0xfffffecde591e9bc8fff0d2f39403a8ebacc1abcb4c1c747e87a94f773db91785c1fae4d85),
  (0x3834edc83ee242996e5f5d257c8b8bfc1a8149a0c9,0x70fbeee71c09edff614d59d99e7ac1f88a8701a0e0,0xfffffecde591e9bd8eff0c011bae423f1ea47e500d74ae484ccb8d363e795ad0f9b5f22f95),
  (0x38049b846d623f83669d42993b2aa7092cf92fa170,0x70875bf82bd8b9d2039bf9e239ef84f8350ca573b5,0xfef7e9f7e16e14c8e9c1dd283dde47f5cd6542ccba998a470c08c175f4eb63e95aeb76bdb4),
  (0x3804c41b24eb242a392afc0dc63716ba1f914aa6af,0x70871b0b0a6c82f1bc6cb0f6092c69c346f3ac73cc,0xfef756dd9518990456658c5284c53cbf3bbd01e9a34747a222085c03c7ee393cdcb5a525f0),
  (0x3804980e4957dae66c59af9dc423d6726ec542d89e,0x708754df7ad0dc06bfed0dd63f4530926f819be4ab,0xfef7d9e3a8a547b3e0243cce0a8279746bae984c050f06bf9a13026738a3246bcac77ca49d),
  (0x3804a80e4957dae66c59af9dc423d6726ec542d89e,0x708754df7ad0dc06bfed0dd63f4530926f819be4ab,0xfef7d9e39c7ab005d67c6f3e8e432caadf94c35028887b27b6da5b58e6d2374756f27aa49d),
  (0x468fa949903d8c27fdf30d39685a82ed30d4520c81,0x77862fc8aed26fb8520e725eb71abcb9c1a9f7b5b8,0xd57dc43245041acc0babb3bb1adca432f1826d6ebc1a142f8238a2168e58644ba19d440000),
  (0x466c6d0bf0e0d45e113193d39ad2bf26120d14d636,0x77ca6538677e7b934ee9e604a09943e9b8fd869f3d,0xd512fd73dce76d2d3f8b377a65b5b43c03bcd359bebb5187dc797637eab9a8e178f3330000),
  (0x466c6d0ef46d8681c1107043e8c49c5345d2f3f18c,0x77ca652b16540badc286a49054235c7fd0076e9867,0xd512fd93dba1d688635cdc5c4d2a96d2946232cd21687384eb00060c36fb1e0ee3b9740000),
  (0x3834edd1ae0bca14781eb3a417d1330818266ba85f,0x70fbefe40fb41b32310c3cc42fe2c11c12e48b4297,0xfffffd4ae4790e57796567f32c87c42addd33702096e85361f52eef00caf0d6f69b2960000),
  (0x3834edb0b4e6ce9a75af8fd54808d5e13aacad2d1f,0x70fbf037f5dcf2a4f4b51316237ea3c15c9ab338a8,0xfffffcb4b655a3e159f813d3879f57af344456d206ed56ffe5134a45f64ea88ce6929a0000),
  (0x3834edb0b4e66118d9c8176c6516a629b9d37c1219,0x70fbf037f5dcb23153171306fab4b0e5153e601da2,0xfffffcb4b65709862ff8f59122a268a1c3b767f8414359ec4ed20d323638e2243e2d010000),
  (0x3834edd1e7732144eaf4b6052628f0d8381dc85f90,0x70fbefe429db7834973cfeb56dc84b1e02c81167ae,0xfffffd4a3a7aca83efc7fb427692def7742d134c8f2db6cbbaaaed9eb776451aebcc250000),
  (0x3834edd1e7732144b190f582e3a697a26767a99058,0x70fbefe429db78347d174442b542a54a7242cc08f4,0xfffffd4a3a7aca8499bb9e89b456d0f8a19549db7e76c8cb93f9bef90275b6079fcd5e0000),
  (0x380ef04d1db591370c231d8422d9ee393597ce6ce8,0x7174465bebb26a1ada2f5674c653b657a878661df6,0xff17b48484b47046460fcd997ca01d8061eb7eae036527c7b3541db18fcfa7cece66730000),
  (0x380edf59e669b3b6540d161416323eb35c0221a44f,0x7174864129c801cf7e217a89945637515058bd7624,0xff17334df154fa7e6460231b4b2dd5e9380ae135d85e2e5dea717e5283300b01046fde0000),
  (0x380eecc7f1e2ec6452e1a74014fe821fb53dd5a839,0x71744f54a09c30c5a0b6a55ad61fea92ab7ce3ac46,0xff17a472bcd81a92f8670aeff264636f556ec87a9320484cb64e55857a20886532ebad0000),
  (0x380ef130ec7785682ba4271f45d218a55d6ca8b57e,0x717446cd0398bbb2c7b22a7bbd45d60457487fc6e5,0xff17b1ca987de9c82e07b0aa9ce998c01116cfdf206864d9a523810b7a21afc914e8e90000),
  (0x3834edc83ee242996e5f5d25955f783021f8de5c57,0x70fbeee71c09edff614d59d9907073583054db54b4,0xfffffecde591e9bd8eff0c00fbde42649295ef374b8c7a83ae01f5e4ee66608ff5182753d2),
  (0x3834edc83ee242996e5f5d25955f9452deb736bc92,0x70fbeee71c09edff614d59d99070a519021ec9415b,0xfffffecde591e9bd8eff0c00fbdea973b9987c4075163154334e042e42f9b76259ad4300e2),
  (0x3834edc83ee242996e5f5d25955f864180580a8c73,0x70fbeee71c09edff614d59d990708c389939d24b09,0xfffffecde591e9bd8eff0c00fbde75ec261735bbe39ed45b49385acb894c474eccafbeb7f3),
  (0x3834edc870d507275ea6cc7f0806cf1cceb455de14,0x70fbeee6ffcaf2459a4ade59d43fd9a02498f2d1ec,0xfffffecda591ea0a159a9191d7de7f18c445e0939e1bc2e3a00f5bcc78710c7955ade31e4d),
  (0x3834edc870d507275b1eed07d008778aa1faf84d8c,0x70fbeee6ffcaf245940c85c817c681d95f8009b807,0xfffffecda591ea0a084893e9e69ae15e4e39e70f8c5b6c7cce3e2c2ae9b965cf5d0be954c7),
  (0x3834edc870d507275ce2dcc36c07a353b850a41158,0x70fbeee6ffcaf245972bb210f6032dbcc210755c70,0xfffffecda591ea0a0ef192bddf3cb03b8948dfd18abdfb2dfd3aa20a467f3f08f03ff74566),
  (0x3804948dffd6f65464cf533cc6243dc32cd522bce0,0x70874dd70582e460cadda9b539ab7b8a28731f40f7,0xfef7c9f42b070d399fe7fe0a0bd6b93172bc097b894069c25f1341697a0666f1c8afc6e125),
  (0x3804948dff9eb2ad794c8aca032d0ef6f7a82f1d5d,0x70874dd7059ee6ab11dd871f7a230281aa25739426,0xfef7c9f42b4652012341c804cb8f313652ffb008b184a15024a330632b5b6dbd708be1faeb),
  (0x3804948dffbad480ef0df0c10012811db0227dd295,0x70874dd70590e585ee5d9bf2a3793418ee9be1c886,0xfef7c9f42b26af9d6194eb085944ce7ec4e9e2972c108761baa1cbc1832ddc23d1c75a29e1),
  (0x3804980e4c18a8a31711f6cf75e51a269e40c4b5f5,0x708754df77339507930cc57c04badc1cef0f53b032,0xfef7d9e3a074e68b29784370649be17dc687fd3759dfd29ef0663282de61a9e59053b1dfb3),
  (0x3804980e4c18a8c001485a588652054b30ada18edc,0x708754df7733951d99792eb9c1115b06abf36173b2,0xfef7d9e3a074e6bd1145d484d8ae0900faba745acf365fd30fe857b8316d622f25298b4e2e),
  (0x3804980e4c18a8b18c2d28940191b1027e490d9283,0x708754df773395129642fa1ae9fed036f240c7eaf2,0xfef7d9e3a074e6a41d5f0bfaaeb936388ec73ba5f2680af49a6ee1e94e4784943d157752d7),
  (0x3804a80e4b18a8931711f6cf75e51a269e40c4b5f5,0x708754df77339507930cc57c04badc1cef0f53b032,0xfef7d9e3944a4f9fc9516a4126520644a3d215ba8cf04c743f99bc43adff9c2eefc9810715),
  (0x3804a80e4b18a8762cdb93466e7b6556aab7b0634f,0x708754df773394f98c9fdc3e31ef42016da55044b4,0xfef7d9e3944a4f80038625304e81a4479f8ad2cb2a0d78eb9f7a2e49b4e480259261dd131c),
  (0x3804a80e4b18a884a1f6c50aef0dc8510a3bebb642,0x708754df773395008fd650dd1d1b3c38778eaeebdd,0xfef7d9e3944a4f8fe66bc7b8be6ee88f12fcbaedc6c7e4f5c0a25282408dde74ebe3195f67),
  (0x3804b48dfed6f64464cf533cc6243dc32cd522bce0,0x70874dd70582e460cadda9b539ab7b8a28731f40f7,0xfef7c9f41edc764e3fc124dacd8cddf8500621febc511b3468f4d57edcdc142720eca1e125),
  (0x3804b48dff0f39eb50522dae5ff7ecb9a46efd288d,0x70874dd705e6e20683de30292dbe3329eda9983658,0xfef7c9f41fbefc5e30ee6294edb6f664587148bb06dbb26b9ea1168ed5fe84bbb3089c4336),
  (0x3804b48dfef31817da90ba332ea9df194ba5307ba1,0x70874dd705b4e333a75df0777d3dcd01a21ddef869,0xfef7c9f41f4db9563857cbb8ce2a010b00963faf33123b26261ea8b7793eadab099e45514c),
  (0x466c6d0ef46d7985308a054ba13a7a111d7fb69bc8,0x77ca652b16549c8b071d7bba92ca2914fce1048802,0xd512fd93dba04164ba13dea1a63babb939ff645c2f5502289e1b9c6dfbda0fdb4fefc20000),
  (0x466c6d0ef46de40e7f21d5eeb713f5f45d2431ed90,0x77ca652b1654b4a76df0d9efb598759fa0a7e9e229,0xd512fd93db9ec47b3d457abaef38e5707ecb12465e05d4bd112708f1848e29bdcfdd010000),
  (0x466c6d0ef46daec9d81c661263c6f2bf098c337d24,0x77ca652b1654a89939fec010552cdd987dd306483c,0xd512fd93db9f82effc823a26c9b012db3620092b56d81ebc443ab9a1c6b11b722b52330000),
  (0x466c68a82d9cba772344243887fd4063f18d557af6,0x77ca6dae700116131f6446cbf469df0b68a268f82a,0xd512f042abc9039643410aa8f2c4055ddebba42062bf7b457fd9ce3437fd6c8e2d394f0000),
  (0x466c64668101606a5b09d351fc1bbb27c7dd6f3051,0x77ca6b7b0cccdb58a6f8c0d2bc8bb4fb04b43a127f,0xd51301580dd924a6364563ffa1ec60eaafd86389f6eb0a69608bcf95daf9c7c14b34230000),
  (0x466c66875751419ce2b5e3b0b5f93edd1f1a42a819,0x77ca6c94be62b4e922353b3f7f68c8ec2c9550b0bd,0xd512f8cd5cd7c0d48b4667eb18461b82ded9c61d9af3c56c42ba823c905dc843e4f5f50000),
  (0x3834edb0b4e66118d9d2cbfcdfe1603c3b9e843116,0x70fbf037f5dcb231531bffd602f66c9145774ad1a1,0xfffffcb4b65709862fd96e1d0660182e7f9449ed5834d65d4a3509e65c89e5ca72cba80000),
  (0x3834edb0b4e66118d9d2d40b5414837f42e74496bb,0x70fbf037f5dcb231531bf225cf7ad4971fb58e5131,0xfffffcb4b65709862fd981ce4b81ed27aaebccac29c35715fd3a7e6f1cf89fc1e520cc0000),
  (0x3834edb0b4e66118d9d2d00419faf1ae0512c21eb8,0x70fbf037f5dcb231531bf8fde938a0621843b4ad05,0xfffffcb4b65709862fd977f5a8f1037de7aa48eb35e37f31cb80f0a3cdc0a69b6462020000),
  (0x3834eda9ae48ab023cf8f8ae29ef65933a83c809c1,0x70fbf049d65eab32977dab376c5409ccd5a2d2a60d,0xfffffc94b65772ef6524f1f1c75d9dbd8ba95406d04471616536f799986831190d91c20000),
  (0x3834eda99c68290b7754643929946a261a59fbe674,0x70fbf049cf580d7d62d29df6910f33fe606a95aa78,0xfffffc94e800314d633edfb6a7a8a3c6031a199ed193d428d42d7e24c7eae8e1ac9fd80000),
  (0x3834eda9a5586a06d96ed54117bf2506f4abe90541,0x70fbf049d2db5c57fc4dde4d74f9669a481a7af01a,0xfffffc94cf2bd21e679d19a86564bc8fde8d7f4faf354145933bb9834ee8df1a8da5910000),
  (0x3834edd1e7732144b190f582f1fea2177a4c45b38e,0x70fbefe429db78347d174442bbcbab433b82dd131b,0xfffffd4a3a7aca8499bb9e8989dc9049baa400ad399129c63f8deb061cf0626be422ff0000),
  (0x3834edd1e7732144b190f582f1febc3d34bef7b04a,0x70fbefe429db78347d174442bbcb71df7b00a8e8d9,0xfffffd4a3a7aca8499bb9e8989dcda98147c354a54f6a80af031dd4cc76dbdbd53ea680000),
  (0x3834edd1e7732144b190f582f1feaf2a57859eb1e5,0x70fbefe429db78347d174442bbcb8e915b41c2fdf7,0xfffffd4a3a7aca8499bb9e8989dcb570e7901afbdb94952278a57e99ae70bb88b1653f0000),
  (0x3834edd1eea07f0085f62af47b7dcdb19b650ebe0a,0x70fbefe42d209826bf92c00499346517e02c15e0fa,0xfffffd4a2539adf89f0046ad97ce6c860cc8e34af9ee482dee94018dbe16a1267514be0000),
  (0x3834edd1eea07f008524e2f7eb4792bf69324de9b6,0x70fbefe42d209826c15e17738d6806bccf38c6a961,0xfffffd4a2539adf89c75a2fe8ffc186b9671d05dd38e4432c4e7e6f205702241ad19d50000),
  (0x3834edd1eea07f00858d86f63362b03882439bbd42,0x70fbefe42d209826c0786bbc134e35ea57aec0b58f,0xfffffd4a2539adf89dbaf4d613e54278d1b541c07362f14033d336a8437b5280e1f2450000),
  (0x380ee94703166d49a94734b6cd43c2461129b5c075,0x7174583d5ba6e6b2e4f56188c103b5e1c6c3ecc03c,0xff1794814290eed5888640469a1a733d8ca339839b608d7a25c312f85ed574406eaa780000),
  (0x380ee94702cf2775c7f50128498d5c987c3e4087a2,0x7174583d5b8adf3e4173e823912766d44efe387885,0xff17948143588e94ee73837a8d9f271a8d310c3dc7a67d2b24c093326528056db57aa10000),
  (0x380ee94702f2ca5fb89e1cb1121941251b953bc931,0x7174583d5b98e2f89334a05dcd1bf0239c9fbf0408,0xff17948142f4beb53b7ce9e1644cb9904f8eeeee7c1901a3ff53bb3ffcacf45c58c4240000),
  (0x380eecc7f10c0bb0448299f79ea503a93514eb8097,0x71744f54a40af94f6512596ad8ac4f272a3901c5c8,0xff17a472b5c5cdead82e268c9c4c27f06a01cd04493e1246005a6a965a2b5faadf11910000),
  (0x380eecc7f10c0bcbbac5787bdd03c9e57971cb01ce,0x71744f54a40af9561c17aa96dc821aa0bd0cd2d9d2,0xff17a472b5c5cda818055635b4c291f6ea7a42045b3a6911f29eb36b55b43f6e758a610000),
  (0x380eecc7f10c0bbdffa40939beb5b1f1b8a19e60f7,0x71744f54a40af952c0950200d85906cdcfd4f0b662,0xff17a472b5c5cdc97819be612c8bd0af52dd5211bfb45e27e28971e07f1507c28a195c0000),
  (0x380ef130eb5a15066aba47b1a3a1e4a1c4aa907469,0x717446cd078ffe154afc0f911a5930a156665d383c,0xff17b1ca90961f5858ff845fc53da72abedf2fe940d7f97d900fbb8f2d90bcd0a913af0000),
  (0x380ef130eb5a14e6b0a92bafc44d714e3c458abc7d,0x717446cd078ffe0c5f7997607a3c5e4f88177a821a,0xff17b1ca90961fa86fb91f02db3026602874730defb4e4bcc725f87a7ec052a9c5fcfa0000),
  (0x380ef130eb5a14f68db1b9b0a5bad0afc47ff4aeb0,0x717446cd078ffe10d53ad378c339099f2fdf3b255b,0xff17b1ca90961f80645c51b17bd628aa8007f70d5f482a41e78473a34ab76b9ecb819c0000),
  (0x380ef218f7f90fa3a8416250031439c448ee2dc18c,0x7174472e22287665f1da9ccfe9d682cd9ebce44d50,0xff17af30f9a464934b045ed47e47a425abc3cb80b8c0dad7c1f50092a91c6aa18749e00000),
  (0x380ef218f7fc1897f587b91cc32a66b76f5615c052,0x7174472e2221360a598e7b53e4befb8ddd3a46b3f8,0xff17af30f9b10896bfe2c587d0d4da5fd7163336169ae956ab2eccbeec8011db496cd00000),
  (0x380ef218f7fa941dcee48d436c8e0f842b71c5b45f,0x7174472e2224d63825b48bdd59ae24266b1a48195c,0xff17af30f9aab695057393830a50adaf11941577ae344b1376f25a3123192ad90627a80000)
]
def templateBirth: List (ℕ × ℕ × ℕ) := [
  (0,1,2),(0,1,3),(1,3,4),(1,5,4),(0,1,4),(0,1,7),
  (0,8,7),(1,7,8),(1,2,3),(1,2,11),(2,11,12),(2,3,11),
  (2,3,14),(2,3,15),(3,11,14),(11,14,17),(2,14,11),(2,19,11),
  (2,19,20),(11,20,19),(4,6,5),(4,23,5),(4,23,24),(1,6,4),
  (1,26,4),(4,27,26),(0,9,7),(0,29,7),(7,30,29),(7,9,8),
  (7,32,8),(7,32,33),(7,8,10),(7,8,35),(7,36,35),(1,7,10),
  (1,7,38),(7,38,39),(11,12,13),(11,12,41),(11,42,41),(2,11,13),
  (2,11,44),(11,44,45),(3,15,16),(3,15,47),(3,48,47),(2,3,16),
  (2,3,50),(3,50,51),(14,17,18),(14,17,53),(14,54,53),(11,14,18),
  (11,14,56),(14,56,57),(2,19,21),(2,19,59),(19,59,60),(19,20,21),
  (19,20,62),(19,63,62),(19,22,20),(19,65,20),(19,65,66),(11,22,19),
  (11,68,19),(19,69,68)
]
def templateFaces: List (ℕ × ℕ × ℕ) := [
  (0,1,8),(0,3,2),(0,4,3),(0,7,4),(0,8,9),(0,9,29),
  (0,29,30),(0,30,7),(1,2,12),(1,3,5),(1,4,7),(1,5,6),
  (1,6,26),(1,7,39),(1,10,8),(1,11,3),(1,12,11),(1,26,27),
  (1,27,4),(1,38,10),(1,39,38),(2,3,51),(2,11,45),(2,13,12),
  (2,14,19),(2,15,14),(2,16,15),(2,19,60),(2,20,11),(2,21,20),
  (2,44,13),(2,45,44),(2,50,16),(2,51,50),(2,59,21),(2,60,59),
  (3,4,5),(3,11,17),(3,14,15),(3,15,48),(3,16,50),(3,17,14),
  (3,47,16),(3,48,49),(3,49,47),(3,50,52),(3,52,51),(4,6,23),
  (4,23,25),(4,24,5),(4,25,24),(4,26,6),(4,27,28),(4,28,26),
  (5,23,6),(5,24,23),(7,8,36),(7,9,32),(7,10,38),(7,29,9),
  (7,30,31),(7,31,29),(7,32,34),(7,33,8),(7,34,33),(7,35,10),
  (7,36,37),(7,37,35),(7,38,40),(7,40,39),(8,10,35),(8,32,9),
  (8,33,32),(8,35,36),(11,12,42),(11,13,44),(11,14,57),(11,18,17),
  (11,19,14),(11,20,22),(11,22,68),(11,41,13),(11,42,43),(11,43,41),
  (11,44,46),(11,46,45),(11,56,18),(11,57,56),(11,68,69),(11,69,19),
  (12,13,41),(12,41,42),(14,17,54),(14,18,56),(14,53,18),(14,54,55),
  (14,55,53),(14,56,58),(14,58,57),(15,16,47),(15,47,48),(17,18,53),
  (17,53,54),(19,20,63),(19,21,59),(19,22,65),(19,59,61),(19,61,60),
  (19,62,21),(19,63,64),(19,64,62),(19,65,67),(19,66,20),(19,67,66),
  (19,68,22),(19,69,70),(19,70,68),(20,21,62),(20,62,63),(20,65,22),
  (20,66,65),(23,24,25),(26,28,27),(29,31,30),(32,33,34),(35,37,36),
  (38,39,40),(41,43,42),(44,45,46),(47,49,48),(50,51,52),(53,55,54),
  (56,57,58),(59,60,61),(62,64,63),(65,66,67),(68,70,69)
]
def cellRow (k: ℕ) (r: ℤ × ℤ × ℤ): ℤ × ℤ × ℤ :=
  let n: ℤ := 0x1000000000000000000000000000000000000000000
  let m: ℤ := 0x1000000000000000000000000000000000000
  match k with
  | 0 => (r.1,r.2.1,-r.2.2)
  | 1 => (n - r.2.1,n - r.1,(n - r.1 - r.2.1) * m - r.2.2)
  | 2 => (n - r.1,r.2.1,r.2.1 * m + r.2.2)
  | _ => (r.2.1,n - r.1,r.2.1 * m + r.2.2)
def cellIndex (k t: ℕ): ℕ :=
  if 3 ≤ t then (if k = 0 then t else 72 + (k - 1) * 68 + (t - 3))
  else match k,t with
    | 0,t => t
    | 1,0 => 71
    | 1,t => t
    | 2,0 => 1
    | 2,1 => 0
    | 2,_ => 71
    | _,0 => 2
    | _,1 => 0
    | _,_ => 71
def expandTable: List (ℤ × ℤ × ℤ) :=
  templateTable.map (cellRow 0) ++ [cellRow 1 (0,0,0)] ++
    (templateTable.drop 3).map (cellRow 1) ++ (templateTable.drop 3).map (cellRow 2) ++
    (templateTable.drop 3).map (cellRow 3)
def expandFaces: List (ℕ × ℕ × ℕ) :=
  templateFaces.map (fun f => (cellIndex 0 f.1,cellIndex 0 f.2.2,cellIndex 0 f.2.1)) ++
    templateFaces.map (fun f => (cellIndex 1 f.1,cellIndex 1 f.2.1,cellIndex 1 f.2.2)) ++
    templateFaces.map (fun f => (cellIndex 2 f.1,cellIndex 2 f.2.2,cellIndex 2 f.2.1)) ++
    templateFaces.map (fun f => (cellIndex 3 f.1,cellIndex 3 f.2.1,cellIndex 3 f.2.2))
def solidTable := expandTable
def solidFaces := expandFaces
theorem solidFaces_eq_expand: solidFaces = expandFaces := by decide +kernel
theorem solidTable_length: solidTable.length = 276 := by decide +kernel
def rowPoint (r: ℤ × ℤ × ℤ): E3 :=
  !₂[(r.1: ℝ) / 2 ^ 168,(r.2.1: ℝ) / 2 ^ 168,(r.2.2: ℝ) / 2 ^ 312]
open Classical in
def solid: Finset E3 :=
  (solidTable.map rowPoint).toFinset
end FlatDurer
namespace FlatDurer
theorem all_of_blocks {α: Type} (p: α → Bool) (k: ℕ) :
    ∀ (n: ℕ) (l: List α),l.length ≤ n * k →
      (∀ i,i < n → ((l.drop (i * k)).take k).all p = true) → l.all p = true := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have: l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | succ n ih =>
    intro l hl h
    have h0 := h 0 (Nat.succ_pos n)
    simp only [Nat.zero_mul,List.drop_zero] at h0
    have hrest: (l.drop k).all p = true := by
      apply ih
      · simp only [List.length_drop]
        have: (n + 1) * k = n * k + k := Nat.succ_mul n k
        omega
      · intro i hi
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rw [List.drop_drop]
        have e: k + i * k = (i + 1) * k := by rw [Nat.succ_mul,Nat.add_comm]
        rw [e]; exact this
    have := List.take_append_drop k l
    rw [← this,List.all_append,h0,hrest]; rfl
def templateRow (i: ℕ): ℤ × ℤ × ℤ := templateTable.getD i (0,0,0)
def orient2 (a b c: ℤ × ℤ × ℤ): ℤ :=
  (b.1 - a.1) * (c.2.1 - a.2.1) - (b.2.1 - a.2.1) * (c.1 - a.1)
def sameTriangle (f g: ℕ × ℕ × ℕ): Bool :=
  f == g || f == (g.2.1,g.2.2,g.1) || f == (g.2.2,g.1,g.2.1)
def stackStep (fs: List (ℕ × ℕ × ℕ)) (t: ℕ) (g: ℕ × ℕ × ℕ): List (ℕ × ℕ × ℕ) :=
  fs.filter (fun f => !sameTriangle f g) ++ [(g.1,g.2.1,t),(g.2.1,g.2.2,t),(g.2.2,g.1,t)]
def stackFrom: List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | fs,_,[] => fs
  | fs,t,g :: gs => stackFrom (stackStep fs t g) (t + 1) gs
def stackValid: List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _,_,[] => true
  | fs,t,g :: gs =>
    fs.any (fun f => sameTriangle f g) &&
    decide (0 < orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t)) &&
    decide (0 < orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t)) &&
    decide (0 < orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t)) &&
    stackValid (stackStep fs t g) (t + 1) gs
theorem template_stacked :
    stackValid [(0,1,2)] 3 templateBirth = true ∧
    (stackFrom [(0,1,2)] 3 templateBirth).length = 137 ∧
    templateFaces.length = 137 ∧
    ((stackFrom [(0,1,2)] 3 templateBirth).all fun f => templateFaces.any (sameTriangle f)) = true := by
  decide +kernel
def solidRow (i: ℕ): ℤ × ℤ × ℤ := solidTable.getD i (0,0,0)
def allDistinct {α: Type} [BEq α]: List α → Bool
  | [] => true
  | a :: l => !l.contains a && allDistinct l
theorem solidTable_distinct: allDistinct solidTable = true := by decide +kernel
def below (nx ny nz off: ℤ) (d: ℤ × ℤ × ℤ): Bool :=
  decide (nx * d.1 + ny * d.2.1 + nz * d.2.2 < off)
def faceSupport (f: ℕ × ℕ × ℕ): Bool :=
  let a := solidRow f.1
  let b := solidRow f.2.1
  let c := solidRow f.2.2
  let nx := (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1)
  let ny := (b.2.2 - a.2.2) * (c.1 - a.1) - (b.1 - a.1) * (c.2.2 - a.2.2)
  let nz := (b.1 - a.1) * (c.2.1 - a.2.1) - (b.2.1 - a.2.1) * (c.1 - a.1)
  let off := nx * a.1 + ny * a.2.1 + nz * a.2.2
  solidTable.all fun d => d == a || d == b || d == c || below nx ny nz off d
theorem faceSupport_block0 :
    ((solidFaces.drop (0 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block1 :
    ((solidFaces.drop (1 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block2 :
    ((solidFaces.drop (2 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block3 :
    ((solidFaces.drop (3 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block4 :
    ((solidFaces.drop (4 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block5 :
    ((solidFaces.drop (5 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block6 :
    ((solidFaces.drop (6 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block7 :
    ((solidFaces.drop (7 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block8 :
    ((solidFaces.drop (8 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block9 :
    ((solidFaces.drop (9 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block10 :
    ((solidFaces.drop (10 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block11 :
    ((solidFaces.drop (11 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block12 :
    ((solidFaces.drop (12 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block13 :
    ((solidFaces.drop (13 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block14 :
    ((solidFaces.drop (14 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block15 :
    ((solidFaces.drop (15 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block16 :
    ((solidFaces.drop (16 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem faceSupport_block17 :
    ((solidFaces.drop (17 * 32)).take 32).all faceSupport = true := by decide +kernel
theorem solidFaces_support: solidFaces.all faceSupport = true := by
  apply all_of_blocks faceSupport 32 18 solidFaces (by decide +kernel)
  intro i hi
  match i,hi with
  | 0,_ => exact faceSupport_block0
  | 1,_ => exact faceSupport_block1
  | 2,_ => exact faceSupport_block2
  | 3,_ => exact faceSupport_block3
  | 4,_ => exact faceSupport_block4
  | 5,_ => exact faceSupport_block5
  | 6,_ => exact faceSupport_block6
  | 7,_ => exact faceSupport_block7
  | 8,_ => exact faceSupport_block8
  | 9,_ => exact faceSupport_block9
  | 10,_ => exact faceSupport_block10
  | 11,_ => exact faceSupport_block11
  | 12,_ => exact faceSupport_block12
  | 13,_ => exact faceSupport_block13
  | 14,_ => exact faceSupport_block14
  | 15,_ => exact faceSupport_block15
  | 16,_ => exact faceSupport_block16
  | 17,_ => exact faceSupport_block17
  | n + 18,h => omega
theorem rows_used :
    ((List.range 276).all fun i => solidFaces.any fun f => f.1 == i || f.2.1 == i || f.2.2 == i) = true ∧
    (solidFaces.all fun f => decide (f.1 < 276) && decide (f.2.1 < 276) && decide (f.2.2 < 276)) = true := by
  decide +kernel
end FlatDurer
namespace FlatDurer
def solidPoint (s: ℝ) (i: ℕ): E3 := squeeze e₃ s (rowPoint (solidRow i))
open Classical in
def faceSet (s: ℝ) (f: ℕ × ℕ × ℕ): Finset E3 :=
  {solidPoint s f.1,solidPoint s f.2.1,solidPoint s f.2.2}
open Classical in
def allFaces (s: ℝ): Finset (Finset E3) :=
  (solidFaces.map (faceSet s)).toFinset
open Classical in
def cellFaceSet (k: ℕ) (s: ℝ) (f: ℕ × ℕ × ℕ): Finset E3 :=
  {solidPoint s (cellIndex k f.1),solidPoint s (cellIndex k f.2.1),solidPoint s (cellIndex k f.2.2)}
open Classical in
def cellFaces (k: ℕ) (s: ℝ): Finset (Finset E3) :=
  (templateFaces.map (cellFaceSet k s)).toFinset
def tInterior (v: ℕ): Prop := 3 ≤ v ∧ v < 71
def tmem (u: ℕ) (f: ℕ × ℕ × ℕ): Prop := u = f.1 ∨ u = f.2.1 ∨ u = f.2.2
def tmemB (u: ℕ) (f: ℕ × ℕ × ℕ): Bool := u == f.1 || u == f.2.1 || u == f.2.2
theorem tmemB_iff (u: ℕ) (f: ℕ × ℕ × ℕ): tmemB u f = true ↔ tmem u f := by
  simp [tmemB,tmem,or_assoc]
def tEdgeB (u v: ℕ): Bool :=
  templateFaces.any fun f =>
    (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v) ||
    (f.1 == v && f.2.1 == u) || (f.2.1 == v && f.2.2 == u) || (f.2.2 == v && f.1 == u)
def tIntEdgeB (u v: ℕ): Bool := tEdgeB u v && !(decide (u < 3) && decide (v < 3))
def pstep (par: ℕ → ℕ) (z: ℕ): ℕ := if z < 3 then z else par z
def ancB (par: ℕ → ℕ) (x z: ℕ): Bool :=
  (List.range 72).any fun n => (pstep par)^[n] z == x
def IsRimForest (par: ℕ → ℕ): Prop :=
  (∀ v,tInterior v → tEdgeB v (par v) = true ∧ par v < 71) ∧
    ∃ ht: ℕ → ℕ,∀ v,tInterior v → ht (par v) < ht v
def IsParentEdge (par: ℕ → ℕ) (u v: ℕ): Prop :=
  (tInterior u ∧ par u = v) ∨ (tInterior v ∧ par v = u)
def FacesConnectedBy (T: ℕ → ℕ → Prop): Prop :=
  ∀ f ∈ templateFaces,∀ g ∈ templateFaces,
    Relation.ReflTransGen
      (fun a b => a ∈ templateFaces ∧ b ∈ templateFaces ∧
        ∃ u v,u ≠ v ∧ tmem u a ∧ tmem v a ∧ tmem u b ∧ tmem v b ∧ T u v) f g
def tP (t: ℕ): ℚ × ℚ :=
  (((templateRow t).1: ℚ) / 2 ^ 168,((templateRow t).2.1: ℚ) / 2 ^ 168)
def tZ (t: ℕ): ℚ := ((templateRow t).2.2: ℚ) / 2 ^ 296
def sub2 (a b: ℚ × ℚ): ℚ × ℚ := (a.1 - b.1,a.2 - b.2)
def dot2 (a b: ℚ × ℚ): ℚ := a.1 * b.1 + a.2 * b.2
def det2 (a b: ℚ × ℚ): ℚ := a.1 * b.2 - a.2 * b.1
def smul2 (c: ℚ) (a: ℚ × ℚ): ℚ × ℚ := (c * a.1,c * a.2)
def add2 (a b: ℚ × ℚ): ℚ × ℚ := (a.1 + b.1,a.2 + b.2)
def J2 (a: ℚ × ℚ): ℚ × ℚ := (-a.2,a.1)
def grad (f: ℕ × ℕ × ℕ): ℚ × ℚ :=
  let d1 := sub2 (tP f.2.1) (tP f.1)
  let d2 := sub2 (tP f.2.2) (tP f.1)
  let h1 := tZ f.2.1 - tZ f.1
  let h2 := tZ f.2.2 - tZ f.1
  let D := det2 d1 d2
  ((h1 * d2.2 - h2 * d1.2) / D,(h2 * d1.1 - h1 * d2.1) / D)
def leftFace (u v: ℕ): ℕ × ℕ × ℕ :=
  (templateFaces.find? fun f =>
    (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v)).getD (0,0,0)
def succIn (z: ℕ) (f: ℕ × ℕ × ℕ): ℕ :=
  if z = f.1 then f.2.1 else if z = f.2.1 then f.2.2 else f.1
def kappa (z: ℕ): ℚ :=
  (1 / 2) * ((templateFaces.filter fun f => tmemB z f).map fun f =>
    det2 (grad (leftFace (succIn z f) z)) (grad f)).sum
def edgeScore (par: ℕ → ℕ) (x: ℕ): ℚ :=
  (((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).map fun z =>
    kappa z * dot2 (sub2 (tP (par x)) (tP x)) (sub2 (tP x) (tP z))).sum
def hub: ℕ := 3
def hubSpokes: List ℕ := [0,4,5,1,11,17,14,15,48,49,47,16,50,52,51,2]
def hubArc: List ℕ := [4,5,1,11,17,14]
def subtreeMoment (par: ℕ → ℕ) (v: ℕ): ℚ × ℚ :=
  J2 ((((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).map fun z =>
    smul2 (kappa z) (sub2 (tP z) (tP hub))).foldr add2 (0,0))
def hubD (par: ℕ → ℕ): ℚ × ℚ :=
  if par hub ∈ hubArc then
    smul2 (-1) ((hubSpokes.filter fun v => !(hubArc.contains v) && par v == hub && decide (3 ≤ v)).map
      (subtreeMoment par) |>.foldr add2 (0,0))
  else
    (hubArc.filter fun v => par v == hub && decide (3 ≤ v)).map (subtreeMoment par) |>.foldr add2 (0,0)
def hubWitness (par: ℕ → ℕ): Prop :=
  ∃ a b c d: ℚ,0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    hubD par = add2 (add2 (smul2 a (sub2 (tP 0) (tP hub))) (smul2 b (sub2 (tP 4) (tP hub))))
      (add2 (smul2 (-c) (sub2 (tP 14) (tP hub))) (smul2 (-d) (sub2 (tP 15) (tP hub))))
def HingedCellEdge (k: ℕ) (s: ℝ) (φ: Finset E3 → E3 → E2) (u v: ℕ): Prop :=
  ∀ f ∈ templateFaces,∀ g ∈ templateFaces,f ≠ g → tmem u f → tmem v f → tmem u g → tmem v g →
    Hinged φ (cellFaceSet k s f) (cellFaceSet k s g)
end FlatDurer
namespace FlatDurer
open Classical
def mk3 (x y z: ℝ): E3 := !₂[x,y,z]
@[simp] theorem mk3_apply0 (x y z: ℝ): (mk3 x y z) 0 = x := by simp [mk3]
@[simp] theorem mk3_apply1 (x y z: ℝ): (mk3 x y z) 1 = y := by simp [mk3]
@[simp] theorem mk3_apply2 (x y z: ℝ): (mk3 x y z) 2 = z := by simp [mk3]
theorem inner_eq3 (u v: E3): inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring
theorem ext3 {u v: E3} (h0: u 0 = v 0) (h1: u 1 = v 1) (h2: u 2 = v 2): u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
theorem inner_e₃ (x: E3): inner ℝ e₃ x = x 2 := by
  simp [e₃,EuclideanSpace.inner_single_left]
theorem squeeze_apply (s: ℝ) (x: E3) :
    squeeze e₃ s x = mk3 (x 0) (x 1) (s * x 2) := by
  rw [squeeze,inner_e₃]
  apply ext3 <;> simp [e₃]
  ring
def sqp (s: ℝ) (d: ℤ × ℤ × ℤ): E3 := squeeze e₃ s (rowPoint d)
theorem rowPoint_eq (d: ℤ × ℤ × ℤ) :
    rowPoint d = mk3 ((d.1: ℝ) / 2 ^ 168) ((d.2.1: ℝ) / 2 ^ 168) ((d.2.2: ℝ) / 2 ^ 312) := by
  unfold rowPoint mk3; rfl
theorem sqp_eq (s: ℝ) (d: ℤ × ℤ × ℤ) :
    sqp s d = mk3 ((d.1: ℝ) / 2 ^ 168) ((d.2.1: ℝ) / 2 ^ 168) (s * ((d.2.2: ℝ) / 2 ^ 312)) := by
  simp [sqp,squeeze_apply,rowPoint_eq]
theorem solidPoint_eq_sqp (s: ℝ) (i: ℕ): solidPoint s i = sqp s (solidRow i) := by
  unfold solidPoint sqp; rfl
@[simp] theorem sqp_apply0 (s: ℝ) (d: ℤ × ℤ × ℤ): sqp s d 0 = (d.1: ℝ) / 2 ^ 168 := by
  simp [sqp_eq]
@[simp] theorem sqp_apply1 (s: ℝ) (d: ℤ × ℤ × ℤ): sqp s d 1 = (d.2.1: ℝ) / 2 ^ 168 := by
  simp [sqp_eq]
@[simp] theorem sqp_apply2 (s: ℝ) (d: ℤ × ℤ × ℤ): sqp s d 2 = s * ((d.2.2: ℝ) / 2 ^ 312) := by
  simp [sqp_eq]
theorem sqp_injective {s: ℝ} (hs: s ≠ 0): Function.Injective (sqp s) := by
  intro d d' h
  have h0 := congrArg (fun v: E3 => v 0) h
  have h1 := congrArg (fun v: E3 => v 1) h
  have h2 := congrArg (fun v: E3 => v 2) h
  simp only [sqp_apply0,sqp_apply1,sqp_apply2] at h0 h1 h2
  have e0: (d.1: ℝ) = d'.1 := by
    have := h0; field_simp at this; exact this
  have e1: (d.2.1: ℝ) = d'.2.1 := by
    have := h1; field_simp at this; exact this
  have e2: (d.2.2: ℝ) = d'.2.2 := by
    have := mul_left_cancel₀ hs h2
    field_simp at this; exact this
  have := Int.cast_injective (α := ℝ) e0
  have := Int.cast_injective (α := ℝ) e1
  have := Int.cast_injective (α := ℝ) e2
  ext <;> assumption
def realN (s: ℝ) (a b c: ℤ): E3 :=
  mk3 ((a: ℝ) * 2 ^ 168) ((b: ℝ) * 2 ^ 168) ((c: ℝ) * 2 ^ 312 / s)
theorem inner_realN_sqp {s: ℝ} (hs: s ≠ 0) (a b c: ℤ) (d: ℤ × ℤ × ℤ) :
    inner ℝ (realN s a b c) (sqp s d) = ((a * d.1 + b * d.2.1 + c * d.2.2: ℤ): ℝ) := by
  rw [inner_eq3]
  simp only [realN,mk3_apply0,mk3_apply1,mk3_apply2,sqp_apply0,sqp_apply1,sqp_apply2]
  push_cast
  field_simp
theorem allDistinct_nodup {α: Type} [BEq α] [LawfulBEq α] :
    ∀ l: List α,allDistinct l = true → l.Nodup
  | [] => fun _ => List.nodup_nil
  | a :: l => by
    intro h
    simp only [allDistinct,Bool.and_eq_true,Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨?_,allDistinct_nodup l h.2⟩
    intro ha
    have: l.contains a = true := List.contains_iff_mem.2 ha
    rw [this] at h
    exact absurd h.1 (by decide)
theorem solidTable_nodup: solidTable.Nodup := allDistinct_nodup _ solidTable_distinct
theorem solidRow_eq_getElem {i: ℕ} (hi: i < solidTable.length) :
    solidRow i = solidTable[i] := by
  simp [solidRow,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
theorem solidRow_mem {i: ℕ} (hi: i < 276): solidRow i ∈ solidTable := by
  have hi' : i < solidTable.length := by rw [solidTable_length]; exact hi
  rw [solidRow_eq_getElem hi']
  exact List.getElem_mem hi'
theorem solidRow_inj {i j: ℕ} (hi: i < 276) (hj: j < 276) (h: solidRow i = solidRow j) :
    i = j := by
  have hi' : i < solidTable.length := by rw [solidTable_length]; exact hi
  have hj' : j < solidTable.length := by rw [solidTable_length]; exact hj
  rw [solidRow_eq_getElem hi',solidRow_eq_getElem hj'] at h
  exact (solidTable_nodup.getElem_inj_iff).1 h
theorem range_map_solidRow: (List.range 276).map solidRow = solidTable := by
  apply List.ext_getElem
  · simp [solidTable_length]
  · intro n h1 h2
    simp only [List.getElem_map,List.getElem_range]
    exact solidRow_eq_getElem h2
theorem mem_solidTable_iff (d: ℤ × ℤ × ℤ): d ∈ solidTable ↔ ∃ i < 276,solidRow i = d := by
  rw [← range_map_solidRow]
  simp
theorem geom_solidPoint_injOn {s: ℝ} (hs: 0 < s) {i j: ℕ} (hi: i < 276) (hj: j < 276)
    (h: solidPoint s i = solidPoint s j): i = j :=
  solidRow_inj hi hj (sqp_injective hs.ne' h)
theorem squeezed_solid_eq_image (s: ℝ) :
    squeezed solid e₃ s = (solidTable.map (sqp s)).toFinset := by
  unfold squeezed solid
  ext p
  simp [sqp]
theorem geom_squeezed_solid_eq (s: ℝ) :
    squeezed solid e₃ s = ((List.range 276).map (solidPoint s)).toFinset := by
  rw [squeezed_solid_eq_image,← range_map_solidRow,List.map_map]
  rfl
theorem mem_squeezed_iff {s: ℝ} (p: E3) :
    p ∈ squeezed solid e₃ s ↔ ∃ d ∈ solidTable,sqp s d = p := by
  rw [squeezed_solid_eq_image]
  simp
theorem solidPoint_mem {s: ℝ} {i: ℕ} (hi: i < 276): solidPoint s i ∈ squeezed solid e₃ s :=
  (mem_squeezed_iff _).2 ⟨_,solidRow_mem hi,rfl⟩
def cellEntry (k: ℕ) (f: ℕ × ℕ × ℕ): ℕ × ℕ × ℕ :=
  if k = 0 ∨ k = 2 then (cellIndex k f.1,cellIndex k f.2.2,cellIndex k f.2.1)
  else (cellIndex k f.1,cellIndex k f.2.1,cellIndex k f.2.2)
theorem faceSet_cellEntry (k: ℕ) (s: ℝ) (f: ℕ × ℕ × ℕ) :
    faceSet s (cellEntry k f) = cellFaceSet k s f := by
  unfold cellEntry
  split_ifs
  · ext p; simp only [faceSet,cellFaceSet,Finset.mem_insert,Finset.mem_singleton]; tauto
  · rfl
theorem expandFaces_eq :
    expandFaces = templateFaces.map (cellEntry 0) ++ templateFaces.map (cellEntry 1) ++
      templateFaces.map (cellEntry 2) ++ templateFaces.map (cellEntry 3) := by
  unfold expandFaces cellEntry
  simp
theorem mem_solidFaces_iff (F: ℕ × ℕ × ℕ) :
    F ∈ solidFaces ↔ ∃ k < 4,∃ f ∈ templateFaces,cellEntry k f = F := by
  rw [solidFaces_eq_expand,expandFaces_eq]
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro (((⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩) | ⟨f,hf,rfl⟩) | ⟨f,hf,rfl⟩)
    · exact ⟨0,by norm_num,f,hf,rfl⟩
    · exact ⟨1,by norm_num,f,hf,rfl⟩
    · exact ⟨2,by norm_num,f,hf,rfl⟩
    · exact ⟨3,by norm_num,f,hf,rfl⟩
  · rintro ⟨k,hk,f,hf,rfl⟩
    interval_cases k
    · exact Or.inl (Or.inl (Or.inl ⟨f,hf,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨f,hf,rfl⟩))
    · exact Or.inl (Or.inr ⟨f,hf,rfl⟩)
    · exact Or.inr ⟨f,hf,rfl⟩
end FlatDurer
namespace FlatDurer
def nX (F: ℕ × ℕ × ℕ): ℤ :=
  ((solidRow F.2.1).2.1 - (solidRow F.1).2.1) * ((solidRow F.2.2).2.2 - (solidRow F.1).2.2) -
    ((solidRow F.2.1).2.2 - (solidRow F.1).2.2) * ((solidRow F.2.2).2.1 - (solidRow F.1).2.1)
def nY (F: ℕ × ℕ × ℕ): ℤ :=
  ((solidRow F.2.1).2.2 - (solidRow F.1).2.2) * ((solidRow F.2.2).1 - (solidRow F.1).1) -
    ((solidRow F.2.1).1 - (solidRow F.1).1) * ((solidRow F.2.2).2.2 - (solidRow F.1).2.2)
def nZ (F: ℕ × ℕ × ℕ): ℤ :=
  ((solidRow F.2.1).1 - (solidRow F.1).1) * ((solidRow F.2.2).2.1 - (solidRow F.1).2.1) -
    ((solidRow F.2.1).2.1 - (solidRow F.1).2.1) * ((solidRow F.2.2).1 - (solidRow F.1).1)
def nOff (F: ℕ × ℕ × ℕ): ℤ :=
  nX F * (solidRow F.1).1 + nY F * (solidRow F.1).2.1 + nZ F * (solidRow F.1).2.2
def vals (F: ℕ × ℕ × ℕ): List (ℤ × ℤ × ℤ) := [solidRow F.1,solidRow F.2.1,solidRow F.2.2]
theorem faceSupport_eq (F: ℕ × ℕ × ℕ) :
    faceSupport F = solidTable.all fun d => d == solidRow F.1 || d == solidRow F.2.1 ||
      d == solidRow F.2.2 || below (nX F) (nY F) (nZ F) (nOff F) d := by
  unfold faceSupport; rfl
theorem faces_distinct :
    (solidFaces.all fun F => solidRow F.1 != solidRow F.2.1 && solidRow F.2.1 != solidRow F.2.2 &&
      solidRow F.1 != solidRow F.2.2) = true := by decide +kernel
theorem cell_nz :
    (templateFaces.all fun f => decide (nZ (cellEntry 0 f) < 0)) = true ∧
    (templateFaces.all fun f => decide (nZ (cellEntry 1 f) < 0)) = true ∧
    (templateFaces.all fun f => decide (0 < nZ (cellEntry 2 f))) = true ∧
    (templateFaces.all fun f => decide (0 < nZ (cellEntry 3 f))) = true := by decide +kernel
theorem cellRow_check :
    ((List.range 4).all fun k => (List.range 71).all fun t =>
      solidRow (cellIndex k t) == cellRow k (templateRow t)) = true := by decide +kernel
theorem templateFaces_lt :
    (templateFaces.all fun f => decide (f.1 < 71) && decide (f.2.1 < 71) && decide (f.2.2 < 71)) = true := by
  decide +kernel
theorem template_corners :
    templateRow 0 = (0,0,0) ∧ templateRow 1 = (2 ^ 168,0,0) ∧ templateRow 2 = (0,2 ^ 168,0) := by
  decide +kernel
theorem square_check :
    (solidTable.all fun d => decide (0 ≤ d.1) && decide (d.1 ≤ 2 ^ 168) && decide (0 ≤ d.2.1) &&
      decide (d.2.1 ≤ 2 ^ 168) &&
      (d.1 != 0 || d == solidRow 0 || d == solidRow 2) &&
      (d.1 != 2 ^ 168 || d == solidRow 1 || d == solidRow 71) &&
      (d.2.1 != 0 || d == solidRow 0 || d == solidRow 1) &&
      (d.2.1 != 2 ^ 168 || d == solidRow 2 || d == solidRow 71)) = true := by decide +kernel
theorem side_faces :
    (0,2,3) ∈ solidFaces ∧ (71,1,77) ∈ solidFaces ∧ (0,8,1) ∈ solidFaces ∧
      (71,72,2) ∈ solidFaces ∧ (1,12,2) ∈ solidFaces := by decide +kernel
theorem interior_check :
    (solidFaces.all fun F => below (nX F) (nY F) (nZ F) (nOff F) (2 ^ 167,2 ^ 167,2 ^ 310)) = true := by
  decide +kernel
def vertexCert0: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((0,8,1),(0,2,3),(0,2,3)),
  ((0,8,1),(1,12,2),(1,12,2)),
  ((0,2,3),(1,12,2),(1,12,2)),
  ((0,2,3),(1,5,3),(1,5,3)),
  ((0,3,4),(1,7,4),(1,7,4)),
  ((1,5,3),(4,5,24),(4,5,24)),
  ((1,6,5),(4,23,6),(4,23,6)),
  ((0,4,7),(1,39,7),(1,39,7)),
  ((0,8,1),(7,36,8),(7,36,8)),
  ((0,9,8),(7,32,9),(7,32,9)),
  ((1,8,10),(7,38,10),(7,38,10)),
  ((1,3,11),(2,45,11),(2,45,11)),
  ((1,12,2),(11,42,12),(11,42,12)),
  ((2,12,13),(11,44,13),(11,44,13)),
  ((2,19,14),(3,15,14),(3,15,14)),
  ((2,14,15),(3,48,15),(3,48,15)),
  ((2,15,16),(3,50,16),(3,50,16)),
  ((3,17,11),(14,54,17),(14,54,17)),
  ((11,17,18),(14,56,18),(14,56,18)),
  ((2,19,14),(11,19,69),(11,19,69)),
  ((2,11,20),(19,63,20),(19,63,20)),
  ((2,20,21),(19,59,21),(19,59,21)),
  ((11,22,20),(19,65,22),(19,65,22))
]
def vertexCert1: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((4,23,6),(5,23,24),(5,23,24)),
  ((4,5,24),(23,25,24),(23,25,24)),
  ((4,25,23),(4,24,25),(23,25,24)),
  ((1,26,6),(4,26,28),(4,26,28)),
  ((1,27,26),(4,28,27),(4,28,27)),
  ((4,28,27),(4,26,28),(26,27,28)),
  ((0,29,9),(7,29,31),(7,29,31)),
  ((0,30,29),(7,31,30),(7,31,30)),
  ((7,31,30),(7,29,31),(29,30,31)),
  ((7,32,9),(8,32,33),(8,32,33)),
  ((7,8,33),(32,34,33),(32,34,33)),
  ((7,34,32),(7,33,34),(32,34,33)),
  ((7,10,35),(8,36,35),(8,36,35)),
  ((7,36,8),(35,36,37),(35,36,37)),
  ((7,37,36),(7,35,37),(35,36,37)),
  ((1,10,38),(7,40,38),(7,40,38)),
  ((1,39,7),(38,40,39),(38,40,39)),
  ((7,40,38),(7,39,40),(38,40,39)),
  ((11,13,41),(12,42,41),(12,42,41)),
  ((11,42,12),(41,42,43),(41,42,43)),
  ((11,43,42),(11,41,43),(41,42,43)),
  ((2,13,44),(11,46,44),(11,46,44)),
  ((2,45,11),(44,46,45),(44,46,45))
]
def vertexCert2: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((11,46,44),(11,45,46),(44,46,45)),
  ((3,16,47),(15,48,47),(15,48,47)),
  ((3,48,15),(47,48,49),(47,48,49)),
  ((3,49,48),(3,47,49),(47,48,49)),
  ((2,16,50),(3,52,50),(3,52,50)),
  ((2,51,3),(50,52,51),(50,52,51)),
  ((3,52,50),(3,51,52),(50,52,51)),
  ((14,18,53),(17,54,53),(17,54,53)),
  ((14,54,17),(53,54,55),(53,54,55)),
  ((14,55,54),(14,53,55),(53,54,55)),
  ((11,18,56),(14,58,56),(14,58,56)),
  ((11,57,14),(56,58,57),(56,58,57)),
  ((14,58,56),(14,57,58),(56,58,57)),
  ((2,21,59),(19,61,59),(19,61,59)),
  ((2,60,19),(59,61,60),(59,61,60)),
  ((19,61,59),(19,60,61),(59,61,60)),
  ((19,21,62),(20,63,62),(20,63,62)),
  ((19,63,20),(62,63,64),(62,63,64)),
  ((19,64,63),(19,62,64),(62,63,64)),
  ((19,65,22),(20,65,66),(20,65,66)),
  ((19,20,66),(65,67,66),(65,67,66)),
  ((19,67,65),(19,66,67),(65,67,66)),
  ((11,68,22),(19,68,70),(19,68,70))
]
def vertexCert3: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((11,69,68),(19,70,69),(19,70,69)),
  ((19,70,69),(19,68,70),(68,69,70)),
  ((71,1,77),(71,72,2),(71,72,2)),
  ((71,72,2),(1,72,74),(1,72,74)),
  ((71,73,72),(1,73,76),(1,73,76)),
  ((1,72,74),(73,93,74),(73,93,74)),
  ((1,74,75),(73,75,92),(73,75,92)),
  ((71,76,73),(1,76,108),(1,76,108)),
  ((71,1,77),(76,77,105),(76,77,105)),
  ((71,77,78),(76,78,101),(76,78,101)),
  ((1,79,77),(76,79,107),(76,79,107)),
  ((1,80,72),(2,80,114),(2,80,114)),
  ((1,2,81),(80,81,111),(80,81,111)),
  ((2,82,81),(80,82,113),(80,82,113)),
  ((2,83,88),(72,83,84),(72,83,84)),
  ((2,84,83),(72,84,117),(72,84,117)),
  ((2,85,84),(72,85,119),(72,85,119)),
  ((72,80,86),(83,86,123),(83,86,123)),
  ((80,87,86),(83,87,125),(83,87,125)),
  ((2,83,88),(80,138,88),(80,138,88)),
  ((2,89,80),(88,89,132),(88,89,132)),
  ((2,90,89),(88,90,128),(88,90,128)),
  ((80,89,91),(88,91,134),(88,91,134))
]
def vertexCert4: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((73,75,92),(74,93,92),(74,93,92)),
  ((73,93,74),(92,93,94),(92,93,94)),
  ((73,92,94),(73,94,93),(92,93,94)),
  ((1,75,95),(73,97,95),(73,97,95)),
  ((1,95,96),(73,96,97),(73,96,97)),
  ((73,96,97),(73,97,95),(95,97,96)),
  ((71,78,98),(76,100,98),(76,100,98)),
  ((71,98,99),(76,99,100),(76,99,100)),
  ((76,99,100),(76,100,98),(98,100,99)),
  ((76,78,101),(77,102,101),(77,102,101)),
  ((76,102,77),(101,102,103),(101,102,103)),
  ((76,101,103),(76,103,102),(101,102,103)),
  ((76,104,79),(77,104,105),(77,104,105)),
  ((76,77,105),(104,106,105),(104,106,105)),
  ((76,105,106),(76,106,104),(104,106,105)),
  ((1,107,79),(76,107,109),(76,107,109)),
  ((1,76,108),(107,108,109),(107,108,109)),
  ((76,107,109),(76,109,108),(107,108,109)),
  ((80,110,82),(81,110,111),(81,110,111)),
  ((80,81,111),(110,112,111),(110,112,111)),
  ((80,111,112),(80,112,110),(110,112,111)),
  ((2,113,82),(80,113,115),(80,113,115)),
  ((2,80,114),(113,114,115),(113,114,115))
]
def vertexCert5: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((80,113,115),(80,115,114),(113,114,115)),
  ((72,116,85),(84,116,117),(84,116,117)),
  ((72,84,117),(116,118,117),(116,118,117)),
  ((72,117,118),(72,118,116),(116,118,117)),
  ((2,119,85),(72,119,121),(72,119,121)),
  ((2,72,120),(119,120,121),(119,120,121)),
  ((72,119,121),(72,121,120),(119,120,121)),
  ((83,122,87),(86,122,123),(86,122,123)),
  ((83,86,123),(122,124,123),(122,124,123)),
  ((83,123,124),(83,124,122),(122,124,123)),
  ((80,125,87),(83,125,127),(83,125,127)),
  ((80,83,126),(125,126,127),(125,126,127)),
  ((83,125,127),(83,127,126),(125,126,127)),
  ((2,128,90),(88,128,130),(88,128,130)),
  ((2,88,129),(128,129,130),(128,129,130)),
  ((88,128,130),(88,130,129),(128,129,130)),
  ((88,131,90),(89,131,132),(89,131,132)),
  ((88,89,132),(131,133,132),(131,133,132)),
  ((88,132,133),(88,133,131),(131,133,132)),
  ((88,91,134),(89,135,134),(89,135,134)),
  ((88,135,89),(134,135,136),(134,135,136)),
  ((88,134,136),(88,136,135),(134,135,136)),
  ((80,91,137),(88,139,137),(88,139,137))
]
def vertexCert6: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((80,137,138),(88,138,139),(88,138,139)),
  ((88,138,139),(88,139,137),(137,139,138)),
  ((1,71,140),(0,142,140),(0,142,140)),
  ((1,140,141),(0,144,141),(0,144,141)),
  ((0,142,140),(141,142,161),(141,142,161)),
  ((0,143,142),(141,160,143),(141,160,143)),
  ((1,141,144),(0,176,144),(0,176,144)),
  ((1,145,0),(144,173,145),(144,173,145)),
  ((1,146,145),(144,169,146),(144,169,146)),
  ((0,145,147),(144,175,147),(144,175,147)),
  ((0,140,148),(71,182,148),(71,182,148)),
  ((0,149,71),(148,179,149),(148,179,149)),
  ((71,149,150),(148,181,150),(148,181,150)),
  ((71,156,151),(140,152,151),(140,152,151)),
  ((71,151,152),(140,185,152),(140,185,152)),
  ((71,152,153),(140,187,153),(140,187,153)),
  ((140,154,148),(151,191,154),(151,191,154)),
  ((148,154,155),(151,193,155),(151,193,155)),
  ((71,156,151),(148,156,206),(148,156,206)),
  ((71,148,157),(156,200,157),(156,200,157)),
  ((71,157,158),(156,196,158),(156,196,158)),
  ((148,159,157),(156,202,159),(156,202,159)),
  ((141,160,143),(142,160,161),(142,160,161))
]
def vertexCert7: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((141,142,161),(160,162,161),(160,162,161)),
  ((141,162,160),(141,161,162),(160,162,161)),
  ((0,163,143),(141,163,165),(141,163,165)),
  ((0,164,163),(141,165,164),(141,165,164)),
  ((141,165,164),(141,163,165),(163,164,165)),
  ((1,166,146),(144,166,168),(144,166,168)),
  ((1,167,166),(144,168,167),(144,168,167)),
  ((144,168,167),(144,166,168),(166,167,168)),
  ((144,169,146),(145,169,170),(145,169,170)),
  ((144,145,170),(169,171,170),(169,171,170)),
  ((144,171,169),(144,170,171),(169,171,170)),
  ((144,147,172),(145,173,172),(145,173,172)),
  ((144,173,145),(172,173,174),(172,173,174)),
  ((144,174,173),(144,172,174),(172,173,174)),
  ((0,147,175),(144,177,175),(144,177,175)),
  ((0,176,144),(175,177,176),(175,177,176)),
  ((144,177,175),(144,176,177),(175,177,176)),
  ((148,150,178),(149,179,178),(149,179,178)),
  ((148,179,149),(178,179,180),(178,179,180)),
  ((148,180,179),(148,178,180),(178,179,180)),
  ((71,150,181),(148,183,181),(148,183,181)),
  ((71,182,148),(181,183,182),(181,183,182)),
  ((148,183,181),(148,182,183),(181,183,182))
]
def vertexCert8: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((140,153,184),(152,185,184),(152,185,184)),
  ((140,185,152),(184,185,186),(184,185,186)),
  ((140,186,185),(140,184,186),(184,185,186)),
  ((71,153,187),(140,189,187),(140,189,187)),
  ((71,188,140),(187,189,188),(187,189,188)),
  ((140,189,187),(140,188,189),(187,189,188)),
  ((151,155,190),(154,191,190),(154,191,190)),
  ((151,191,154),(190,191,192),(190,191,192)),
  ((151,192,191),(151,190,192),(190,191,192)),
  ((148,155,193),(151,195,193),(151,195,193)),
  ((148,194,151),(193,195,194),(193,195,194)),
  ((151,195,193),(151,194,195),(193,195,194)),
  ((71,158,196),(156,198,196),(156,198,196)),
  ((71,197,156),(196,198,197),(196,198,197)),
  ((156,198,196),(156,197,198),(196,198,197)),
  ((156,158,199),(157,200,199),(157,200,199)),
  ((156,200,157),(199,200,201),(199,200,201)),
  ((156,201,200),(156,199,201),(199,200,201)),
  ((156,202,159),(157,202,203),(157,202,203)),
  ((156,157,203),(202,204,203),(202,204,203)),
  ((156,204,202),(156,203,204),(202,204,203)),
  ((148,205,159),(156,205,207),(156,205,207)),
  ((148,206,205),(156,207,206),(156,207,206))
]
def vertexCert9: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((156,207,206),(156,205,207),(205,206,207)),
  ((2,208,71),(0,208,210),(0,208,210)),
  ((2,209,208),(0,209,212),(0,209,212)),
  ((0,208,210),(209,229,210),(209,229,210)),
  ((0,210,211),(209,211,228),(209,211,228)),
  ((2,212,209),(0,212,244),(0,212,244)),
  ((2,0,213),(212,213,241),(212,213,241)),
  ((2,213,214),(212,214,237),(212,214,237)),
  ((0,215,213),(212,215,243),(212,215,243)),
  ((0,216,208),(71,216,250),(71,216,250)),
  ((0,71,217),(216,217,247),(216,217,247)),
  ((71,218,217),(216,218,249),(216,218,249)),
  ((71,219,224),(208,219,220),(208,219,220)),
  ((71,220,219),(208,220,253),(208,220,253)),
  ((71,221,220),(208,221,255),(208,221,255)),
  ((208,216,222),(219,222,259),(219,222,259)),
  ((216,223,222),(219,223,261),(219,223,261)),
  ((71,219,224),(216,274,224),(216,274,224)),
  ((71,225,216),(224,225,268),(224,225,268)),
  ((71,226,225),(224,226,264),(224,226,264)),
  ((216,225,227),(224,227,270),(224,227,270)),
  ((209,211,228),(210,229,228),(210,229,228)),
  ((209,229,210),(228,229,230),(228,229,230))
]
def vertexCert10: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((209,228,230),(209,230,229),(228,229,230)),
  ((0,211,231),(209,233,231),(209,233,231)),
  ((0,231,232),(209,232,233),(209,232,233)),
  ((209,232,233),(209,233,231),(231,233,232)),
  ((2,214,234),(212,236,234),(212,236,234)),
  ((2,234,235),(212,235,236),(212,235,236)),
  ((212,235,236),(212,236,234),(234,236,235)),
  ((212,214,237),(213,238,237),(213,238,237)),
  ((212,238,213),(237,238,239),(237,238,239)),
  ((212,237,239),(212,239,238),(237,238,239)),
  ((212,240,215),(213,240,241),(213,240,241)),
  ((212,213,241),(240,242,241),(240,242,241)),
  ((212,241,242),(212,242,240),(240,242,241)),
  ((0,243,215),(212,243,245),(212,243,245)),
  ((0,212,244),(243,244,245),(243,244,245)),
  ((212,243,245),(212,245,244),(243,244,245)),
  ((216,246,218),(217,246,247),(217,246,247)),
  ((216,217,247),(246,248,247),(246,248,247)),
  ((216,247,248),(216,248,246),(246,248,247)),
  ((71,249,218),(216,249,251),(216,249,251)),
  ((71,216,250),(249,250,251),(249,250,251)),
  ((216,249,251),(216,251,250),(249,250,251)),
  ((208,252,221),(220,252,253),(220,252,253))
]
def vertexCert11: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((208,220,253),(252,254,253),(252,254,253)),
  ((208,253,254),(208,254,252),(252,254,253)),
  ((71,255,221),(208,255,257),(208,255,257)),
  ((71,208,256),(255,256,257),(255,256,257)),
  ((208,255,257),(208,257,256),(255,256,257)),
  ((219,258,223),(222,258,259),(222,258,259)),
  ((219,222,259),(258,260,259),(258,260,259)),
  ((219,259,260),(219,260,258),(258,260,259)),
  ((216,261,223),(219,261,263),(219,261,263)),
  ((216,219,262),(261,262,263),(261,262,263)),
  ((219,261,263),(219,263,262),(261,262,263)),
  ((71,264,226),(224,264,266),(224,264,266)),
  ((71,224,265),(264,265,266),(264,265,266)),
  ((224,264,266),(224,266,265),(264,265,266)),
  ((224,267,226),(225,267,268),(225,267,268)),
  ((224,225,268),(267,269,268),(267,269,268)),
  ((224,268,269),(224,269,267),(267,269,268)),
  ((224,227,270),(225,271,270),(225,271,270)),
  ((224,271,225),(270,271,272),(270,271,272)),
  ((224,270,272),(224,272,271),(270,271,272)),
  ((216,227,273),(224,275,273),(224,275,273)),
  ((216,273,274),(224,274,275),(224,274,275)),
  ((224,274,275),(224,275,273),(273,275,274))
]
def vcOK (i: ℕ) (c: (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)): Bool :=
  solidFaces.contains c.1 && solidFaces.contains c.2.1 && solidFaces.contains c.2.2 &&
  tmemB i c.1 && tmemB i c.2.1 && tmemB i c.2.2 &&
  (vals c.1).all fun u => !(vals c.2.1).contains u || !(vals c.2.2).contains u || u == solidRow i
theorem vertexCert_check0 :
    ((List.range' 0 23).all fun i => vcOK i (vertexCert0.getD (i - 0) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check1 :
    ((List.range' 23 23).all fun i => vcOK i (vertexCert1.getD (i - 23) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check2 :
    ((List.range' 46 23).all fun i => vcOK i (vertexCert2.getD (i - 46) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check3 :
    ((List.range' 69 23).all fun i => vcOK i (vertexCert3.getD (i - 69) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check4 :
    ((List.range' 92 23).all fun i => vcOK i (vertexCert4.getD (i - 92) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check5 :
    ((List.range' 115 23).all fun i => vcOK i (vertexCert5.getD (i - 115) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check6 :
    ((List.range' 138 23).all fun i => vcOK i (vertexCert6.getD (i - 138) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check7 :
    ((List.range' 161 23).all fun i => vcOK i (vertexCert7.getD (i - 161) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check8 :
    ((List.range' 184 23).all fun i => vcOK i (vertexCert8.getD (i - 184) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check9 :
    ((List.range' 207 23).all fun i => vcOK i (vertexCert9.getD (i - 207) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check10 :
    ((List.range' 230 23).all fun i => vcOK i (vertexCert10.getD (i - 230) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem vertexCert_check11 :
    ((List.range' 253 23).all fun i => vcOK i (vertexCert11.getD (i - 253) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel
theorem chunk_ok {L: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))} {a b: ℕ}
    (h: ((List.range' a b).all fun i => vcOK i (L.getD (i - a) ((0,0,0),(0,0,0),(0,0,0)))) = true)
    (i: ℕ) (h1: a ≤ i) (h2: i < a + b) :
    vcOK i (L.getD (i - a) ((0,0,0),(0,0,0),(0,0,0))) = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range'_1.2 ⟨h1,h2⟩)
theorem vertexCert_ok (i: ℕ) (hi: i < 276): ∃ c,vcOK i c = true := by
  by_cases h0: i < 23
  · exact ⟨_,chunk_ok vertexCert_check0 i (by omega) (by omega)⟩
  by_cases h1: i < 46
  · exact ⟨_,chunk_ok vertexCert_check1 i (by omega) (by omega)⟩
  by_cases h2: i < 69
  · exact ⟨_,chunk_ok vertexCert_check2 i (by omega) (by omega)⟩
  by_cases h3: i < 92
  · exact ⟨_,chunk_ok vertexCert_check3 i (by omega) (by omega)⟩
  by_cases h4: i < 115
  · exact ⟨_,chunk_ok vertexCert_check4 i (by omega) (by omega)⟩
  by_cases h5: i < 138
  · exact ⟨_,chunk_ok vertexCert_check5 i (by omega) (by omega)⟩
  by_cases h6: i < 161
  · exact ⟨_,chunk_ok vertexCert_check6 i (by omega) (by omega)⟩
  by_cases h7: i < 184
  · exact ⟨_,chunk_ok vertexCert_check7 i (by omega) (by omega)⟩
  by_cases h8: i < 207
  · exact ⟨_,chunk_ok vertexCert_check8 i (by omega) (by omega)⟩
  by_cases h9: i < 230
  · exact ⟨_,chunk_ok vertexCert_check9 i (by omega) (by omega)⟩
  by_cases h10: i < 253
  · exact ⟨_,chunk_ok vertexCert_check10 i (by omega) (by omega)⟩
  exact ⟨_,chunk_ok vertexCert_check11 i (by omega) (by omega)⟩
end FlatDurer
namespace FlatDurer
def PX (t: ℕ): ℝ := ((templateRow t).1: ℝ)
def PY (t: ℕ): ℝ := ((templateRow t).2.1: ℝ)
def InTri3 (a1 a2 b1 b2 c1 c2 X Y: ℝ): Prop :=
  ∃ α β γ: ℝ,0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    X = α * a1 + β * b1 + γ * c1 ∧ Y = α * a2 + β * b2 + γ * c2
def InTri (f: ℕ × ℕ × ℕ) (X Y: ℝ): Prop :=
  InTri3 (PX f.1) (PY f.1) (PX f.2.1) (PY f.2.1) (PX f.2.2) (PY f.2.2) X Y
def Cov (fs: List (ℕ × ℕ × ℕ)): Prop :=
  ∀ X Y: ℝ,0 ≤ X → 0 ≤ Y → X + Y ≤ 2 ^ 168 → ∃ f ∈ fs,InTri f X Y
theorem InTri3.rot {a1 a2 b1 b2 c1 c2 X Y: ℝ} (h: InTri3 a1 a2 b1 b2 c1 c2 X Y) :
    InTri3 b1 b2 c1 c2 a1 a2 X Y := by
  obtain ⟨α,β,γ,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨β,γ,α,h2,h3,h1,by linarith,by rw [h5]; ring,by rw [h6]; ring⟩
theorem InTri_of_sameTriangle {f g: ℕ × ℕ × ℕ} (h: sameTriangle f g = true) {X Y: ℝ}
    (hf: InTri f X Y): InTri g X Y := by
  simp only [sameTriangle,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact hf
  · exact hf.rot.rot
  · exact hf.rot
theorem split_tri {a1 a2 b1 b2 c1 c2 t1 t2 X Y l m n: ℝ} (hl: 0 < l) (hm: 0 < m) (hn: 0 < n)
    (ht1: (l + m + n) * t1 = l * a1 + m * b1 + n * c1)
    (ht2: (l + m + n) * t2 = l * a2 + m * b2 + n * c2)
    (h: InTri3 a1 a2 b1 b2 c1 c2 X Y) :
    InTri3 a1 a2 b1 b2 t1 t2 X Y ∨ InTri3 b1 b2 c1 c2 t1 t2 X Y ∨ InTri3 c1 c2 a1 a2 t1 t2 X Y := by
  obtain ⟨α,β,γ,hα,hβ,hγ,hs,hX,hY⟩ := h
  by_cases hA: α / l ≤ β / m ∧ α / l ≤ γ / n
  ·
    right; left
    obtain ⟨k,hk⟩: ∃ k,k = α / l := ⟨_,rfl⟩
    have hkl: k * l = α := by rw [hk]; field_simp
    have hk0: 0 ≤ k := by rw [hk]; positivity
    have e1: k * m ≤ β := by
      have := hA.1; rw [← hk,le_div_iff₀ hm] at this; exact this
    have e2: k * n ≤ γ := by
      have := hA.2; rw [← hk,le_div_iff₀ hn] at this; exact this
    refine ⟨β - k * m,γ - k * n,k * (l + m + n),by linarith,by linarith,by positivity,
      by linear_combination hs + hkl,?_,?_⟩
    · linear_combination hX - k * ht1 - a1 * hkl
    · linear_combination hY - k * ht2 - a2 * hkl
  by_cases hB: β / m ≤ γ / n
  ·
    right; right
    have hB' : β / m ≤ α / l := by
      by_contra hc
      push Not at hc
      apply hA
      constructor
      · exact hc.le
      · linarith
    obtain ⟨k,hk⟩: ∃ k,k = β / m := ⟨_,rfl⟩
    have hkm: k * m = β := by rw [hk]; field_simp
    have hk0: 0 ≤ k := by rw [hk]; positivity
    have e1: k * l ≤ α := by
      have := hB'; rw [← hk,le_div_iff₀ hl] at this; exact this
    have e2: k * n ≤ γ := by
      have := hB; rw [← hk,le_div_iff₀ hn] at this; exact this
    refine ⟨γ - k * n,α - k * l,k * (l + m + n),by linarith,by linarith,by positivity,
      by linear_combination hs + hkm,?_,?_⟩
    · linear_combination hX - k * ht1 - b1 * hkm
    · linear_combination hY - k * ht2 - b2 * hkm
  ·
    left
    push Not at hB
    have hC' : γ / n ≤ α / l := by
      by_contra hc
      push Not at hc
      apply hA
      constructor
      · linarith
      · exact hc.le
    obtain ⟨k,hk⟩: ∃ k,k = γ / n := ⟨_,rfl⟩
    have hkn: k * n = γ := by rw [hk]; field_simp
    have hk0: 0 ≤ k := by rw [hk]; positivity
    have e1: k * l ≤ α := by
      have := hC'; rw [← hk,le_div_iff₀ hl] at this; exact this
    have e2: k * m ≤ β := by
      have := hB.le; rw [← hk,le_div_iff₀ hm] at this; exact this
    refine ⟨α - k * l,β - k * m,k * (l + m + n),by linarith,by linarith,by positivity,
      by linear_combination hs + hkn,?_,?_⟩
    · linear_combination hX - k * ht1 - c1 * hkn
    · linear_combination hY - k * ht2 - c2 * hkn
theorem cov_step {fs: List (ℕ × ℕ × ℕ)} {t: ℕ} {g: ℕ × ℕ × ℕ}
    (h1: 0 < orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t))
    (h2: 0 < orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t))
    (h3: 0 < orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t))
    (hc: Cov fs): Cov (stackStep fs t g) := by
  intro X Y hX hY hXY
  obtain ⟨f,hf,hin⟩ := hc X Y hX hY hXY
  by_cases hs: sameTriangle f g = true
  · have hg := InTri_of_sameTriangle hs hin
    have key := split_tri (l := (orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t): ℝ))
      (m := (orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t): ℝ))
      (n := (orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t): ℝ))
      (t1 := PX t) (t2 := PY t) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h1)
      (by simp only [orient2,PX]; push_cast; ring)
      (by simp only [orient2,PY]; push_cast; ring) hg
    simp only [stackStep,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false]
    rcases key with k | k | k
    · exact ⟨_,Or.inr (Or.inl rfl),k⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),k⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),k⟩
  · refine ⟨f,?_,hin⟩
    simp only [stackStep,List.mem_append,List.mem_filter]
    left
    exact ⟨hf,by simpa using hs⟩
theorem cov_stackFrom: ∀ (gs fs: List (ℕ × ℕ × ℕ)) (t: ℕ),stackValid fs t gs = true →
    Cov fs → Cov (stackFrom fs t gs)
  | [],fs,t,_,hc => by simpa [stackFrom] using hc
  | g :: gs,fs,t,hv,hc => by
    simp only [stackValid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨_,h1⟩,h2⟩,h3⟩,hrest⟩ := hv
    exact cov_stackFrom gs _ _ hrest (cov_step h1 h2 h3 hc)
theorem PX_PY_corners: PX 0 = 0 ∧ PY 0 = 0 ∧ PX 1 = 2 ^ 168 ∧ PY 1 = 0 ∧ PX 2 = 0 ∧
    PY 2 = 2 ^ 168 := by
  obtain ⟨h0,h1,h2⟩ := template_corners
  simp [PX,PY,h0,h1,h2]; norm_num
theorem cov_base: Cov [(0,1,2)] := by
  intro X Y hX hY hXY
  obtain ⟨a1,a2,b1,b2,c1,c2⟩ := PX_PY_corners
  refine ⟨(0,1,2),List.mem_singleton.2 rfl,?_⟩
  refine ⟨1 - X / 2 ^ 168 - Y / 2 ^ 168,X / 2 ^ 168,Y / 2 ^ 168,?_,by positivity,
    by positivity,by ring,?_,?_⟩
  · have: X / 2 ^ 168 + Y / 2 ^ 168 ≤ 1 := by
      rw [← add_div,div_le_one (by positivity)]; exact hXY
    linarith
  · simp only [a1,b1,c1]; field_simp; ring
  · simp only [a2,b2,c2]; field_simp; ring
theorem cov_template: Cov templateFaces := by
  obtain ⟨hv,-,-,hall⟩ := template_stacked
  have hc := cov_stackFrom _ _ _ hv cov_base
  intro X Y hX hY hXY
  obtain ⟨f,hf,hin⟩ := hc X Y hX hY hXY
  rw [List.all_eq_true] at hall
  obtain ⟨g,hg,hs⟩ := List.any_eq_true.1 (hall f hf)
  exact ⟨g,hg,InTri_of_sameTriangle hs hin⟩
end FlatDurer
namespace FlatDurer
open Classical
theorem convex_inner_le (n: E3) (c: ℝ): Convex ℝ {x: E3 | inner ℝ n x ≤ c} :=
  convex_halfSpace_le ⟨fun x y => inner_add_right n x y,fun r x => by
    simp [inner_smul_right]⟩ c
theorem convex_inner_ge (n: E3) (c: ℝ): Convex ℝ {x: E3 | c ≤ inner ℝ n x} :=
  convex_halfSpace_ge ⟨fun x y => inner_add_right n x y,fun r x => by
    simp [inner_smul_right]⟩ c
theorem inner_le_of_mem_convexHull {S: Set E3} {n: E3} {c: ℝ} (hS: ∀ p ∈ S,inner ℝ n p ≤ c)
    {x: E3} (hx: x ∈ convexHull ℝ S): inner ℝ n x ≤ c :=
  convexHull_min (fun p hp => hS p hp) (convex_inner_le n c) hx
theorem inner_ge_of_mem_convexHull {S: Set E3} {n: E3} {c: ℝ} (hS: ∀ p ∈ S,c ≤ inner ℝ n p)
    {x: E3} (hx: x ∈ convexHull ℝ S): c ≤ inner ℝ n x :=
  convexHull_min (fun p hp => hS p hp) (convex_inner_ge n c) hx
theorem inner_eq_of_mem_convexHull {S: Set E3} {n: E3} {c: ℝ} (hS: ∀ p ∈ S,inner ℝ n p = c)
    {x: E3} (hx: x ∈ convexHull ℝ S): inner ℝ n x = c :=
  le_antisymm (inner_le_of_mem_convexHull (fun p hp => (hS p hp).le) hx)
    (inner_ge_of_mem_convexHull (fun p hp => (hS p hp).ge) hx)
theorem mem_convexHull_filter {S: Finset E3} {n: E3} {c: ℝ} (hS: ∀ p ∈ S,inner ℝ n p ≤ c)
    {x: E3} (hx: x ∈ convexHull ℝ (S: Set E3)) (hc: c ≤ inner ℝ n x) :
    x ∈ convexHull ℝ ((S.filter fun p => inner ℝ n p = c: Finset E3): Set E3) := by
  rw [Finset.mem_convexHull'] at hx ⊢
  obtain ⟨w,hw0,hw1,hwx⟩ := hx
  have hinner: inner ℝ n x = ∑ y ∈ S,w y * inner ℝ n y := by
    rw [← hwx,inner_sum]
    simp [inner_smul_right]
  have hsum: ∑ y ∈ S,w y * (c - inner ℝ n y) = 0 := by
    have: ∑ y ∈ S,w y * (c - inner ℝ n y) = c - inner ℝ n x := by
      rw [hinner]
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw1,one_mul]
    rw [this]
    have := inner_le_of_mem_convexHull (S := (S: Set E3)) (fun p hp => hS p hp)
      (Finset.mem_convexHull'.2 ⟨w,hw0,hw1,hwx⟩)
    linarith
  have hzero: ∀ y ∈ S,w y * (c - inner ℝ n y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (hw0 y hy) (sub_nonneg.2 (hS y hy))).1 hsum
  have hw: ∀ y ∈ S,¬ inner ℝ n y = c → w y = 0 := by
    intro y hy hne
    have := hzero y hy
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (by linarith) hne
  refine ⟨w,fun y hy => hw0 y (Finset.mem_filter.1 hy).1,?_,?_⟩
  · rw [Finset.sum_filter,← hw1]
    apply Finset.sum_congr rfl
    intro y hy
    split_ifs with h
    · rfl
    · exact (hw y hy h).symm
  · rw [Finset.sum_filter,← hwx]
    apply Finset.sum_congr rfl
    intro y hy
    split_ifs with h
    · rfl
    · rw [hw y hy h,zero_smul]
theorem mem_convexHull_of_filter_subset {S T: Finset E3} {n: E3} {c: ℝ}
    (hS: ∀ p ∈ S,inner ℝ n p ≤ c) (hT: ∀ p ∈ S,inner ℝ n p = c → p ∈ T)
    {x: E3} (hx: x ∈ convexHull ℝ (S: Set E3)) (hc: c ≤ inner ℝ n x) :
    x ∈ convexHull ℝ (T: Set E3) := by
  refine convexHull_mono ?_ (mem_convexHull_filter hS hx hc)
  intro p hp
  have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
  exact Finset.mem_coe.2 (hT p hp'.1 hp'.2)
theorem not_mem_interior_of_max {C: Set E3} {n: E3} {c: ℝ} (hn: n ≠ 0)
    (hC: ∀ y ∈ C,inner ℝ n y ≤ c) {x: E3} (hx: c ≤ inner ℝ n x): x ∉ interior C := by
  intro hint
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hn' : 0 < ‖n‖ := norm_pos_iff.2 hn
  obtain ⟨t,ht,htn⟩: ∃ t: ℝ,0 < t ∧ t * ‖n‖ = ε / 2 :=
    ⟨ε / (2 * ‖n‖),by positivity,by field_simp⟩
  have hmem: x + t • n ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    rw [htn]; linarith
  have h1 := hC _ (hball hmem)
  rw [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq] at h1
  have: 0 < t * ‖n‖ ^ 2 := by positivity
  linarith
theorem frontier_subset_convexHull (S: Finset E3) :
    frontier (convexHull ℝ (S: Set E3)) ⊆ convexHull ℝ (S: Set E3) := by
  have hc: IsClosed (convexHull ℝ (S: Set E3)) := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed
  intro x hx
  have := frontier_subset_closure hx
  rwa [hc.closure_eq] at this
theorem mem_frontier_of_not_interior {S: Finset E3} {x: E3} (hx: x ∈ convexHull ℝ (S: Set E3))
    (hi: x ∉ interior (convexHull ℝ (S: Set E3))): x ∈ frontier (convexHull ℝ (S: Set E3)) :=
  ⟨subset_closure hx,hi⟩
theorem mem_extremePoints_of_max {S: Finset E3} {v: E3} (hv: v ∈ S) (n: E3)
    (hmax: ∀ p ∈ S,p ≠ v → inner ℝ n p < inner ℝ n v) :
    v ∈ (convexHull ℝ (S: Set E3)).extremePoints ℝ := by
  have hle: ∀ p ∈ S,inner ℝ n p ≤ inner ℝ n v := by
    intro p hp
    by_cases h: p = v
    · rw [h]
    · exact (hmax p hp h).le
  have key: ∀ x ∈ convexHull ℝ (S: Set E3),inner ℝ n v ≤ inner ℝ n x → x = v := by
    intro x hx hc
    have := mem_convexHull_of_filter_subset (T := {v}) hle (fun p hp he => by
      by_contra hne
      have := hmax p hp (by simpa using hne)
      linarith) hx hc
    simpa using this
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hv),?_⟩
  intro x hx y hy hseg
  obtain ⟨a,b,ha,hb,hab,hxy⟩ := hseg
  have hx' := inner_le_of_mem_convexHull (S := (S: Set E3)) (fun p hp => hle p hp) hx
  have hy' := inner_le_of_mem_convexHull (S := (S: Set E3)) (fun p hp => hle p hp) hy
  have hsum: inner ℝ n v = a * inner ℝ n x + b * inner ℝ n y := by
    rw [← hxy,inner_add_right,inner_smul_right,inner_smul_right]
  have h0: a * (inner ℝ n v - inner ℝ n x) + b * (inner ℝ n v - inner ℝ n y) = 0 := by
    linear_combination (inner ℝ n v) * hab + hsum
  have p1 := mul_nonneg ha.le (sub_nonneg.2 hx')
  have p2 := mul_nonneg hb.le (sub_nonneg.2 hy')
  have e1: a * (inner ℝ n v - inner ℝ n x) = 0 := by linarith
  have e2: b * (inner ℝ n v - inner ℝ n y) = 0 := by linarith
  have h1: inner ℝ n v ≤ inner ℝ n x := by
    rcases mul_eq_zero.1 e1 with h | h
    · linarith
    · linarith
  have h2: inner ℝ n v ≤ inner ℝ n y := by
    rcases mul_eq_zero.1 e2 with h | h
    · linarith
    · linarith
  exact ⟨key x hx h1,key y hy h2⟩
theorem combo3_mem {C: Set E3} (hC: Convex ℝ C) {a b c: E3} (ha: a ∈ C) (hb: b ∈ C)
    (hc: c ∈ C) {α β γ: ℝ} (hα: 0 ≤ α) (hβ: 0 ≤ β) (hγ: 0 ≤ γ) (h1: α + β + γ = 1) :
    α • a + β • b + γ • c ∈ C := by
  have := hC.sum_mem (t := Finset.univ) (w := ![α,β,γ]) (z := ![a,b,c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three,h1])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this
end FlatDurer
namespace FlatDurer
open Classical
def lin (F: ℕ × ℕ × ℕ) (d: ℤ × ℤ × ℤ): ℤ := nX F * d.1 + nY F * d.2.1 + nZ F * d.2.2
def NF (s: ℝ) (F: ℕ × ℕ × ℕ): E3 := realN s (nX F) (nY F) (nZ F)
def cF (F: ℕ × ℕ × ℕ): ℝ := (nOff F: ℝ)
theorem inner_NF_sqp {s: ℝ} (hs: s ≠ 0) (F: ℕ × ℕ × ℕ) (d: ℤ × ℤ × ℤ) :
    inner ℝ (NF s F) (sqp s d) = (lin F d: ℝ) :=
  inner_realN_sqp hs _ _ _ d
theorem mem_vals {F: ℕ × ℕ × ℕ} {d: ℤ × ℤ × ℤ} :
    d ∈ vals F ↔ d = solidRow F.1 ∨ d = solidRow F.2.1 ∨ d = solidRow F.2.2 := by
  simp [vals]
theorem lin_eq_of_mem_vals (F: ℕ × ℕ × ℕ) {d: ℤ × ℤ × ℤ} (hd: d ∈ vals F): lin F d = nOff F := by
  rcases mem_vals.1 hd with rfl | rfl | rfl <;> simp only [lin,nX,nY,nZ,nOff] <;> ring
theorem lin_lt_of_not_mem_vals {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) {d: ℤ × ℤ × ℤ}
    (hd: d ∈ solidTable) (hn: d ∉ vals F): lin F d < nOff F := by
  have h := List.all_eq_true.1 solidFaces_support F hF
  rw [faceSupport_eq,List.all_eq_true] at h
  have h2 := h d hd
  simp only [Bool.or_eq_true,beq_iff_eq,below,decide_eq_true_eq] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact absurd (mem_vals.2 (Or.inl h2)) hn
  · exact absurd (mem_vals.2 (Or.inr (Or.inl h2))) hn
  · exact absurd (mem_vals.2 (Or.inr (Or.inr h2))) hn
  · exact h2
theorem lin_le {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) {d: ℤ × ℤ × ℤ} (hd: d ∈ solidTable) :
    lin F d ≤ nOff F := by
  by_cases h: d ∈ vals F
  · exact (lin_eq_of_mem_vals F h).le
  · exact (lin_lt_of_not_mem_vals hF hd h).le
theorem solidFaces_lt {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    F.1 < 276 ∧ F.2.1 < 276 ∧ F.2.2 < 276 := by
  have h := List.all_eq_true.1 rows_used.2 F hF
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem mem_faceSet {s: ℝ} {F: ℕ × ℕ × ℕ} {p: E3} :
    p ∈ faceSet s F ↔ p = solidPoint s F.1 ∨ p = solidPoint s F.2.1 ∨ p = solidPoint s F.2.2 := by
  simp [faceSet]
theorem listed_le {s: ℝ} (hs: s ≠ 0) {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    ∀ p ∈ squeezed solid e₃ s,inner ℝ (NF s F) p ≤ cF F := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := (mem_squeezed_iff p).1 hp
  rw [inner_NF_sqp hs,cF]
  exact_mod_cast lin_le hF hd
theorem listed_mem {s: ℝ} (hs: s ≠ 0) {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    ∀ p ∈ squeezed solid e₃ s,inner ℝ (NF s F) p = cF F → p ∈ faceSet s F := by
  intro p hp he
  obtain ⟨d,hd,rfl⟩ := (mem_squeezed_iff p).1 hp
  rw [inner_NF_sqp hs,cF] at he
  have he' : lin F d = nOff F := by exact_mod_cast he
  by_cases h: d ∈ vals F
  · rw [mem_faceSet]
    rcases mem_vals.1 h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact absurd he' (lin_lt_of_not_mem_vals hF hd h).ne
theorem listed_lt {s: ℝ} (hs: s ≠ 0) {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    ∀ p ∈ squeezed solid e₃ s,p ∉ faceSet s F → inner ℝ (NF s F) p < cF F := by
  intro p hp hn
  rcases (listed_le hs hF p hp).lt_or_eq with h | h
  · exact h
  · exact absurd (listed_mem hs hF p hp h) hn
theorem listed_eq {s: ℝ} (hs: s ≠ 0) (F: ℕ × ℕ × ℕ) :
    ∀ p ∈ faceSet s F,inner ℝ (NF s F) p = cF F := by
  intro p hp
  have: ∃ d ∈ vals F,p = sqp s d := by
    rcases mem_faceSet.1 hp with rfl | rfl | rfl
    · exact ⟨_,mem_vals.2 (Or.inl rfl),rfl⟩
    · exact ⟨_,mem_vals.2 (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨_,mem_vals.2 (Or.inr (Or.inr rfl)),rfl⟩
  obtain ⟨d,hd,rfl⟩ := this
  rw [inner_NF_sqp hs,cF]
  exact_mod_cast lin_eq_of_mem_vals F hd
theorem faceSet_subset {s: ℝ} {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    faceSet s F ⊆ squeezed solid e₃ s := by
  obtain ⟨h1,h2,h3⟩ := solidFaces_lt hF
  intro p hp
  rcases mem_faceSet.1 hp with rfl | rfl | rfl
  · exact solidPoint_mem h1
  · exact solidPoint_mem h2
  · exact solidPoint_mem h3
theorem faceSet_card {s: ℝ} (hs: s ≠ 0) {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    (faceSet s F).card = 3 := by
  have h := List.all_eq_true.1 faces_distinct F hF
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq] at h
  obtain ⟨⟨h12,h23⟩,h13⟩ := h
  have i := sqp_injective hs
  rw [faceSet,Finset.card_eq_three]
  refine ⟨_,_,_,fun e => h12 (i e),fun e => h13 (i e),fun e => h23 (i e),rfl⟩
theorem listed_isFace {s: ℝ} (hs: s ≠ 0) {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces) :
    IsFace (squeezed solid e₃ s) (faceSet s F) :=
  ⟨faceSet_subset hF,faceSet_card hs hF,NF s F,cF F,listed_eq hs F,listed_lt hs hF⟩
theorem squeezed_card {s: ℝ} (hs: 0 < s): (squeezed solid e₃ s).card = 276 := by
  rw [geom_squeezed_solid_eq,List.toFinset_card_of_nodup,List.length_map,List.length_range]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  exact geom_solidPoint_injOn hs (List.mem_range.1 hi) (List.mem_range.1 hj) h
end FlatDurer
namespace FlatDurer
open Classical
theorem cellIndex_lt' : ∀ k < 4,∀ t < 71,cellIndex k t < 276 := by decide +kernel
theorem cellIndex_lt {k t: ℕ} (hk: k < 4) (ht: t < 71): cellIndex k t < 276 :=
  cellIndex_lt' k hk t ht
theorem solidRow_cell {k t: ℕ} (hk: k < 4) (ht: t < 71) :
    solidRow (cellIndex k t) = cellRow k (templateRow t) := by
  have h := List.all_eq_true.1 cellRow_check k (List.mem_range.2 hk)
  have h2 := List.all_eq_true.1 h t (List.mem_range.2 ht)
  simpa using h2
theorem templateFace_lt {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71 := by
  have h := List.all_eq_true.1 templateFaces_lt f hf
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
def hor0 (k: ℕ) (X Y: ℝ): ℝ :=
  match k with
  | 0 => X / 2 ^ 168
  | 1 => (2 ^ 168 - Y) / 2 ^ 168
  | 2 => (2 ^ 168 - X) / 2 ^ 168
  | _ => Y / 2 ^ 168
def hor1 (k: ℕ) (X Y: ℝ): ℝ :=
  match k with
  | 0 => Y / 2 ^ 168
  | 1 => (2 ^ 168 - X) / 2 ^ 168
  | 2 => Y / 2 ^ 168
  | _ => (2 ^ 168 - X) / 2 ^ 168
theorem n168: ((0x1000000000000000000000000000000000000000000: ℤ): ℝ) = 2 ^ 168 := by norm_num
theorem row_hor {k t: ℕ} (hk: k < 4) (ht: t < 71) :
    ((solidRow (cellIndex k t)).1: ℝ) / 2 ^ 168 = hor0 k (PX t) (PY t) ∧
    ((solidRow (cellIndex k t)).2.1: ℝ) / 2 ^ 168 = hor1 k (PX t) (PY t) := by
  rw [solidRow_cell hk ht]
  interval_cases k <;> simp [cellRow,hor0,hor1,PX,PY] <;> norm_num
theorem hor_affine (k: ℕ) (hk: k < 4) {α β γ a1 a2 b1 b2 c1 c2: ℝ} (h: α + β + γ = 1) :
    hor0 k (α * a1 + β * b1 + γ * c1) (α * a2 + β * b2 + γ * c2) =
      α * hor0 k a1 a2 + β * hor0 k b1 b2 + γ * hor0 k c1 c2 ∧
    hor1 k (α * a1 + β * b1 + γ * c1) (α * a2 + β * b2 + γ * c2) =
      α * hor1 k a1 a2 + β * hor1 k b1 b2 + γ * hor1 k c1 c2 := by
  have hγ: γ = 1 - α - β := by linarith
  subst hγ
  interval_cases k <;> simp only [hor0,hor1] <;> constructor <;> field_simp <;> ring
theorem mem_faceSet_cellEntry {s: ℝ} (k: ℕ) (f: ℕ × ℕ × ℕ) :
    solidPoint s (cellIndex k f.1) ∈ faceSet s (cellEntry k f) ∧
    solidPoint s (cellIndex k f.2.1) ∈ faceSet s (cellEntry k f) ∧
    solidPoint s (cellIndex k f.2.2) ∈ faceSet s (cellEntry k f) := by
  rw [faceSet_cellEntry]
  simp [cellFaceSet]
theorem cellEntry_mem {k: ℕ} (hk: k < 4) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    cellEntry k f ∈ solidFaces :=
  (mem_solidFaces_iff _).2 ⟨k,hk,f,hf,rfl⟩
theorem lift {s: ℝ} (hs: s ≠ 0) {k: ℕ} (hk: k < 4) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces)
    {X Y: ℝ} (h: InTri f X Y) :
    ∃ Q ∈ convexHull ℝ (squeezed solid e₃ s: Set E3),
      inner ℝ (NF s (cellEntry k f)) Q = cF (cellEntry k f) ∧ Q 0 = hor0 k X Y ∧
        Q 1 = hor1 k X Y := by
  obtain ⟨α,β,γ,hα,hβ,hγ,hs1,hX,hY⟩ := h
  obtain ⟨t1,t2,t3⟩ := templateFace_lt hf
  obtain ⟨m1,m2,m3⟩ := mem_faceSet_cellEntry (s := s) k f
  have he := listed_eq hs (cellEntry k f)
  refine ⟨α • solidPoint s (cellIndex k f.1) + β • solidPoint s (cellIndex k f.2.1) +
    γ • solidPoint s (cellIndex k f.2.2),?_,?_,?_,?_⟩
  · apply combo3_mem (convex_convexHull ℝ _) _ _ _ hα hβ hγ hs1 <;>
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (solidPoint_mem (cellIndex_lt hk ‹_›)))
  · rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,
      he _ m1,he _ m2,he _ m3]
    linear_combination (cF (cellEntry k f)) * hs1
  · have := (hor_affine k hk (a1 := PX f.1) (a2 := PY f.1) (b1 := PX f.2.1) (b2 := PY f.2.1)
      (c1 := PX f.2.2) (c2 := PY f.2.2) hs1).1
    rw [hX,hY,this,← (row_hor hk t1).1,← (row_hor hk t2).1,← (row_hor hk t3).1]
    simp [solidPoint_eq_sqp]
  · have := (hor_affine k hk (a1 := PX f.1) (a2 := PY f.1) (b1 := PX f.2.1) (b2 := PY f.2.1)
      (c1 := PX f.2.2) (c2 := PY f.2.2) hs1).2
    rw [hX,hY,this,← (row_hor hk t1).2,← (row_hor hk t2).2,← (row_hor hk t3).2]
    simp [solidPoint_eq_sqp]
theorem cell_nz_lower {k: ℕ} (hk: k < 2) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    nZ (cellEntry k f) < 0 := by
  obtain ⟨h0,h1,-,-⟩ := cell_nz
  interval_cases k
  · simpa using List.all_eq_true.1 h0 f hf
  · simpa using List.all_eq_true.1 h1 f hf
theorem cell_nz_upper {k: ℕ} (hk2: 2 ≤ k) (hk: k < 4) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    0 < nZ (cellEntry k f) := by
  obtain ⟨-,-,h2,h3⟩ := cell_nz
  interval_cases k
  · simpa using List.all_eq_true.1 h2 f hf
  · simpa using List.all_eq_true.1 h3 f hf
theorem upper_point {s: ℝ} (hs: s ≠ 0) {x y: ℝ} (hx0: 0 ≤ x) (hx1: x ≤ 1) (hy0: 0 ≤ y)
    (hy1: y ≤ 1) :
    ∃ Q ∈ convexHull ℝ (squeezed solid e₃ s: Set E3),∃ F ∈ solidFaces,0 < nZ F ∧
      inner ℝ (NF s F) Q = cF F ∧ Q 0 = x ∧ Q 1 = y := by
  rcases le_total y x with h | h
  · obtain ⟨f,hf,hin⟩ := cov_template (2 ^ 168 * (1 - x)) (2 ^ 168 * y) (by nlinarith)
      (by positivity) (by nlinarith)
    obtain ⟨Q,hQ,h1,h2,h3⟩ := lift hs (k := 2) (by norm_num) hf hin
    refine ⟨Q,hQ,_,cellEntry_mem (by norm_num) hf,cell_nz_upper le_rfl (by norm_num) hf,h1,
      ?_,?_⟩
    · rw [h2]; simp only [hor0]; field_simp; ring
    · rw [h3]; simp only [hor1]; field_simp
  · obtain ⟨f,hf,hin⟩ := cov_template (2 ^ 168 * (1 - y)) (2 ^ 168 * x) (by nlinarith)
      (by positivity) (by nlinarith)
    obtain ⟨Q,hQ,h1,h2,h3⟩ := lift hs (k := 3) (by norm_num) hf hin
    refine ⟨Q,hQ,_,cellEntry_mem (by norm_num) hf,cell_nz_upper (by norm_num) (by norm_num) hf,
      h1,?_,?_⟩
    · rw [h2]; simp only [hor0]; field_simp
    · rw [h3]; simp only [hor1]; field_simp; ring
theorem lower_point {s: ℝ} (hs: s ≠ 0) {x y: ℝ} (hx0: 0 ≤ x) (hx1: x ≤ 1) (hy0: 0 ≤ y)
    (hy1: y ≤ 1) :
    ∃ Q ∈ convexHull ℝ (squeezed solid e₃ s: Set E3),∃ F ∈ solidFaces,nZ F < 0 ∧
      inner ℝ (NF s F) Q = cF F ∧ Q 0 = x ∧ Q 1 = y := by
  rcases le_total (x + y) 1 with h | h
  · obtain ⟨f,hf,hin⟩ := cov_template (2 ^ 168 * x) (2 ^ 168 * y) (by positivity)
      (by positivity) (by nlinarith)
    obtain ⟨Q,hQ,h1,h2,h3⟩ := lift hs (k := 0) (by norm_num) hf hin
    refine ⟨Q,hQ,_,cellEntry_mem (by norm_num) hf,cell_nz_lower (by norm_num) hf,h1,
      ?_,?_⟩
    · rw [h2]; simp only [hor0]; field_simp
    · rw [h3]; simp only [hor1]; field_simp
  · obtain ⟨f,hf,hin⟩ := cov_template (2 ^ 168 * (1 - y)) (2 ^ 168 * (1 - x)) (by nlinarith)
      (by nlinarith) (by nlinarith)
    obtain ⟨Q,hQ,h1,h2,h3⟩ := lift hs (k := 1) (by norm_num) hf hin
    refine ⟨Q,hQ,_,cellEntry_mem (by norm_num) hf,cell_nz_lower (by norm_num) hf,h1,
      ?_,?_⟩
    · rw [h2]; simp only [hor0]; field_simp; ring
    · rw [h3]; simp only [hor1]; field_simp; ring
theorem inner_NF_eq {s: ℝ} (F: ℕ × ℕ × ℕ) (y: E3) :
    inner ℝ (NF s F) y = (nX F: ℝ) * 2 ^ 168 * y 0 + (nY F: ℝ) * 2 ^ 168 * y 1 +
      (nZ F: ℝ) * 2 ^ 312 / s * y 2 := by
  rw [inner_eq3]
  simp [NF,realN]
theorem fill {s: ℝ} (hs: 0 < s) {y: E3} (h0: 0 < y 0) (h0' : y 0 < 1) (h1: 0 < y 1)
    (h1' : y 1 < 1) (hF: ∀ F ∈ solidFaces,inner ℝ (NF s F) y < cF F) :
    y ∈ convexHull ℝ (squeezed solid e₃ s: Set E3) := by
  obtain ⟨Qu,hQu,Fu,hFu,hzu,heu,hu0,hu1⟩ :=
    upper_point hs.ne' h0.le h0'.le h1.le h1'.le
  obtain ⟨Ql,hQl,Fl,hFl,hzl,hel,hl0,hl1⟩ :=
    lower_point hs.ne' h0.le h0'.le h1.le h1'.le
  have hu := hF Fu hFu
  have hl := hF Fl hFl
  rw [← heu,inner_NF_eq,inner_NF_eq,hu0,hu1] at hu
  rw [← hel,inner_NF_eq,inner_NF_eq,hl0,hl1] at hl
  have hzu' : (0: ℝ) < (nZ Fu: ℝ) * 2 ^ 312 / s := by
    have: (0: ℝ) < nZ Fu := by exact_mod_cast hzu
    positivity
  have hzl' : (nZ Fl: ℝ) * 2 ^ 312 / s < 0 := by
    have: (nZ Fl: ℝ) < 0 := by exact_mod_cast hzl
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this (by positivity)) hs
  have hyu: y 2 < Qu 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hyl: Ql 2 < y 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hD: 0 < Qu 2 - Ql 2 := by linarith
  have hmem := convex_convexHull ℝ (squeezed solid e₃ s: Set E3) hQl hQu
    (a := (Qu 2 - y 2) / (Qu 2 - Ql 2)) (b := (y 2 - Ql 2) / (Qu 2 - Ql 2))
    (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
    (by field_simp; ring)
  convert hmem using 1
  apply ext3
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hu0,hl0]
    field_simp; ring
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hu1,hl1]
    field_simp; ring
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp; ring
theorem eventually_inner_lt {n x: E3} {c: ℝ} (h: inner ℝ n x < c) :
    ∀ᶠ y in nhds x,inner ℝ n y < c :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).mem_nhds h
theorem eventually_lt_inner {n x: E3} {c: ℝ} (h: c < inner ℝ n x) :
    ∀ᶠ y in nhds x,c < inner ℝ n y :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds h
theorem inner_mk3 (a b c: ℝ) (y: E3): inner ℝ (mk3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
  rw [inner_eq3]; simp
theorem mem_interior_of_strict {s: ℝ} (hs: 0 < s) {x: E3} (h0: 0 < x 0) (h0' : x 0 < 1)
    (h1: 0 < x 1) (h1' : x 1 < 1) (hF: ∀ F ∈ solidFaces,inner ℝ (NF s F) x < cF F) :
    x ∈ interior (convexHull ℝ (squeezed solid e₃ s: Set E3)) := by
  rw [mem_interior_iff_mem_nhds]
  have e0: ∀ y: E3,y 0 = inner ℝ (mk3 1 0 0) y := fun y => by rw [inner_mk3]; ring
  have e1: ∀ y: E3,y 1 = inner ℝ (mk3 0 1 0) y := fun y => by rw [inner_mk3]; ring
  have hall: ∀ᶠ y in nhds x,∀ F ∈ {F | F ∈ solidFaces},inner ℝ (NF s F) y < cF F :=
    (Filter.eventually_all_finite (List.finite_toSet solidFaces)).2
      (fun F hF' => eventually_inner_lt (hF F hF'))
  rw [e0] at h0 h0'
  rw [e1] at h1 h1'
  filter_upwards [eventually_lt_inner h0,eventually_inner_lt h0',eventually_lt_inner h1,
    eventually_inner_lt h1',hall] with y a0 a0' a1 a1' aF
  rw [← e0] at a0 a0'
  rw [← e1] at a1 a1'
  exact fill hs a0 a0' a1 a1' aF
end FlatDurer
namespace FlatDurer
open Classical
theorem square_facts {d: ℤ × ℤ × ℤ} (hd: d ∈ solidTable) :
    0 ≤ d.1 ∧ d.1 ≤ 2 ^ 168 ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ 2 ^ 168 ∧
      (d.1 = 0 → d = solidRow 0 ∨ d = solidRow 2) ∧
      (d.1 = 2 ^ 168 → d = solidRow 1 ∨ d = solidRow 71) ∧
      (d.2.1 = 0 → d = solidRow 0 ∨ d = solidRow 1) ∧
      (d.2.1 = 2 ^ 168 → d = solidRow 2 ∨ d = solidRow 71) := by
  have h := List.all_eq_true.1 square_check d hd
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  refine ⟨h1,h2,h3,h4,?_,?_,?_,?_⟩
  · intro e; rcases h5 with (h5 | h5) | h5
    · exact absurd e h5
    · exact Or.inl h5
    · exact Or.inr h5
  · intro e; rcases h6 with (h6 | h6) | h6
    · exact absurd e h6
    · exact Or.inl h6
    · exact Or.inr h6
  · intro e; rcases h7 with (h7 | h7) | h7
    · exact absurd e h7
    · exact Or.inl h7
    · exact Or.inr h7
  · intro e; rcases h8 with (h8 | h8) | h8
    · exact absurd e h8
    · exact Or.inl h8
    · exact Or.inr h8
theorem side_case {s: ℝ} {x: E3} (hx: x ∈ convexHull ℝ (squeezed solid e₃ s: Set E3))
    (n: E3) (c: ℝ) {F: ℕ × ℕ × ℕ} (hF: F ∈ solidFaces)
    (hle: ∀ d ∈ solidTable,inner ℝ n (sqp s d) ≤ c)
    (heq: ∀ d ∈ solidTable,inner ℝ n (sqp s d) = c → sqp s d ∈ faceSet s F)
    (hc: c ≤ inner ℝ n x): ∃ F ∈ solidFaces,x ∈ convexHull ℝ (faceSet s F: Set E3) := by
  refine ⟨F,hF,mem_convexHull_of_filter_subset ?_ ?_ hx hc⟩
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := (mem_squeezed_iff p).1 hp
    exact hle d hd
  · intro p hp he
    obtain ⟨d,hd,rfl⟩ := (mem_squeezed_iff p).1 hp
    exact heq d hd he
theorem sqp_mem_faceSet {s: ℝ} {d: ℤ × ℤ × ℤ} {F: ℕ × ℕ × ℕ}
    (h: d = solidRow F.1 ∨ d = solidRow F.2.1 ∨ d = solidRow F.2.2): sqp s d ∈ faceSet s F := by
  rw [mem_faceSet]
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
theorem frontier_mem_listed {s: ℝ} (hs: 0 < s) {x: E3}
    (hx: x ∈ frontier (convexHull ℝ (squeezed solid e₃ s: Set E3))) :
    ∃ F ∈ solidFaces,x ∈ convexHull ℝ (faceSet s F: Set E3) := by
  have hxc := frontier_subset_convexHull _ hx
  obtain ⟨hA,hB,hD,hC,hBD⟩ := side_faces
  by_cases hF: ∃ F ∈ solidFaces,cF F ≤ inner ℝ (NF s F) x
  · obtain ⟨F,hF,hc⟩ := hF
    exact ⟨F,hF,mem_convexHull_of_filter_subset (listed_le hs.ne' hF) (listed_mem hs.ne' hF)
      hxc hc⟩
  push Not at hF
  by_cases h0: x 0 ≤ 0
  · refine side_case hxc (mk3 (-1) 0 0) 0 hA ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3,sqp_apply0]
      have := (square_facts hd).1
      have: (0: ℝ) ≤ d.1 := by exact_mod_cast this
      have: (0: ℝ) ≤ d.1 / 2 ^ 168 := by positivity
      linarith
    · intro d hd he
      rw [inner_mk3,sqp_apply0] at he
      have: (d.1: ℝ) = 0 := by
        have: (d.1: ℝ) / 2 ^ 168 = 0 := by linarith
        simpa using this
      have := (square_facts hd).2.2.2.2.1 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  by_cases h0' : 1 ≤ x 0
  · refine side_case hxc (mk3 1 0 0) 1 hB ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3,sqp_apply0]
      have := (square_facts hd).2.1
      have: (d.1: ℝ) ≤ 2 ^ 168 := by exact_mod_cast this
      have: (d.1: ℝ) / 2 ^ 168 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
      linarith
    · intro d hd he
      rw [inner_mk3,sqp_apply0] at he
      have: (d.1: ℝ) = 2 ^ 168 := by
        have: (d.1: ℝ) / 2 ^ 168 = 1 := by linarith
        field_simp at this; exact this
      have := (square_facts hd).2.2.2.2.2.1 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  by_cases h1: x 1 ≤ 0
  · refine side_case hxc (mk3 0 (-1) 0) 0 hD ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3,sqp_apply1]
      have := (square_facts hd).2.2.1
      have: (0: ℝ) ≤ d.2.1 := by exact_mod_cast this
      have: (0: ℝ) ≤ d.2.1 / 2 ^ 168 := by positivity
      linarith
    · intro d hd he
      rw [inner_mk3,sqp_apply1] at he
      have: (d.2.1: ℝ) = 0 := by
        have: (d.2.1: ℝ) / 2 ^ 168 = 0 := by linarith
        simpa using this
      have := (square_facts hd).2.2.2.2.2.2.1 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  by_cases h1' : 1 ≤ x 1
  · refine side_case hxc (mk3 0 1 0) 1 hC ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3,sqp_apply1]
      have := (square_facts hd).2.2.2.1
      have: (d.2.1: ℝ) ≤ 2 ^ 168 := by exact_mod_cast this
      have: (d.2.1: ℝ) / 2 ^ 168 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
      linarith
    · intro d hd he
      rw [inner_mk3,sqp_apply1] at he
      have: (d.2.1: ℝ) = 2 ^ 168 := by
        have: (d.2.1: ℝ) / 2 ^ 168 = 1 := by linarith
        field_simp at this; exact this
      have := (square_facts hd).2.2.2.2.2.2.2 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  push Not at h0 h0' h1 h1'
  exact absurd (mem_interior_of_strict hs h0 h0' h1 h1' hF) hx.2
theorem squeezed_extreme {s: ℝ} (hs: 0 < s) :
    ∀ p ∈ squeezed solid e₃ s,p ∈ (convexHull ℝ (squeezed solid e₃ s: Set E3)).extremePoints ℝ := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := (mem_squeezed_iff p).1 hp
  obtain ⟨i,hi,rfl⟩ := (mem_solidTable_iff d).1 hd
  obtain ⟨⟨F,G,H⟩,hc⟩ := vertexCert_ok i hi
  simp only [vcOK,Bool.and_eq_true,List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨hF,hG⟩,hH⟩,iF⟩,iG⟩,iH⟩,hv⟩ := hc
  rw [tmemB_iff] at iF iG iH
  have hvF: solidRow i ∈ vals F := by
    rw [mem_vals]; rcases iF with rfl | rfl | rfl <;> simp
  have hvG: solidRow i ∈ vals G := by
    rw [mem_vals]; rcases iG with rfl | rfl | rfl <;> simp
  have hvH: solidRow i ∈ vals H := by
    rw [mem_vals]; rcases iH with rfl | rfl | rfl <;> simp
  have hv' : ∀ u ∈ vals F,u ∈ vals G → u ∈ vals H → u = solidRow i := by
    intro u hu hG' hH'
    have := List.all_eq_true.1 hv u hu
    simp only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at this
    rcases this with (h | h) | h
    · simp at h; exact absurd hG' h
    · simp at h; exact absurd hH' h
    · exact h
  apply mem_extremePoints_of_max hp (NF s F + NF s G + NF s H)
  intro q hq hne
  obtain ⟨d',hd',rfl⟩ := (mem_squeezed_iff q).1 hq
  simp only [inner_add_left,inner_NF_sqp hs.ne']
  rw [lin_eq_of_mem_vals F hvF,lin_eq_of_mem_vals G hvG,lin_eq_of_mem_vals H hvH]
  have l1 := lin_le hF hd'
  have l2 := lin_le hG hd'
  have l3 := lin_le hH hd'
  have: lin F d' + lin G d' + lin H d' < nOff F + nOff G + nOff H := by
    by_cases a: d' ∈ vals F
    · by_cases b: d' ∈ vals G
      · by_cases c: d' ∈ vals H
        · exact absurd (by rw [hv' d' a b c]) hne
        · have := lin_lt_of_not_mem_vals hH hd' c; omega
      · have := lin_lt_of_not_mem_vals hG hd' b; omega
    · have := lin_lt_of_not_mem_vals hF hd' a; omega
  exact_mod_cast this
theorem squeezed_interior_nonempty {s: ℝ} (hs: 0 < s) :
    (interior (convexHull ℝ (squeezed solid e₃ s: Set E3))).Nonempty := by
  refine ⟨sqp s (2 ^ 167,2 ^ 167,2 ^ 310),mem_interior_of_strict hs ?_ ?_ ?_ ?_ ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro F hF
    rw [inner_NF_sqp hs.ne',cF]
    have := List.all_eq_true.1 interior_check F hF
    simp only [below,decide_eq_true_eq] at this
    exact_mod_cast this
theorem geom_squeezed_isTriangulatedPolytope {s: ℝ} (hs: 0 < s) :
    IsTriangulatedPolytope (squeezed solid e₃ s) := by
  refine ⟨squeezed_extreme hs,squeezed_interior_nonempty hs,?_⟩
  intro x hx
  obtain ⟨F,hF,hxF⟩ := frontier_mem_listed hs hx
  exact ⟨_,listed_isFace hs.ne' hF,hxF⟩
theorem isFace_normal_ne {S T: Finset E3} (hST: T.card < S.card) (hTne: T.Nonempty) {n: E3}
    {c: ℝ} (hT: ∀ p ∈ T,inner ℝ n p = c) (hS: ∀ p ∈ S,p ∉ T → inner ℝ n p < c): n ≠ 0 := by
  rintro rfl
  obtain ⟨p,hp,hpT⟩ := Finset.exists_mem_notMem_of_card_lt_card hST
  have h1 := hS p hp hpT
  obtain ⟨a,ha⟩ := hTne
  have := hT a ha
  simp at this h1
  linarith
theorem isFace_le {S T: Finset E3} {n: E3} {c: ℝ} (hT: ∀ p ∈ T,inner ℝ n p = c)
    (hS: ∀ p ∈ S,p ∉ T → inner ℝ n p < c): ∀ p ∈ S,inner ℝ n p ≤ c := by
  intro p hp
  by_cases h: p ∈ T
  · exact (hT p h).le
  · exact (hS p hp h).le
theorem face_hull_frontier {S T: Finset E3} (hTS: T ⊆ S) (hST: T.card < S.card)
    (hTne: T.Nonempty) {n: E3}
    {c: ℝ} (hT: ∀ p ∈ T,inner ℝ n p = c) (hS: ∀ p ∈ S,p ∉ T → inner ℝ n p < c) {x: E3}
    (hx: x ∈ convexHull ℝ (T: Set E3)): x ∈ frontier (convexHull ℝ (S: Set E3)) := by
  have hn := isFace_normal_ne hST hTne hT hS
  have hxS: x ∈ convexHull ℝ (S: Set E3) := convexHull_mono (by exact_mod_cast hTS) hx
  refine mem_frontier_of_not_interior hxS (not_mem_interior_of_max (c := c) hn ?_ ?_)
  · intro y hy
    exact inner_le_of_mem_convexHull (fun p hp => isFace_le hT hS p hp) hy
  · exact (inner_eq_of_mem_convexHull hT hx).ge
theorem isFace_eq_listed {s: ℝ} (hs: 0 < s) {T: Finset E3}
    (hT: IsFace (squeezed solid e₃ s) T): ∃ F ∈ solidFaces,faceSet s F = T := by
  obtain ⟨hTS,hcard,n,c,hTc,hSc⟩ := hT
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := Finset.card_eq_three.1 hcard
  have hlt: ({a,b,d}: Finset E3).card < (squeezed solid e₃ s).card := by
    rw [hcard,squeezed_card hs]; norm_num
  set g: E3 := (1 / 3: ℝ) • a + (1 / 3: ℝ) • b + (1 / 3: ℝ) • d with hg
  have hgT: g ∈ convexHull ℝ (({a,b,d}: Finset E3): Set E3) :=
    combo3_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hgf := face_hull_frontier hTS hlt (by simp) hTc hSc hgT
  obtain ⟨F,hF,hgF⟩ := frontier_mem_listed hs hgf
  have he := inner_eq_of_mem_convexHull (listed_eq hs.ne' F) hgF
  have haS: a ∈ squeezed solid e₃ s := hTS (by simp)
  have hbS: b ∈ squeezed solid e₃ s := hTS (by simp)
  have hdS: d ∈ squeezed solid e₃ s := hTS (by simp)
  have la := listed_le hs.ne' hF a haS
  have lb := listed_le hs.ne' hF b hbS
  have ld := listed_le hs.ne' hF d hdS
  rw [hg,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    inner_smul_right] at he
  have ea: inner ℝ (NF s F) a = cF F := by linarith
  have eb: inner ℝ (NF s F) b = cF F := by linarith
  have ed: inner ℝ (NF s F) d = cF F := by linarith
  refine ⟨F,hF,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact listed_mem hs.ne' hF _ haS ea
    · exact listed_mem hs.ne' hF _ hbS eb
    · exact listed_mem hs.ne' hF _ hdS ed
  · rw [faceSet_card hs.ne' hF,hcard]
theorem geom_faces_squeezed {s: ℝ} (hs: 0 < s): faces (squeezed solid e₃ s) = allFaces s := by
  ext T
  simp only [faces,allFaces,Finset.mem_filter,Finset.mem_powerset,List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨-,hT⟩
    exact isFace_eq_listed hs hT
  · rintro ⟨F,hF,rfl⟩
    exact ⟨faceSet_subset hF,listed_isFace hs.ne' hF⟩
end FlatDurer
namespace FlatDurer
namespace Reduction
def ShareEdge (A B: Finset E3): Prop := ∃ p q,p ≠ q ∧ p ∈ A ∧ q ∈ A ∧ p ∈ B ∧ q ∈ B
theorem ShareEdge.symm {A B: Finset E3} (h: ShareEdge A B): ShareEdge B A := by
  obtain ⟨p,q,hpq,h1,h2,h3,h4⟩ := h
  exact ⟨p,q,hpq,h3,h4,h1,h2⟩
theorem rtg_symm {α: Type*} {R: α → α → Prop} (hR: ∀ a b,R a b → R b a) {a b: α}
    (h: Relation.ReflTransGen R a b): Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih
def goodTri (N: ℕ) (f: ℕ × ℕ × ℕ): Bool :=
  decide (f.1 < N) && decide (f.2.1 < N) && decide (f.2.2 < N) && f.1 != f.2.1
theorem goodTri_spec {N: ℕ} {f: ℕ × ℕ × ℕ} (h: goodTri N f = true) :
    f.1 < N ∧ f.2.1 < N ∧ f.2.2 < N ∧ f.1 ≠ f.2.1 := by
  simp only [goodTri,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem tmem_lt {N: ℕ} {f: ℕ × ℕ × ℕ} (h: goodTri N f = true) {u: ℕ} (hu: tmem u f) :
    u < N := by
  obtain ⟨h1,h2,h3,-⟩ := goodTri_spec h
  rcases hu with rfl | rfl | rfl <;> assumption
end Reduction
end FlatDurer
namespace FlatDurer
namespace Reduction
def tetraCorners: List ℕ := [0,1,2,71]
def interList: List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((0,8,1),(1,145,0)),((0,2,3),(2,0,213)),((0,149,71),(0,71,217)),
   ((1,12,2),(1,2,81)),((71,1,77),(1,71,140)),((71,72,2),(2,208,71))]
end Reduction
end FlatDurer
namespace FlatDurer
namespace Reduction
theorem templateFaces_good: templateFaces.all (goodTri 71) = true := by decide +kernel
theorem solidFaces_good: solidFaces.all (goodTri 276) = true := by decide +kernel
theorem cellIndex_ok :
    ((List.range 4).all fun k => (List.range 71).all fun u => decide (cellIndex k u < 276) &&
      (List.range 71).all fun v => u == v || cellIndex k u != cellIndex k v) = true := by
  decide +kernel
theorem cellIndex_cross :
    ((List.range 4).all fun k => (List.range 4).all fun k' => k == k' ||
      (List.range 71).all fun u => (List.range 71).all fun u' =>
        cellIndex k u != cellIndex k' u' ||
          (decide (u < 3) && tetraCorners.contains (cellIndex k u))) = true := by
  decide +kernel
theorem templateFaces_interior :
    templateFaces.all (fun f => decide (3 ≤ f.1) || decide (3 ≤ f.2.1) || decide (3 ≤ f.2.2)) =
      true := by decide +kernel
theorem templateFaces_distinct :
    (templateFaces.all fun b => templateFaces.all fun b' =>
      b == b' || !(tmemB b.1 b' && tmemB b.2.1 b' && tmemB b.2.2 b')) = true := by decide +kernel
def edgeLeTwo (a: ℕ × ℕ × ℕ): Bool :=
  [(a.1,a.2.1),(a.2.1,a.2.2),(a.2.2,a.1)].all fun e =>
    decide ((templateFaces.filter fun g => tmemB e.1 g && tmemB e.2 g).length ≤ 2)
theorem templateEdge_le_two_0: (templateFaces.take 70).all edgeLeTwo = true := by decide +kernel
theorem templateEdge_le_two_1: (templateFaces.drop 70).all edgeLeTwo = true := by decide +kernel
theorem templateEdge_le_two: templateFaces.all edgeLeTwo = true := by
  rw [← List.take_append_drop 70 templateFaces,List.all_append,templateEdge_le_two_0,
    templateEdge_le_two_1]
  rfl
theorem tetraEdge_faces :
    (tetraCorners.all fun i => tetraCorners.all fun j => i == j ||
      (let L := solidFaces.filter fun f => tmemB i f && tmemB j f
       L.all fun f => L.all fun g =>
         f == g || interList.contains (f,g) || interList.contains (g,f))) = true := by
  decide +kernel
end Reduction
end FlatDurer
namespace FlatDurer
namespace Reduction
open Relation
theorem eqvGen_add_edge {α: Type*} (r: α → α → Prop) (x y: α) {a b: α}
    (h: EqvGen (fun a b => r a b ∨ (a = x ∧ b = y)) a b) :
    EqvGen r a b ∨ (EqvGen r a x ∧ EqvGen r b y) ∨ (EqvGen r a y ∧ EqvGen r b x) := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨rfl,rfl⟩
    · exact Or.inl (EqvGen.rel _ _ h)
    · exact Or.inr (Or.inl ⟨EqvGen.refl _,EqvGen.refl _⟩)
  | refl a => exact Or.inl (EqvGen.refl _)
  | symm a b _ ih =>
    rcases ih with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl (EqvGen.symm _ _ h)
    · exact Or.inr (Or.inr ⟨h2,h1⟩)
    · exact Or.inr (Or.inl ⟨h2,h1⟩)
  | trans a b c _ _ ih1 ih2 =>
    have T := fun {u v w: α} (h1: EqvGen r u v) (h2: EqvGen r v w) => EqvGen.trans _ _ _ h1 h2
    have S := fun {u v: α} (h: EqvGen r u v) => EqvGen.symm _ _ h
    rcases ih1 with h | ⟨ax,by'⟩ | ⟨ay,bx⟩ <;> rcases ih2 with h' | ⟨bx',cy⟩ | ⟨by'',cx⟩
    · exact Or.inl (T h h')
    · exact Or.inr (Or.inl ⟨T h bx',cy⟩)
    · exact Or.inr (Or.inr ⟨T h by'',cx⟩)
    · exact Or.inr (Or.inl ⟨ax,T (S h') by'⟩)
    · exact Or.inl (T ax (T (S bx') (T by' (S cy))))
    · exact Or.inl (T ax (S cx))
    · exact Or.inr (Or.inr ⟨ay,T (S h') bx⟩)
    · exact Or.inl (T ay (S cy))
    · exact Or.inl (T ay (T (S by'') (T bx (S cx))))
theorem exists_reps {α: Type*} [DecidableEq α] (V: Set α) (x0: α) :
    ∀ (P: List (α × α)) (r: α → α → Prop),
      (∀ x ∈ V,EqvGen (fun a b => r a b ∨ (a,b) ∈ P) x x0) →
      ∃ S: Finset α,S.card ≤ P.length + 1 ∧ ∀ x ∈ V,∃ w ∈ S,EqvGen r x w := by
  intro P
  induction P with
  | nil =>
    intro r hV
    refine ⟨{x0},by simp,fun x hx => ⟨x0,Finset.mem_singleton_self _,?_⟩⟩
    exact EqvGen.mono (fun a b h => h.resolve_right (List.not_mem_nil)) _ _ (hV x hx)
  | cons e P ih =>
    intro r hV
    obtain ⟨x,y⟩ := e
    obtain ⟨S1,hS1,hS1V⟩ := ih (fun a b => r a b ∨ (a = x ∧ b = y)) (by
      intro z hz
      refine EqvGen.mono ?_ _ _ (hV z hz)
      intro a b h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (Or.inr (Prod.mk.inj h))
        · exact Or.inr h)
    by_cases hc: ∃ w ∈ S1,EqvGen r w y
    · refine ⟨insert x S1,?_,?_⟩
      · calc (insert x S1).card ≤ S1.card + 1 := Finset.card_insert_le _ _
          _ ≤ (P.length + 1) + 1 := by omega
          _ = ((x,y) :: P).length + 1 := by simp
      · intro z hz
        obtain ⟨w1,hw1,hzw⟩ := hS1V z hz
        rcases eqvGen_add_edge r x y hzw with h | ⟨h1,-⟩ | ⟨h1,-⟩
        · exact ⟨w1,Finset.mem_insert_of_mem hw1,h⟩
        · exact ⟨x,Finset.mem_insert_self _ _,h1⟩
        · obtain ⟨w,hw,hwy⟩ := hc
          exact ⟨w,Finset.mem_insert_of_mem hw,EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ hwy)⟩
    · refine ⟨insert y S1,?_,?_⟩
      · calc (insert y S1).card ≤ S1.card + 1 := Finset.card_insert_le _ _
          _ ≤ (P.length + 1) + 1 := by omega
          _ = ((x,y) :: P).length + 1 := by simp
      · intro z hz
        obtain ⟨w1,hw1,hzw⟩ := hS1V z hz
        rcases eqvGen_add_edge r x y hzw with h | ⟨-,h2⟩ | ⟨h1,-⟩
        · exact ⟨w1,Finset.mem_insert_of_mem hw1,h⟩
        · exact absurd ⟨w1,hw1,h2⟩ hc
        · exact ⟨y,Finset.mem_insert_self _ _,h1⟩
end Reduction
end FlatDurer
namespace FlatDurer
namespace Reduction
theorem allDistinct_nodup {α: Type} [BEq α] [LawfulBEq α] :
    ∀ l: List α,allDistinct l = true → l.Nodup
  | [],_ => List.nodup_nil
  | a :: l,h => by
    simp only [allDistinct,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_,allDistinct_nodup l h.2⟩
    have := List.contains_iff_mem.mpr ha
    rw [h.1] at this
    exact Bool.false_ne_true this
theorem squeeze_e3_apply (s: ℝ) (x: E3) (i: Fin 3) :
    squeeze e₃ s x i = if i = 2 then s * x i else x i := by
  have he: inner ℝ e₃ x = x 2 := by
    simp [e₃,EuclideanSpace.inner_single_left]
  simp only [squeeze,he]
  fin_cases i <;> simp [e₃]
  ring
theorem rowPoint_apply (r: ℤ × ℤ × ℤ) :
    rowPoint r 0 = (r.1: ℝ) / 2 ^ 168 ∧ rowPoint r 1 = (r.2.1: ℝ) / 2 ^ 168 ∧
      rowPoint r 2 = (r.2.2: ℝ) / 2 ^ 312 := by
  simp [rowPoint]
theorem red_solidPoint_injOn {s: ℝ} (hs: 0 < s) {i j: ℕ} (hi: i < 276) (hj: j < 276)
    (h: solidPoint s i = solidPoint s j): i = j := by
  have h0 := congrArg (fun v: E3 => v 0) h
  have h1 := congrArg (fun v: E3 => v 1) h
  have h2 := congrArg (fun v: E3 => v 2) h
  simp only [solidPoint,squeeze_e3_apply] at h0 h1 h2
  simp only [Fin.reduceEq,ite_false,ite_true] at h0 h1 h2
  obtain ⟨a0,a1,a2⟩ := rowPoint_apply (solidRow i)
  obtain ⟨b0,b1,b2⟩ := rowPoint_apply (solidRow j)
  rw [a0,b0] at h0
  rw [a1,b1] at h1
  rw [a2,b2] at h2
  have e0: (solidRow i).1 = (solidRow j).1 := by
    have: ((solidRow i).1: ℝ) = (solidRow j).1 := by
      exact (div_left_inj' (by positivity: (2: ℝ) ^ 168 ≠ 0)).mp h0
    exact_mod_cast this
  have e1: (solidRow i).2.1 = (solidRow j).2.1 := by
    have: ((solidRow i).2.1: ℝ) = (solidRow j).2.1 :=
      (div_left_inj' (by positivity: (2: ℝ) ^ 168 ≠ 0)).mp h1
    exact_mod_cast this
  have e2: (solidRow i).2.2 = (solidRow j).2.2 := by
    have h2' := mul_left_cancel₀ hs.ne' h2
    have: ((solidRow i).2.2: ℝ) = (solidRow j).2.2 :=
      (div_left_inj' (by positivity: (2: ℝ) ^ 312 ≠ 0)).mp h2'
    exact_mod_cast this
  have hrow: solidRow i = solidRow j := Prod.ext e0 (Prod.ext e1 e2)
  have hnd := allDistinct_nodup solidTable solidTable_distinct
  have hlen := solidTable_length
  simp only [solidRow,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hlen ▸ hi: i < _),
    List.getElem?_eq_getElem (hlen ▸ hj: j < _),Option.getD_some] at hrow
  exact (hnd.getElem_inj_iff).mp hrow
end Reduction
end FlatDurer
namespace FlatDurer
namespace Reduction
open Relation
theorem mem_faceSet {s: ℝ} {f: ℕ × ℕ × ℕ} {x: E3} :
    x ∈ faceSet s f ↔ x = solidPoint s f.1 ∨ x = solidPoint s f.2.1 ∨ x = solidPoint s f.2.2 := by
  simp [faceSet]
theorem mem_cellFaceSet {k: ℕ} {s: ℝ} {f: ℕ × ℕ × ℕ} {x: E3} :
    x ∈ cellFaceSet k s f ↔ x = solidPoint s (cellIndex k f.1) ∨
      x = solidPoint s (cellIndex k f.2.1) ∨ x = solidPoint s (cellIndex k f.2.2) := by
  simp [cellFaceSet]
theorem mem_cellFaces {k: ℕ} {s: ℝ} {T: Finset E3} :
    T ∈ cellFaces k s ↔ ∃ f ∈ templateFaces,cellFaceSet k s f = T := by
  simp [cellFaces]
theorem mem_allFaces {s: ℝ} {T: Finset E3} :
    T ∈ allFaces s ↔ ∃ f ∈ solidFaces,faceSet s f = T := by
  simp [allFaces]
theorem cellFaceSet_mem {k: ℕ} {s: ℝ} {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    cellFaceSet k s f ∈ cellFaces k s :=
  mem_cellFaces.mpr ⟨f,hf,rfl⟩
theorem tF_good {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces): goodTri 71 f = true :=
  List.all_eq_true.mp templateFaces_good f hf
theorem sF_good {f: ℕ × ℕ × ℕ} (hf: f ∈ solidFaces): goodTri 276 f = true :=
  List.all_eq_true.mp solidFaces_good f hf
theorem cellIndex_lt {k u: ℕ} (hk: k < 4) (hu: u < 71): cellIndex k u < 276 := by
  have h := List.all_eq_true.mp cellIndex_ok k (List.mem_range.mpr hk)
  have h := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1
theorem cellIndex_inj {k u v: ℕ} (hk: k < 4) (hu: u < 71) (hv: v < 71)
    (h: cellIndex k u = cellIndex k v): u = v := by
  have h1 := List.all_eq_true.mp cellIndex_ok k (List.mem_range.mpr hk)
  have h1 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true] at h1
  have h1 := List.all_eq_true.mp h1.2 v (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ne_eq] at h1
  tauto
theorem cellIndex_cross' {k k' u u' : ℕ} (hk: k < 4) (hk' : k' < 4) (hu: u < 71) (hu' : u' < 71)
    (hne: k ≠ k') (h: cellIndex k u = cellIndex k' u') :
    u < 3 ∧ cellIndex k u ∈ tetraCorners := by
  have h1 := List.all_eq_true.mp cellIndex_cross k (List.mem_range.mpr hk)
  have h1 := List.all_eq_true.mp h1 k' (List.mem_range.mpr hk')
  simp only [Bool.or_eq_true,beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hne
  have h1 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  have h1 := List.all_eq_true.mp h1 u' (List.mem_range.mpr hu')
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq,
    List.contains_iff_mem] at h1
  rcases h1 with h1 | h1
  · exact absurd h h1
  · exact h1
theorem cellPoint_inj {s: ℝ} (hs: 0 < s) {k u v: ℕ} (hk: k < 4) (hu: u < 71) (hv: v < 71)
    (h: solidPoint s (cellIndex k u) = solidPoint s (cellIndex k v)): u = v :=
  cellIndex_inj hk hu hv (red_solidPoint_injOn hs (cellIndex_lt hk hu) (cellIndex_lt hk hv) h)
theorem point_of_cellFaceSet {k: ℕ} {s: ℝ} {f: ℕ × ℕ × ℕ} {x: E3} (h: x ∈ cellFaceSet k s f) :
    ∃ u,tmem u f ∧ x = solidPoint s (cellIndex k u) := by
  rw [mem_cellFaceSet] at h
  rcases h with h | h | h
  · exact ⟨_,Or.inl rfl,h⟩
  · exact ⟨_,Or.inr (Or.inl rfl),h⟩
  · exact ⟨_,Or.inr (Or.inr rfl),h⟩
theorem point_mem_cellFaceSet {k: ℕ} {s: ℝ} {f: ℕ × ℕ × ℕ} {u: ℕ} (hu: tmem u f) :
    solidPoint s (cellIndex k u) ∈ cellFaceSet k s f := by
  rw [mem_cellFaceSet]
  rcases hu with rfl | rfl | rfl <;> simp
theorem tmem_of_point {s: ℝ} (hs: 0 < s) {k: ℕ} (hk: k < 4) {f: ℕ × ℕ × ℕ}
    (hf: f ∈ templateFaces) {u: ℕ} (hu: u < 71)
    (h: solidPoint s (cellIndex k u) ∈ cellFaceSet k s f): tmem u f := by
  obtain ⟨h1,h2,h3,-⟩ := goodTri_spec (tF_good hf)
  rw [mem_cellFaceSet] at h
  rcases h with h | h | h
  · exact Or.inl (cellPoint_inj hs hk hu h1 h)
  · exact Or.inr (Or.inl (cellPoint_inj hs hk hu h2 h))
  · exact Or.inr (Or.inr (cellPoint_inj hs hk hu h3 h))
theorem tmem_of_facePoint {s: ℝ} (hs: 0 < s) {f: ℕ × ℕ × ℕ} (hf: f ∈ solidFaces) {i: ℕ}
    (hi: i < 276) (h: solidPoint s i ∈ faceSet s f): tmem i f := by
  obtain ⟨h1,h2,h3,-⟩ := goodTri_spec (sF_good hf)
  rw [mem_faceSet] at h
  rcases h with h | h | h
  · exact Or.inl (red_solidPoint_injOn hs hi h1 h)
  · exact Or.inr (Or.inl (red_solidPoint_injOn hs hi h2 h))
  · exact Or.inr (Or.inr (red_solidPoint_injOn hs hi h3 h))
theorem cellFaceSet_inj {s: ℝ} (hs: 0 < s) {k: ℕ} (hk: k < 4) {a b: ℕ × ℕ × ℕ}
    (ha: a ∈ templateFaces) (hb: b ∈ templateFaces) (h: cellFaceSet k s a = cellFaceSet k s b) :
    a = b := by
  have hc: ∀ u,tmem u a → tmem u b := fun u hu =>
    tmem_of_point hs hk hb (tmem_lt (tF_good ha) hu) (h ▸ point_mem_cellFaceSet hu)
  have h1 := List.all_eq_true.mp templateFaces_distinct a ha
  have h1 := List.all_eq_true.mp h1 b hb
  by_contra hne
  have h3: (tmemB a.1 b && tmemB a.2.1 b && tmemB a.2.2 b) = true := by
    simp only [Bool.and_eq_true,tmemB_iff]
    exact ⟨⟨hc _ (Or.inl rfl),hc _ (Or.inr (Or.inl rfl))⟩,hc _ (Or.inr (Or.inr rfl))⟩
  rw [h3] at h1
  simp [hne] at h1
theorem three_le_length {α: Type*} [DecidableEq α] {l: List α} {x y z: α} (hx: x ∈ l)
    (hy: y ∈ l) (hz: z ∈ l) (hxy: x ≠ y) (hxz: x ≠ z) (hyz: y ≠ z): 3 ≤ l.length := by
  have hsub: ({x,y,z}: Finset α) ⊆ l.toFinset := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simpa
  have h3: ({x,y,z}: Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem,Finset.card_pair hyz]
    simp [hxy,hxz]
  calc 3 = ({x,y,z}: Finset α).card := h3.symm
    _ ≤ l.toFinset.card := Finset.card_le_card hsub
    _ ≤ l.length := List.toFinset_card_le l
theorem edge_faces_le {u v: ℕ} (huv: u ≠ v) {a: ℕ × ℕ × ℕ} (ha: a ∈ templateFaces)
    (hua: tmem u a) (hva: tmem v a) :
    (templateFaces.filter fun g => tmemB u g && tmemB v g).length ≤ 2 := by
  have h := List.all_eq_true.mp templateEdge_le_two a ha
  simp only [edgeLeTwo,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3⟩ := h
  have hsw: ∀ x y: ℕ,(templateFaces.filter fun g => tmemB x g && tmemB y g) =
      (templateFaces.filter fun g => tmemB y g && tmemB x g) := fun x y =>
    List.filter_congr fun g _ => Bool.and_comm _ _
  rcases hua with rfl | rfl | rfl <;> rcases hva with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl huv
    | assumption
    | (rwa [hsw])
theorem edge_two {u v: ℕ} (huv: u ≠ v) {a b c: ℕ × ℕ × ℕ} (ha: a ∈ templateFaces)
    (hb: b ∈ templateFaces) (hc: c ∈ templateFaces) (hua: tmem u a) (hva: tmem v a)
    (hub: tmem u b) (hvb: tmem v b) (huc: tmem u c) (hvc: tmem v c) (hab: a ≠ b) :
    c = a ∨ c = b := by
  by_contra h
  push Not at h
  have hmem: ∀ g ∈ templateFaces,tmem u g → tmem v g →
      g ∈ templateFaces.filter fun g => tmemB u g && tmemB v g := by
    intro g hg h1 h2
    exact List.mem_filter.mpr ⟨hg,by simp [tmemB_iff,h1,h2]⟩
  have := three_le_length (hmem a ha hua hva) (hmem b hb hub hvb) (hmem c hc huc hvc) hab
    (Ne.symm h.1) (Ne.symm h.2)
  have := edge_faces_le huv ha hua hva
  omega
theorem hinged_symm {φ: Finset E3 → E3 → E2} {A B: Finset E3} (h: Hinged φ A B) :
    Hinged φ B A := by
  obtain ⟨p,q,hpq,h1,h2,h3,h4,e1,e2⟩ := h
  exact ⟨p,q,hpq,h3,h4,h1,h2,e1.symm,e2.symm⟩
theorem red_facesConnected_of_isConnected (k: ℕ) (hk: k < 4) {s: ℝ} (hs0: 0 < s)
    (φ: Finset E3 → E3 → E2) (hcon: IsConnected (cellFaces k s) φ) :
    FacesConnectedBy (fun u v => HingedCellEdge k s φ u v) := by
  intro f hf g hg
  let Rt := fun a b => a ∈ templateFaces ∧ b ∈ templateFaces ∧
    ∃ u v,u ≠ v ∧ tmem u a ∧ tmem v a ∧ tmem u b ∧ tmem v b ∧ HingedCellEdge k s φ u v
  have step: ∀ c ∈ templateFaces,∀ b ∈ templateFaces,
      Hinged φ (cellFaceSet k s c) (cellFaceSet k s b) → ReflTransGen Rt c b := by
    intro c hc b hb hh
    by_cases hcb: c = b
    · rw [hcb]
    have hh' := hh
    obtain ⟨p,q,hpq,hpc,hqc,hpb,hqb,-,-⟩ := hh'
    obtain ⟨u,huc,rfl⟩ := point_of_cellFaceSet hpc
    obtain ⟨v,hvc,rfl⟩ := point_of_cellFaceSet hqc
    have hu := tmem_lt (tF_good hc) huc
    have hv := tmem_lt (tF_good hc) hvc
    have hub := tmem_of_point hs0 hk hb hu hpb
    have hvb := tmem_of_point hs0 hk hb hv hqb
    have huv: u ≠ v := by rintro rfl; exact hpq rfl
    refine ReflTransGen.single ⟨hc,hb,u,v,huv,huc,hvc,hub,hvb,?_⟩
    intro f' hf' g' hg' hfg hu1 hv1 hu2 hv2
    rcases edge_two huv hc hb hf' huc hvc hub hvb hu1 hv1 hcb with rfl | rfl <;>
    rcases edge_two huv hc hb hg' huc hvc hub hvb hu2 hv2 hcb with rfl | rfl
    · exact absurd rfl hfg
    · exact hh
    · exact hinged_symm hh
    · exact absurd rfl hfg
  have main: ∀ B,ReflTransGen (fun A B => A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ Hinged φ A B)
      (cellFaceSet k s f) B → ∀ b ∈ templateFaces,B = cellFaceSet k s b → ReflTransGen Rt f b := by
    intro B h
    induction h with
    | refl =>
      intro b hb hB
      obtain rfl := cellFaceSet_inj hs0 hk hf hb hB
      exact .refl
    | @tail C D _ hCD ih =>
      intro b hb hD
      obtain ⟨c,hc,rfl⟩ := mem_cellFaces.mp hCD.1
      have h2 := hCD.2.2
      rw [hD] at h2
      exact (ih c hc rfl).trans (step c hc b hb h2)
  exact main _ (hcon _ (cellFaceSet_mem hf) _ (cellFaceSet_mem hg)) g hg rfl
theorem faceSet_perm (s: ℝ) (k: ℕ) (a: ℕ × ℕ × ℕ) :
    faceSet s (cellIndex k a.1,cellIndex k a.2.2,cellIndex k a.2.1) = cellFaceSet k s a := by
  ext x
  simp only [mem_faceSet,mem_cellFaceSet]
  tauto
theorem faceSet_cell (s: ℝ) (k: ℕ) (a: ℕ × ℕ × ℕ) :
    faceSet s (cellIndex k a.1,cellIndex k a.2.1,cellIndex k a.2.2) = cellFaceSet k s a := by
  ext x
  simp only [mem_faceSet,mem_cellFaceSet]
theorem red_allFaces_eq_cells (s: ℝ) :
    allFaces s = cellFaces 0 s ∪ cellFaces 1 s ∪ cellFaces 2 s ∪ cellFaces 3 s := by
  ext T
  simp only [Finset.mem_union,mem_allFaces,mem_cellFaces]
  rw [solidFaces_eq_expand]
  simp only [expandFaces,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨f,(((⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩),rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨a,ha,(faceSet_perm s 0 a).symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a,ha,(faceSet_cell s 1 a).symm⟩))
    · exact Or.inl (Or.inr ⟨a,ha,(faceSet_perm s 2 a).symm⟩)
    · exact Or.inr ⟨a,ha,(faceSet_cell s 3 a).symm⟩
  · rintro (((⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩)
    · exact ⟨_,Or.inl (Or.inl (Or.inl ⟨a,ha,rfl⟩)),faceSet_perm s 0 a⟩
    · exact ⟨_,Or.inl (Or.inl (Or.inr ⟨a,ha,rfl⟩)),faceSet_cell s 1 a⟩
    · exact ⟨_,Or.inl (Or.inr ⟨a,ha,rfl⟩),faceSet_perm s 2 a⟩
    · exact ⟨_,Or.inr ⟨a,ha,rfl⟩,faceSet_cell s 3 a⟩
theorem cell_subset_all {s: ℝ} {k: ℕ} (hk: k < 4) {T: Finset E3} (h: T ∈ cellFaces k s) :
    T ∈ allFaces s := by
  rw [red_allFaces_eq_cells]
  simp only [Finset.mem_union]
  interval_cases k
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
theorem mem_some_cell {s: ℝ} {T: Finset E3} (h: T ∈ allFaces s) :
    ∃ k < 4,T ∈ cellFaces k s := by
  rw [red_allFaces_eq_cells] at h
  simp only [Finset.mem_union] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨0,by norm_num,h⟩
  · exact ⟨1,by norm_num,h⟩
  · exact ⟨2,by norm_num,h⟩
  · exact ⟨3,by norm_num,h⟩
theorem cells_disjoint {s: ℝ} (hs: 0 < s) {k k' : ℕ} (hk: k < 4) (hk' : k' < 4) {T: Finset E3}
    (h: T ∈ cellFaces k s) (h' : T ∈ cellFaces k' s): k = k' := by
  by_contra hne
  obtain ⟨a,ha,rfl⟩ := mem_cellFaces.mp h
  obtain ⟨b,hb,hab⟩ := mem_cellFaces.mp h'
  have hint := List.all_eq_true.mp templateFaces_interior a ha
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hint
  obtain ⟨u,hua,hu3⟩: ∃ u,tmem u a ∧ 3 ≤ u := by
    rcases hint with (h | h) | h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),h⟩
    · exact ⟨_,Or.inr (Or.inr rfl),h⟩
  have hu := tmem_lt (tF_good ha) hua
  have hp: solidPoint s (cellIndex k u) ∈ cellFaceSet k' s b := by
    rw [hab]; exact point_mem_cellFaceSet hua
  obtain ⟨u',hu'b,e⟩ := point_of_cellFaceSet hp
  have hu' := tmem_lt (tF_good hb) hu'b
  have := cellIndex_cross' hk hk' hu hu' hne
    (red_solidPoint_injOn hs (cellIndex_lt hk hu) (cellIndex_lt hk' hu') e)
  omega
theorem hinge_classify {s: ℝ} (hs: 0 < s) (φ: Finset E3 → E3 → E2) {A B: Finset E3}
    (hA: A ∈ allFaces s) (hB: B ∈ allFaces s) (h: Hinged φ A B) :
    (∃ k < 4,A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ Hinged φ A B) ∨
      (A,B) ∈ interList.map (fun e => (faceSet s e.1,faceSet s e.2)) ∨
      (B,A) ∈ interList.map (fun e => (faceSet s e.1,faceSet s e.2)) := by
  obtain ⟨k,hk,hAk⟩ := mem_some_cell hA
  obtain ⟨k',hk',hBk⟩ := mem_some_cell hB
  by_cases hkk: k = k'
  · subst hkk
    exact Or.inl ⟨k,hk,hAk,hBk,h⟩
  right
  obtain ⟨p,q,hpq,hpA,hqA,hpB,hqB,-,-⟩ := h
  have corner: ∀ x,x ∈ A → x ∈ B → ∃ i ∈ tetraCorners,i < 276 ∧ x = solidPoint s i := by
    intro x hxA hxB
    obtain ⟨a,ha,rfl⟩ := mem_cellFaces.mp hAk
    obtain ⟨b,hb,rfl⟩ := mem_cellFaces.mp hBk
    obtain ⟨u,hu,rfl⟩ := point_of_cellFaceSet hxA
    obtain ⟨u',hu',e⟩ := point_of_cellFaceSet hxB
    have hu1 := tmem_lt (tF_good ha) hu
    have hu2 := tmem_lt (tF_good hb) hu'
    obtain ⟨-,hc⟩ := cellIndex_cross' hk hk' hu1 hu2 hkk
      (red_solidPoint_injOn hs (cellIndex_lt hk hu1) (cellIndex_lt hk' hu2) e)
    exact ⟨_,hc,cellIndex_lt hk hu1,rfl⟩
  obtain ⟨i,hi,hi276,rfl⟩ := corner p hpA hpB
  obtain ⟨j,hj,hj276,rfl⟩ := corner q hqA hqB
  have hij: i ≠ j := by rintro rfl; exact hpq rfl
  obtain ⟨f,hf,rfl⟩ := mem_allFaces.mp hA
  obtain ⟨g,hg,rfl⟩ := mem_allFaces.mp hB
  have hif := tmem_of_facePoint hs hf hi276 hpA
  have hjf := tmem_of_facePoint hs hf hj276 hqA
  have hig := tmem_of_facePoint hs hg hi276 hpB
  have hjg := tmem_of_facePoint hs hg hj276 hqB
  have h1 := List.all_eq_true.mp tetraEdge_faces i hi
  have h1 := List.all_eq_true.mp h1 j hj
  simp only [Bool.or_eq_true,beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hij
  have hfL: f ∈ solidFaces.filter (fun f => tmemB i f && tmemB j f) :=
    List.mem_filter.mpr ⟨hf,by simp [tmemB_iff,hif,hjf]⟩
  have hgL: g ∈ solidFaces.filter (fun f => tmemB i f && tmemB j f) :=
    List.mem_filter.mpr ⟨hg,by simp [tmemB_iff,hig,hjg]⟩
  have h2 := List.all_eq_true.mp h1 f hfL
  have h2 := List.all_eq_true.mp h2 g hgL
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h2
  rcases h2 with (h2 | h2) | h2
  · subst h2
    exact absurd (cells_disjoint hs hk hk' hAk hBk) hkk
  · exact Or.inl (List.mem_map.mpr ⟨(f,g),h2,rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨(g,f),h2,rfl⟩)
theorem red_exists_connected_cell {s: ℝ} (hs: 0 < s) (φ: Finset E3 → E3 → E2)
    (hcon: IsConnected (allFaces s) φ): ∃ k < 4,IsConnected (cellFaces k s) φ := by
  classical
  by_contra hno
  push Not at hno
  let Rk := fun (k: ℕ) (A B: Finset E3) => A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ Hinged φ A B
  let r := fun A B => ∃ k < 4,Rk k A B
  have hbad: ∀ i: Fin 4,∃ X Y,X ∈ cellFaces i s ∧ Y ∈ cellFaces i s ∧
      ¬ ReflTransGen (Rk i) X Y := by
    intro i
    have := hno i i.isLt
    simp only [IsConnected,not_forall] at this
    obtain ⟨X,hX,Y,hY,h⟩ := this
    exact ⟨X,Y,hX,hY,h⟩
  choose X Y hX hY hXY using hbad
  have hT0: X 0 ∈ allFaces s := cell_subset_all (by norm_num) (hX 0)
  let P := interList.map fun e => (faceSet s e.1,faceSet s e.2)
  have hV: ∀ Z ∈ (allFaces s: Set (Finset E3)),
      EqvGen (fun a b => r a b ∨ (a,b) ∈ P) Z (X 0) := by
    have conv: ∀ Z T,ReflTransGen (fun A B => A ∈ allFaces s ∧ B ∈ allFaces s ∧ Hinged φ A B)
        Z T → EqvGen (fun a b => r a b ∨ (a,b) ∈ P) Z T := by
      intro Z T h
      induction h with
      | refl => exact EqvGen.refl _
      | @tail B C _ hBC ih =>
        refine EqvGen.trans _ _ _ ih ?_
        rcases hinge_classify hs φ hBC.1 hBC.2.1 hBC.2.2 with h | h | h
        · exact EqvGen.rel _ _ (Or.inl h)
        · exact EqvGen.rel _ _ (Or.inr h)
        · exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr h))
    intro Z hZ
    exact conv Z (X 0) (hcon Z hZ (X 0) hT0)
  obtain ⟨S,hS,hSV⟩ := exists_reps (allFaces s: Set (Finset E3)) (X 0) P r hV
  have hP: P.length = 6 := by simp [P,interList]
  have Q: ∀ A B,EqvGen r A B → A = B ∨
      ∃ k < 4,A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ ReflTransGen (Rk k) A B := by
    intro A B h
    induction h with
    | rel a b h =>
      obtain ⟨k,hk,hab⟩ := h
      exact Or.inr ⟨k,hk,hab.1,hab.2.1,.single hab⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨k,hk,ha,hb,h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k,hk,hb,ha,rtg_symm (fun _ _ h => ⟨h.2.1,h.1,hinged_symm h.2.2⟩) h⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨k,hk,ha,hb,h1⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨k',hk',hb',hc,h2⟩
        · exact Or.inr ⟨k,hk,ha,hb,h1⟩
        · obtain rfl := cells_disjoint hs hk hk' hb hb'
          exact Or.inr ⟨k,hk,ha,hc,h1.trans h2⟩
  let g: Fin 4 × Bool → Finset E3 := fun i => if i.2 then X i.1 else Y i.1
  have hg: ∀ i,g i ∈ cellFaces i.1 s := by
    rintro ⟨k,b⟩
    cases b
    · exact hY k
    · exact hX k
  choose w hwS hw using fun i => hSV (g i) (cell_subset_all i.1.isLt (hg i))
  have hinj: Function.Injective w := by
    rintro ⟨k,b⟩ ⟨k',b'⟩ hij
    have h := EqvGen.trans _ _ _ (hw (k,b)) (EqvGen.symm _ _ (hij ▸ hw (k',b')))
    have hkk: k = k' := by
      rcases Q _ _ h with he | ⟨k'',hk'',h1,h2,-⟩
      · exact Fin.ext (cells_disjoint hs k.isLt k'.isLt (hg (k,b)) (he ▸ hg (k',b')))
      · exact Fin.ext ((cells_disjoint hs k.isLt hk'' (hg (k,b)) h1).trans
          (cells_disjoint hs hk'' k'.isLt h2 (hg (k',b'))))
    subst hkk
    have hR: ReflTransGen (Rk k) (g (k,b)) (g (k,b')) := by
      rcases Q _ _ h with he | ⟨k'',hk'',h1,h2,hR⟩
      · rw [he]
      · obtain rfl: (k: ℕ) = k'' := cells_disjoint hs k.isLt hk'' (hg (k,b)) h1
        exact hR
    cases b <;> cases b'
    · rfl
    · exact absurd (rtg_symm (fun _ _ h => ⟨h.2.1,h.1,hinged_symm h.2.2⟩) hR) (hXY k)
    · exact absurd hR (hXY k)
    · rfl
  have hcard := Finset.card_le_card_of_injOn w (s := Finset.univ) (t := S)
    (by intro i _; exact hwS i) hinj.injOn
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hcard
  omega
end Reduction
end FlatDurer
namespace FlatDurer
namespace Forest
def FEdge (F: List (ℕ × ℕ × ℕ)) (u v: ℕ): Prop :=
  ∃ x ∈ F,u ≠ v ∧ tmem u x ∧ tmem v x
def Hg (T: ℕ → ℕ → Prop) (u v: ℕ): Prop := T u v ∨ T v u
def Adj (T: ℕ → ℕ → Prop) (x y: ℕ × ℕ × ℕ): Prop :=
  ∃ u v,u ≠ v ∧ tmem u x ∧ tmem v x ∧ tmem u y ∧ tmem v y ∧ T u v
def CutConn (F: List (ℕ × ℕ × ℕ)) (T: ℕ → ℕ → Prop): Prop :=
  ∀ Φ: ℕ × ℕ × ℕ → Prop,(∃ x ∈ F,Φ x) → (∃ y ∈ F,¬ Φ y) →
    ∃ x ∈ F,∃ y ∈ F,Φ x ∧ ¬ Φ y ∧ Adj T x y
def PE (n: ℕ) (par: ℕ → ℕ) (u v: ℕ): Prop :=
  (3 ≤ u ∧ u < n ∧ par u = v) ∨ (3 ≤ v ∧ v < n ∧ par v = u)
def Good (F: List (ℕ × ℕ × ℕ)) (n: ℕ) (T: ℕ → ℕ → Prop) (par ht: ℕ → ℕ): Prop :=
  (∀ v,3 ≤ v → v < n → FEdge F v (par v) ∧ ht (par v) < ht v) ∧
  (∀ u v,FEdge F u v → ¬ (u < 3 ∧ v < 3) → ¬ PE n par u v → Hg T u v)
def Pgood (F: List (ℕ × ℕ × ℕ)) (n: ℕ): Prop :=
  ∀ T,CutConn F T → ∃ par ht,Good F n T par ht
def GT (a b c: ℕ) (x: ℕ × ℕ × ℕ): Prop := tmem a x ∧ tmem b x ∧ tmem c x
def P2 (u v a b: ℕ): Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)
theorem GT_rot (a b c: ℕ) (x: ℕ × ℕ × ℕ): GT b c a x ↔ GT a b c x := by
  unfold GT; tauto
theorem Hg_symm {T: ℕ → ℕ → Prop} {u v: ℕ} (h: Hg T u v): Hg T v u := by
  unfold Hg at *; tauto
theorem Adj_symm {T: ℕ → ℕ → Prop} {x y: ℕ × ℕ × ℕ} (h: Adj T x y): Adj T y x := by
  obtain ⟨u,v,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨u,v,h1,h4,h5,h2,h3,h6⟩
theorem tmem_triple {u p q r: ℕ}: tmem u (p,q,r) ↔ u = p ∨ u = q ∨ u = r := Iff.rfl
structure StepHyp (F' F: List (ℕ × ℕ × ℕ)) (t a b c: ℕ): Prop where
  mem: ∀ x,x ∈ F ↔ (x ∈ F' ∧ ¬ GT a b c x) ∨ x = (a,b,t) ∨ x = (b,c,t) ∨ x = (c,a,t)
  g_mem: ∃ g ∈ F',GT a b c g
  g_sub: ∀ g ∈ F',GT a b c g → ∀ u,tmem u g → u = a ∨ u = b ∨ u = c
  g_uniq: ∀ x ∈ F',∀ y ∈ F',GT a b c x → GT a b c y → x = y
  fresh: ∀ x ∈ F',¬ tmem t x
  hab: a ≠ b
  hbc: b ≠ c
  hca: c ≠ a
  hta: t ≠ a
  htb: t ≠ b
  htc: t ≠ c
  t3: 3 ≤ t
  uniqAB: ∀ x ∈ F',∀ y ∈ F',¬ GT a b c x → ¬ GT a b c y →
    tmem a x → tmem b x → tmem a y → tmem b y → x = y
  uniqBC: ∀ x ∈ F',∀ y ∈ F',¬ GT a b c x → ¬ GT a b c y →
    tmem b x → tmem c x → tmem b y → tmem c y → x = y
  uniqCA: ∀ x ∈ F',∀ y ∈ F',¬ GT a b c x → ¬ GT a b c y →
    tmem c x → tmem a x → tmem c y → tmem a y → x = y
  rimAB: a < 3 → b < 3 → ∀ x ∈ F',¬ GT a b c x → tmem a x → tmem b x → False
  rimBC: b < 3 → c < 3 → ∀ x ∈ F',¬ GT a b c x → tmem b x → tmem c x → False
  rimCA: c < 3 → a < 3 → ∀ x ∈ F',¬ GT a b c x → tmem c x → tmem a x → False
namespace StepHyp
variable {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ}
theorem rot (h: StepHyp F' F t a b c): StepHyp F' F t b c a where
  mem x := by rw [h.mem x,GT_rot a b c x]; tauto
  g_mem := by obtain ⟨g,hg,hgt⟩ := h.g_mem; exact ⟨g,hg,(GT_rot a b c g).2 hgt⟩
  g_sub g hg hgt u hu := by
    rcases h.g_sub g hg ((GT_rot a b c g).1 hgt) u hu with h1 | h1 | h1 <;> simp [h1]
  g_uniq x hx y hy h1 h2 := h.g_uniq x hx y hy ((GT_rot a b c x).1 h1) ((GT_rot a b c y).1 h2)
  fresh := h.fresh
  hab := h.hbc
  hbc := h.hca
  hca := h.hab
  hta := h.htb
  htb := h.htc
  htc := h.hta
  t3 := h.t3
  uniqAB x hx y hy h1 h2 := by
    rw [GT_rot] at h1 h2; exact h.uniqBC x hx y hy h1 h2
  uniqBC x hx y hy h1 h2 := by
    rw [GT_rot] at h1 h2; exact h.uniqCA x hx y hy h1 h2
  uniqCA x hx y hy h1 h2 := by
    rw [GT_rot] at h1 h2; exact h.uniqAB x hx y hy h1 h2
  rimAB h1 h2 x hx h3 := by rw [GT_rot] at h3; exact h.rimBC h1 h2 x hx h3
  rimBC h1 h2 x hx h3 := by rw [GT_rot] at h3; exact h.rimCA h1 h2 x hx h3
  rimCA h1 h2 x hx h3 := by rw [GT_rot] at h3; exact h.rimAB h1 h2 x hx h3
theorem new_mem (h: StepHyp F' F t a b c) :
    (a,b,t) ∈ F ∧ (b,c,t) ∈ F ∧ (c,a,t) ∈ F :=
  ⟨(h.mem _).2 (Or.inr (Or.inl rfl)),(h.mem _).2 (Or.inr (Or.inr (Or.inl rfl))),
    (h.mem _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
theorem old_mem (h: StepHyp F' F t a b c) {x: ℕ × ℕ × ℕ} (hx: x ∈ F') (hg: ¬ GT a b c x) :
    x ∈ F := (h.mem x).2 (Or.inl ⟨hx,hg⟩)
theorem edge_old (h: StepHyp F' F t a b c) {u v: ℕ} (he: FEdge F' u v): FEdge F u v := by
  obtain ⟨x,hx,huv,hu,hv⟩ := he
  by_cases hg: GT a b c x
  · have hu' := h.g_sub x hx hg u hu
    have hv' := h.g_sub x hx hg v hv
    obtain ⟨h1,h2,h3⟩ := h.new_mem
    have hab := h.hab; have hbc := h.hbc; have hca := h.hca
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact ⟨_,h1,huv,Or.inl rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,h3,huv,Or.inr (Or.inl rfl),Or.inl rfl⟩
    · exact ⟨_,h1,huv,Or.inr (Or.inl rfl),Or.inl rfl⟩
    · exact absurd rfl huv
    · exact ⟨_,h2,huv,Or.inl rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,h3,huv,Or.inl rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,h2,huv,Or.inr (Or.inl rfl),Or.inl rfl⟩
    · exact absurd rfl huv
  · exact ⟨x,h.old_mem hx hg,huv,hu,hv⟩
theorem edge_fresh (h: StepHyp F' F t a b c) {u v: ℕ} (he: FEdge F' u v): u ≠ t ∧ v ≠ t := by
  obtain ⟨x,hx,-,hu,hv⟩ := he
  constructor
  · rintro rfl; exact h.fresh x hx hu
  · rintro rfl; exact h.fresh x hx hv
theorem edge_spoke (h: StepHyp F' F t a b c) {x: ℕ} (hx: x = a ∨ x = b ∨ x = c) :
    FEdge F t x ∧ FEdge F x t := by
  obtain ⟨h1,h2,h3⟩ := h.new_mem
  have hta := h.hta; have htb := h.htb; have htc := h.htc
  rcases hx with rfl | rfl | rfl
  · exact ⟨⟨_,h1,hta,Or.inr (Or.inr rfl),Or.inl rfl⟩,
      ⟨_,h1,Ne.symm hta,Or.inl rfl,Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨⟨_,h2,htb,Or.inr (Or.inr rfl),Or.inl rfl⟩,
      ⟨_,h2,Ne.symm htb,Or.inl rfl,Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨⟨_,h3,htc,Or.inr (Or.inr rfl),Or.inl rfl⟩,
      ⟨_,h3,Ne.symm htc,Or.inl rfl,Or.inr (Or.inr rfl)⟩⟩
theorem g_edge (h: StepHyp F' F t a b c) {u v: ℕ} (huv: u ≠ v)
    (hu: u = a ∨ u = b ∨ u = c) (hv: v = a ∨ v = b ∨ v = c): FEdge F' u v := by
  obtain ⟨g,hg,h1,h2,h3⟩ := h.g_mem
  refine ⟨g,hg,huv,?_,?_⟩
  · rcases hu with rfl | rfl | rfl <;> assumption
  · rcases hv with rfl | rfl | rfl <;> assumption
theorem edge_cases (h: StepHyp F' F t a b c) {u v: ℕ} (he: FEdge F u v) :
    FEdge F' u v ∨ (u = t ∧ (v = a ∨ v = b ∨ v = c)) ∨ (v = t ∧ (u = a ∨ u = b ∨ u = c)) := by
  obtain ⟨x,hx,huv,hu,hv⟩ := he
  rcases (h.mem x).1 hx with ⟨hx',-⟩ | rfl | rfl | rfl
  · exact Or.inl ⟨x,hx',huv,hu,hv⟩
  all_goals
    simp only [tmem_triple] at hu hv
    by_cases hut: u = t
    · right; left; refine ⟨hut,?_⟩; omega
    by_cases hvt: v = t
    · right; right; refine ⟨hvt,?_⟩; omega
    left; exact h.g_edge huv (by omega) (by omega)
end StepHyp
theorem modify {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    {T T' : ℕ → ℕ → Prop} (hTT: ∀ u v,T' u v → T u v)
    {par' ht' : ℕ → ℕ} (hg: Good F' t T' par' ht') (p: ℕ) (hp: p = a ∨ p = b ∨ p = c)
    (Q: List ℕ)
    (hQ: ∀ q ∈ Q,(q = a ∨ q = b ∨ q = c) ∧ 3 ≤ q ∧ q < t ∧ ht' p < ht' q ∧ Hg T q (par' q))
    (hsp: ∀ x,(x = a ∨ x = b ∨ x = c) → x = p ∨ x ∈ Q ∨ Hg T t x) :
    ∃ par ht,Good F (t + 1) T par ht := by
  have hpt: p ≠ t := by
    have := h.hta; have := h.htb; have := h.htc; omega
  refine ⟨fun v => if v = t then p else if v ∈ Q then t else par' v,
    fun v => if v = t then 2 * ht' p + 1 else 2 * ht' v,?_,?_⟩
  · intro v hv3 hvt
    by_cases hv: v = t
    · simp only [hv,↓reduceIte,hpt]
      exact ⟨(h.edge_spoke hp).1,by omega⟩
    by_cases hq: v ∈ Q
    · obtain ⟨hqa,-,-,hlt,-⟩ := hQ v hq
      simp only [hv,hq,↓reduceIte]
      exact ⟨(h.edge_spoke hqa).2,by omega⟩
    · simp only [if_neg hv,if_neg hq]
      have hvt' : v < t := by omega
      obtain ⟨he,hlt⟩ := hg.1 v hv3 hvt'
      have := (h.edge_fresh he).2
      simp only [if_neg this]
      exact ⟨h.edge_old he,by omega⟩
  · intro u v he hrim hpe
    rcases h.edge_cases he with he' | ⟨rfl,hv⟩ | ⟨rfl,hu⟩
    · obtain ⟨hut,hvt⟩ := h.edge_fresh he'
      by_cases hpe' : PE t par' u v
      · rcases hpe' with ⟨hu3,hut',hpu⟩ | ⟨hv3,hvt',hpv⟩
        · by_cases huQ: u ∈ Q
          · have := (hQ u huQ).2.2.2.2; rw [hpu] at this; exact this
          · exact absurd (Or.inl ⟨hu3,by omega,by simp only [if_neg hut,if_neg huQ,hpu]⟩) hpe
        · by_cases hvQ: v ∈ Q
          · have := (hQ v hvQ).2.2.2.2; rw [hpv] at this; exact Hg_symm this
          · exact absurd (Or.inr ⟨hv3,by omega,by simp only [if_neg hvt,if_neg hvQ,hpv]⟩) hpe
      · rcases hg.2 u v he' hrim hpe' with h1 | h1
        · exact Or.inl (hTT _ _ h1)
        · exact Or.inr (hTT _ _ h1)
    · rcases hsp v hv with rfl | hvQ | hH
      · exact absurd (Or.inl ⟨h.t3,by omega,by simp⟩) hpe
      · have hvt: v ≠ u := by have := h.hta; have := h.htb; have := h.htc; omega
        obtain ⟨-,hv3,hvlt,-,-⟩ := hQ v hvQ
        exact absurd (Or.inr ⟨hv3,by omega,by simp only [if_neg hvt,if_pos hvQ]⟩) hpe
      · exact hH
    · rcases hsp u hu with rfl | huQ | hH
      · exact absurd (Or.inr ⟨h.t3,by omega,by simp⟩) hpe
      · have hut: u ≠ v := by have := h.hta; have := h.htb; have := h.htc; omega
        obtain ⟨-,hu3,hult,-,-⟩ := hQ u huQ
        exact absurd (Or.inl ⟨hu3,by omega,by simp only [if_neg hut,if_pos huQ]⟩) hpe
      · exact Hg_symm hH
end Forest
end FlatDurer
namespace FlatDurer
namespace Forest
theorem oldNew {Old Φ' : ℕ × ℕ × ℕ → Prop} {T T' : ℕ → ℕ → Prop}
    {g0 w: ℕ × ℕ × ℕ} {p q t: ℕ} {r: Prop}
    (hwt: ¬ tmem t w) (hw: Old w)
    (huniq: ∀ x y,Old x → Old y → tmem p x → tmem q x → tmem p y → tmem q y → x = y)
    (hT' : ¬ r → ∀ u v,P2 u v p q → T u v → T' u v) (hg0: tmem p g0 ∧ tmem q g0)
    (hadj: Adj T (p,q,t) w) :
    (((r ∧ ∃ y,Old y ∧ tmem p y ∧ tmem q y ∧ Φ' y) ∨ (¬ r ∧ Φ' g0)) ↔ Φ' w) ∨
    ((((r ∧ ∃ y,Old y ∧ tmem p y ∧ tmem q y ∧ Φ' y) ∨ (¬ r ∧ Φ' g0)) ↔ Φ' g0) ∧
      Adj T' g0 w) := by
  obtain ⟨u,v,huv,hu,hv,huw,hvw,hTuv⟩ := hadj
  have hut: u ≠ t := by rintro rfl; exact hwt huw
  have hvt: v ≠ t := by rintro rfl; exact hwt hvw
  simp only [tmem_triple] at hu hv
  have hP: P2 u v p q := by unfold P2; omega
  have hpw: tmem p w ∧ tmem q w := by
    rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨huw,hvw⟩
    · exact ⟨hvw,huw⟩
  by_cases hr: r
  · left
    constructor
    · rintro (⟨-,y,hy,hpy,hqy,hΦy⟩ | ⟨hnr,-⟩)
      · rwa [huniq y w hy hw hpy hqy hpw.1 hpw.2] at hΦy
      · exact absurd hr hnr
    · intro hΦw; exact Or.inl ⟨hr,w,hw,hpw.1,hpw.2,hΦw⟩
  · right
    refine ⟨by simp [hr],u,v,huv,?_,?_,huw,hvw,hT' hr u v hP hTuv⟩
    · rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hg0.1
      · exact hg0.2
    · rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hg0.2
      · exact hg0.1
theorem cross {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    {T: ℕ → ℕ → Prop} (hT: CutConn F T) (rA rB rC: Prop)
    (hrA: rA → ¬ Hg T t a ∧ ¬ Hg T t b) (hrB: rB → ¬ Hg T t b ∧ ¬ Hg T t c)
    (hrC: rC → ¬ Hg T t c ∧ ¬ Hg T t a) (hn: ¬ (rA ∧ rB ∧ rC)) :
    CutConn F' (fun u v => T u v ∧ ¬ (rA ∧ P2 u v a b) ∧ ¬ (rB ∧ P2 u v b c) ∧
      ¬ (rC ∧ P2 u v c a)) := by
  obtain ⟨T',hT'⟩: ∃ T' : ℕ → ℕ → Prop,T' = (fun u v => T u v ∧ ¬ (rA ∧ P2 u v a b) ∧
      ¬ (rB ∧ P2 u v b c) ∧ ¬ (rC ∧ P2 u v c a)) := ⟨_,rfl⟩
  rw [← hT']
  have hT'u: ∀ u v,T' u v ↔ (T u v ∧ ¬ (rA ∧ P2 u v a b) ∧ ¬ (rB ∧ P2 u v b c) ∧
      ¬ (rC ∧ P2 u v c a)) := by intro u v; rw [hT']
  intro Φ' hne hpr
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  have hta := h.hta; have htb := h.htb; have htc := h.htc
  obtain ⟨g0,hg0,hgt0⟩ := h.g_mem
  obtain ⟨hn1,hn2,hn3⟩ := h.new_mem
  obtain ⟨Old,hOld⟩: ∃ O: ℕ × ℕ × ℕ → Prop,∀ y,O y ↔ (y ∈ F' ∧ ¬ GT a b c y) :=
    ⟨_,fun _ => Iff.rfl⟩
  obtain ⟨V,hV⟩: ∃ V: Prop → ℕ → ℕ → Prop,∀ r p q,
      V r p q ↔ ((r ∧ ∃ y,Old y ∧ tmem p y ∧ tmem q y ∧ Φ' y) ∨ (¬ r ∧ Φ' g0)) :=
    ⟨_,fun _ _ _ => Iff.rfl⟩
  obtain ⟨Φ,hΦ⟩: ∃ Φ: ℕ × ℕ × ℕ → Prop,∀ x,Φ x = (if x = (a,b,t) then V rA a b
      else if x = (b,c,t) then V rB b c else if x = (c,a,t) then V rC c a else Φ' x) :=
    ⟨_,fun _ => rfl⟩
  have e1: (b,c,t) ≠ (a,b,t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  have e2: (c,a,t) ≠ (a,b,t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  have e3: (c,a,t) ≠ (b,c,t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  have hΦA: Φ (a,b,t) ↔ V rA a b := by rw [hΦ,if_pos rfl]
  have hΦB: Φ (b,c,t) ↔ V rB b c := by rw [hΦ,if_neg e1,if_pos rfl]
  have hΦC: Φ (c,a,t) ↔ V rC c a := by rw [hΦ,if_neg e2,if_neg e3,if_pos rfl]
  have hΦold: ∀ x ∈ F',Φ x ↔ Φ' x := by
    intro x hx
    have hxt := h.fresh x hx
    have n1: x ≠ (a,b,t) := by rintro rfl; exact hxt (Or.inr (Or.inr rfl))
    have n2: x ≠ (b,c,t) := by rintro rfl; exact hxt (Or.inr (Or.inr rfl))
    have n3: x ≠ (c,a,t) := by rintro rfl; exact hxt (Or.inr (Or.inr rfl))
    rw [hΦ,if_neg n1,if_neg n2,if_neg n3]
  have hVn: ∀ (r: Prop) p q,¬ r → (V r p q ↔ Φ' g0) := by
    intro r p q hr; rw [hV]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hr) (fun h => h.2),fun h => Or.inr ⟨hr,h⟩⟩
  have hnA: (Hg T t a ∨ Hg T t b) → (Φ (a,b,t) ↔ Φ' g0) := by
    intro hh; rw [hΦA]; apply hVn; intro hr
    rcases hh with h1 | h1
    exacts [(hrA hr).1 h1,(hrA hr).2 h1]
  have hnB: (Hg T t b ∨ Hg T t c) → (Φ (b,c,t) ↔ Φ' g0) := by
    intro hh; rw [hΦB]; apply hVn; intro hr
    rcases hh with h1 | h1
    exacts [(hrB hr).1 h1,(hrB hr).2 h1]
  have hnC: (Hg T t c ∨ Hg T t a) → (Φ (c,a,t) ↔ Φ' g0) := by
    intro hh; rw [hΦC]; apply hVn; intro hr
    rcases hh with h1 | h1
    exacts [(hrC hr).1 h1,(hrC hr).2 h1]
  have hrep: ∀ x ∈ F',∃ z ∈ F,(Φ z ↔ Φ' x) := by
    intro x hx
    by_cases hgx: GT a b c x
    · have := h.g_uniq x hx g0 hg0 hgx hgt0
      subst this
      by_cases hA: rA
      · by_cases hB: rB
        · have hC: ¬ rC := fun hC => hn ⟨hA,hB,hC⟩
          exact ⟨_,hn3,by rw [hΦC]; exact hVn _ _ _ hC⟩
        · exact ⟨_,hn2,by rw [hΦB]; exact hVn _ _ _ hB⟩
      · exact ⟨_,hn1,by rw [hΦA]; exact hVn _ _ _ hA⟩
    · exact ⟨x,h.old_mem hx hgx,hΦold x hx⟩
  have hne' : ∃ x ∈ F,Φ x := by
    obtain ⟨x,hx,hΦx⟩ := hne
    obtain ⟨z,hz,hzx⟩ := hrep x hx
    exact ⟨z,hz,hzx.2 hΦx⟩
  have hpr' : ∃ y ∈ F,¬ Φ y := by
    obtain ⟨x,hx,hΦx⟩ := hpr
    obtain ⟨z,hz,hzx⟩ := hrep x hx
    exact ⟨z,hz,fun h' => hΦx (hzx.1 h')⟩
  obtain ⟨x,hx,y,hy,hΦx,hΦy,hadj⟩ := hT Φ hne' hpr'
  have huAB: ∀ x y,Old x → Old y → tmem a x → tmem b x → tmem a y → tmem b y → x = y :=
    fun x y hx hy => h.uniqAB x ((hOld x).1 hx).1 y ((hOld y).1 hy).1 ((hOld x).1 hx).2 ((hOld y).1 hy).2
  have huBC: ∀ x y,Old x → Old y → tmem b x → tmem c x → tmem b y → tmem c y → x = y :=
    fun x y hx hy => h.uniqBC x ((hOld x).1 hx).1 y ((hOld y).1 hy).1 ((hOld x).1 hx).2 ((hOld y).1 hy).2
  have huCA: ∀ x y,Old x → Old y → tmem c x → tmem a x → tmem c y → tmem a y → x = y :=
    fun x y hx hy => h.uniqCA x ((hOld x).1 hx).1 y ((hOld y).1 hy).1 ((hOld x).1 hx).2 ((hOld y).1 hy).2
  have hTA: ¬ rA → ∀ u v,P2 u v a b → T u v → T' u v := by
    intro hr u v hP hTuv
    refine (hT'u u v).2 ⟨hTuv,fun h' => hr h'.1,fun h' => ?_,fun h' => ?_⟩
    · have := h'.2; unfold P2 at this hP; omega
    · have := h'.2; unfold P2 at this hP; omega
  have hTB: ¬ rB → ∀ u v,P2 u v b c → T u v → T' u v := by
    intro hr u v hP hTuv
    refine (hT'u u v).2 ⟨hTuv,fun h' => ?_,fun h' => hr h'.1,fun h' => ?_⟩
    · have := h'.2; unfold P2 at this hP; omega
    · have := h'.2; unfold P2 at this hP; omega
  have hTC: ¬ rC → ∀ u v,P2 u v c a → T u v → T' u v := by
    intro hr u v hP hTuv
    refine (hT'u u v).2 ⟨hTuv,fun h' => ?_,fun h' => ?_,fun h' => hr h'.1⟩
    · have := h'.2; unfold P2 at this hP; omega
    · have := h'.2; unfold P2 at this hP; omega
  have hgA: tmem a g0 ∧ tmem b g0 := ⟨hgt0.1,hgt0.2.1⟩
  have hgB: tmem b g0 ∧ tmem c g0 := ⟨hgt0.2.1,hgt0.2.2⟩
  have hgC: tmem c g0 ∧ tmem a g0 := ⟨hgt0.2.2,hgt0.1⟩
  have hON: ∀ w,Old w → ∀ z ∈ F,z = (a,b,t) ∨ z = (b,c,t) ∨ z = (c,a,t) →
      Adj T z w → (Φ z ↔ Φ' w) ∨ ((Φ z ↔ Φ' g0) ∧ Adj T' g0 w) := by
    intro w hw z _ hz hzw
    have hwt := h.fresh w ((hOld w).1 hw).1
    rcases hz with rfl | rfl | rfl
    · rw [hΦA,hV]; exact oldNew hwt hw huAB hTA hgA hzw
    · rw [hΦB,hV]; exact oldNew hwt hw huBC hTB hgB hzw
    · rw [hΦC,hV]; exact oldNew hwt hw huCA hTC hgC hzw
  rcases (h.mem x).1 hx with hxo | hxn <;> rcases (h.mem y).1 hy with hyo | hyn
  ·
    refine ⟨x,hxo.1,y,hyo.1,(hΦold x hxo.1).1 hΦx,fun h' => hΦy ((hΦold y hyo.1).2 h'),?_⟩
    obtain ⟨u,v,huv,hux,hvx,huy,hvy,hTuv⟩ := hadj
    have hxy: x ≠ y := by rintro rfl; exact hΦy hΦx
    refine ⟨u,v,huv,hux,hvx,huy,hvy,(hT'u u v).2 ⟨hTuv,?_,?_,?_⟩⟩
    · rintro ⟨-,hP⟩
      rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hxy (huAB x y ((hOld x).2 hxo) ((hOld y).2 hyo) hux hvx huy hvy)
      · exact hxy (huAB x y ((hOld x).2 hxo) ((hOld y).2 hyo) hvx hux hvy huy)
    · rintro ⟨-,hP⟩
      rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hxy (huBC x y ((hOld x).2 hxo) ((hOld y).2 hyo) hux hvx huy hvy)
      · exact hxy (huBC x y ((hOld x).2 hxo) ((hOld y).2 hyo) hvx hux hvy huy)
    · rintro ⟨-,hP⟩
      rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hxy (huCA x y ((hOld x).2 hxo) ((hOld y).2 hyo) hux hvx huy hvy)
      · exact hxy (huCA x y ((hOld x).2 hxo) ((hOld y).2 hyo) hvx hux hvy huy)
  ·
    rcases hON x ((hOld x).2 hxo) y hy hyn (Adj_symm hadj) with h1 | ⟨h1,h2⟩
    · exact absurd (h1.2 ((hΦold x hxo.1).1 hΦx)) hΦy
    · exact ⟨x,hxo.1,g0,hg0,(hΦold x hxo.1).1 hΦx,fun h' => hΦy (h1.2 h'),Adj_symm h2⟩
  ·
    rcases hON y ((hOld y).2 hyo) x hx hxn hadj with h1 | ⟨h1,h2⟩
    · exact absurd ((hΦold y hyo.1).2 (h1.1 hΦx)) hΦy
    · exact ⟨g0,hg0,y,hyo.1,h1.1 hΦx,fun h' => hΦy ((hΦold y hyo.1).2 h'),h2⟩
  ·
    exfalso
    obtain ⟨u,v,huv,hux,hvx,huy,hvy,hTuv⟩ := hadj
    have key: ∀ s,(u = s ∧ v = t) ∨ (u = t ∧ v = s) → Hg T t s := by
      rintro s (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact Or.inr hTuv
      · exact Or.inl hTuv
    rcases hxn with rfl | rfl | rfl <;> rcases hyn with rfl | rfl | rfl <;>
      simp only [tmem_triple] at hux hvx huy hvy
    · exact hΦy hΦx
    · have := key b (by omega)
      exact hΦy ((hnB (Or.inl this)).2 ((hnA (Or.inr this)).1 hΦx))
    · have := key a (by omega)
      exact hΦy ((hnC (Or.inr this)).2 ((hnA (Or.inl this)).1 hΦx))
    · have := key b (by omega)
      exact hΦy ((hnA (Or.inr this)).2 ((hnB (Or.inl this)).1 hΦx))
    · exact hΦy hΦx
    · have := key c (by omega)
      exact hΦy ((hnC (Or.inl this)).2 ((hnB (Or.inr this)).1 hΦx))
    · have := key a (by omega)
      exact hΦy ((hnA (Or.inl this)).2 ((hnC (Or.inr this)).1 hΦx))
    · have := key c (by omega)
      exact hΦy ((hnB (Or.inr this)).2 ((hnC (Or.inl this)).1 hΦx))
    · exact hΦy hΦx
theorem pendant {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    {T: ℕ → ℕ → Prop} (hT: CutConn F T) (hA: ¬ Hg T t a) (hB: ¬ Hg T t b) :
    Hg T a b ∧ ¬ (a < 3 ∧ b < 3) := by
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  have hta := h.hta; have htb := h.htb; have htc := h.htc
  obtain ⟨hn1,hn2,hn3⟩ := h.new_mem
  have e1: (b,c,t) ≠ (a,b,t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  obtain ⟨x,hx,y,hy,hΦx,hΦy,u,v,huv,hux,hvx,huy,hvy,hTuv⟩ :=
    hT (fun z => z = (a,b,t)) ⟨_,hn1,rfl⟩ ⟨_,hn2,e1⟩
  subst hΦx
  simp only [tmem_triple] at hux hvx
  rcases (h.mem y).1 hy with ⟨hy',hyg⟩ | rfl | rfl | rfl
  · have hyt := h.fresh y hy'
    have hut: u ≠ t := by rintro rfl; exact hyt huy
    have hvt: v ≠ t := by rintro rfl; exact hyt hvy
    have hP: (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by omega
    have hay: tmem a y ∧ tmem b y := by
      rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨huy,hvy⟩
      · exact ⟨hvy,huy⟩
    refine ⟨?_,fun hr => h.rimAB hr.1 hr.2 y hy' hyg hay.1 hay.2⟩
    rcases hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hTuv
    · exact Or.inr hTuv
  · exact absurd rfl hΦy
  · simp only [tmem_triple] at huy hvy
    have: (u = b ∧ v = t) ∨ (u = t ∧ v = b) := by omega
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact absurd (Or.inr hTuv) hB
    · exact absurd (Or.inl hTuv) hB
  · simp only [tmem_triple] at huy hvy
    have: (u = a ∧ v = t) ∨ (u = t ∧ v = a) := by omega
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact absurd (Or.inr hTuv) hA
    · exact absurd (Or.inl hTuv) hA
theorem case_easy {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    (ih: Pgood F' t) {T: ℕ → ℕ → Prop} (hT: CutConn F T) (p: ℕ)
    (hp: p = a ∨ p = b ∨ p = c) (hsp: ∀ x,(x = a ∨ x = b ∨ x = c) → x = p ∨ Hg T t x) :
    ∃ par ht,Good F (t + 1) T par ht := by
  have hc := cross h hT False False False (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
    (fun h => h.1)
  obtain ⟨par',ht',hg⟩ := ih _ hc
  refine modify h (fun u v h => h.1) hg p hp [] (by simp) ?_
  intro x hx
  rcases hsp x hx with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inr h1)
theorem case_two {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    (ih: Pgood F' t) {T: ℕ → ℕ → Prop} (hT: CutConn F T) (hA: ¬ Hg T t a)
    (hB: ¬ Hg T t b) (hC: Hg T t c) :
    ∃ par ht,Good F (t + 1) T par ht := by
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  obtain ⟨hhab,hrim⟩ := pendant h hT hA hB
  have hc := cross h hT True False False (fun _ => ⟨hA,hB⟩) (fun h => h.elim) (fun h => h.elim)
    (fun h => h.2.1)
  obtain ⟨par',ht',hg⟩ := ih _ hc
  have hedge: FEdge F' a b := h.g_edge hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hpe: PE t par' a b := by
    by_contra hne
    rcases hg.2 a b hedge hrim hne with h1 | h1
    · exact h1.2.1 ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩
    · exact h1.2.1 ⟨trivial,Or.inr ⟨rfl,rfl⟩⟩
  rcases hpe with ⟨ha3,hat,hpa⟩ | ⟨hb3,hbt,hpb⟩
  · have hlt := (hg.1 a ha3 hat).2
    rw [hpa] at hlt
    refine modify h (fun u v h => h.1) hg b (Or.inr (Or.inl rfl)) [a] ?_ ?_
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨Or.inl rfl,ha3,hat,hlt,by rw [hpa]; exact hhab⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (List.mem_singleton.2 rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hC)
  · have hlt := (hg.1 b hb3 hbt).2
    rw [hpb] at hlt
    refine modify h (fun u v h => h.1) hg a (Or.inl rfl) [b] ?_ ?_
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨Or.inr (Or.inl rfl),hb3,hbt,hlt,by rw [hpb]; exact Hg_symm hhab⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (List.mem_singleton.2 rfl))
      · exact Or.inr (Or.inr hC)
theorem case_three {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    (ih: Pgood F' t) {T: ℕ → ℕ → Prop} (hT: CutConn F T) (hA: ¬ Hg T t a)
    (hB: ¬ Hg T t b) (hC: ¬ Hg T t c) :
    ∃ par ht,Good F (t + 1) T par ht := by
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  obtain ⟨hhab,hrimab⟩ := pendant h hT hA hB
  obtain ⟨hhca,hrimca⟩ := pendant h.rot.rot hT hC hA
  have hc := cross h hT True False True (fun _ => ⟨hA,hB⟩) (fun h => h.elim) (fun _ => ⟨hC,hA⟩)
    (fun h => h.2.1)
  obtain ⟨par',ht',hg⟩ := ih _ hc
  have hedgeab: FEdge F' a b := h.g_edge hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hedgeca: FEdge F' c a := h.g_edge hca (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have hpeab: PE t par' a b := by
    by_contra hne
    rcases hg.2 a b hedgeab hrimab hne with h1 | h1
    · exact h1.2.1 ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩
    · exact h1.2.1 ⟨trivial,Or.inr ⟨rfl,rfl⟩⟩
  have hpeca: PE t par' c a := by
    by_contra hne
    rcases hg.2 c a hedgeca hrimca hne with h1 | h1
    · exact h1.2.2.2 ⟨trivial,Or.inl ⟨rfl,rfl⟩⟩
    · exact h1.2.2.2 ⟨trivial,Or.inr ⟨rfl,rfl⟩⟩
  have hTT: ∀ u v,(T u v ∧ ¬ (True ∧ P2 u v a b) ∧ ¬ (False ∧ P2 u v b c) ∧
      ¬ (True ∧ P2 u v c a)) → T u v := fun u v h => h.1
  rcases hpeab with ⟨ha3,hat,hpa⟩ | ⟨hb3,hbt,hpb⟩ <;>
    rcases hpeca with ⟨hc3,hct,hpc⟩ | ⟨ha3',hat',hpa'⟩
  ·
    have hlta := (hg.1 a ha3 hat).2
    have hltc := (hg.1 c hc3 hct).2
    rw [hpa] at hlta; rw [hpc] at hltc
    refine modify h hTT hg b (Or.inr (Or.inl rfl)) [a,c] ?_ ?_
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Or.inl rfl,ha3,hat,hlta,by rw [hpa]; exact hhab⟩
      · exact ⟨Or.inr (Or.inr rfl),hc3,hct,by omega,by rw [hpc]; exact hhca⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
  · exact absurd (hpa.symm.trans hpa') hbc
  ·
    have hltb := (hg.1 b hb3 hbt).2
    have hltc := (hg.1 c hc3 hct).2
    rw [hpb] at hltb; rw [hpc] at hltc
    refine modify h hTT hg a (Or.inl rfl) [b,c] ?_ ?_
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Or.inr (Or.inl rfl),hb3,hbt,hltb,by rw [hpb]; exact Hg_symm hhab⟩
      · exact ⟨Or.inr (Or.inr rfl),hc3,hct,hltc,by rw [hpc]; exact hhca⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inl (by simp))
  ·
    have hltb := (hg.1 b hb3 hbt).2
    have hlta := (hg.1 a ha3' hat').2
    rw [hpb] at hltb; rw [hpa'] at hlta
    refine modify h hTT hg c (Or.inr (Or.inr rfl)) [a,b] ?_ ?_
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Or.inl rfl,ha3',hat',hlta,by rw [hpa']; exact Hg_symm hhca⟩
      · exact ⟨Or.inr (Or.inl rfl),hb3,hbt,by omega,by rw [hpb]; exact Hg_symm hhab⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl rfl
theorem step {F' F: List (ℕ × ℕ × ℕ)} {t a b c: ℕ} (h: StepHyp F' F t a b c)
    (ih: Pgood F' t): Pgood F (t + 1) := by
  intro T hT
  by_cases hA: Hg T t a <;> by_cases hB: Hg T t b <;> by_cases hC: Hg T t c
  · exact case_easy h ih hT a (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_easy h ih hT c (Or.inr (Or.inr rfl)) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_easy h ih hT b (Or.inr (Or.inl rfl)) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_two h.rot ih hT hB hC hA
  · exact case_easy h ih hT a (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_two h.rot.rot ih hT hC hA hB
  · exact case_two h ih hT hA hB hC
  · exact case_three h ih hT hA hB hC
end Forest
end FlatDurer
namespace FlatDurer
namespace Forest
def gtB (a b c: ℕ) (x: ℕ × ℕ × ℕ): Bool := tmemB a x && tmemB b x && tmemB c x
def inABC (a b c u: ℕ): Bool := u == a || u == b || u == c
def oldPair (F' : List (ℕ × ℕ × ℕ)) (a b c u v: ℕ): List (ℕ × ℕ × ℕ) :=
  F'.filter fun x => !gtB a b c x && tmemB u x && tmemB v x
def pairOK (F' : List (ℕ × ℕ × ℕ)) (a b c u v: ℕ): Bool :=
  decide ((oldPair F' a b c u v).length ≤ 1 ∧ (u < 3 → v < 3 → (oldPair F' a b c u v).length = 0))
def stepCheck (F' : List (ℕ × ℕ × ℕ)) (t a b c: ℕ): Bool :=
  decide ((F'.all fun f => sameTriangle f (a,b,c) == gtB a b c f) = true ∧
    (F'.filter (gtB a b c)).length = 1 ∧
    (F'.all fun f => !gtB a b c f ||
      (inABC a b c f.1 && inABC a b c f.2.1 && inABC a b c f.2.2)) = true ∧
    (F'.all fun f => !tmemB t f) = true ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ 3 ≤ t ∧
    pairOK F' a b c a b = true ∧ pairOK F' a b c b c = true ∧ pairOK F' a b c c a = true)
def checkAll: List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _,_,[] => true
  | fs,t,g :: gs => stepCheck fs t g.1 g.2.1 g.2.2 && checkAll (stackStep fs t g) (t + 1) gs
theorem checkAll_template: checkAll [(0,1,2)] 3 templateBirth = true := by decide +kernel
def stackFinal: List (ℕ × ℕ × ℕ) := stackFrom [(0,1,2)] 3 templateBirth
theorem templateBirth_length: templateBirth.length = 68 := by decide +kernel
theorem match_check :
    (templateFaces.all fun y => (stackFinal.filter fun x => sameTriangle x y).length == 1) = true := by
  decide +kernel
theorem templateFaces_check :
    (templateFaces.all fun f => decide (f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 ∧
      f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71)) = true := by
  decide +kernel
theorem eq_of_mem_of_length_le_one {α: Type} {m: List α} {x y: α} (hm: m.length ≤ 1)
    (hx: x ∈ m) (hy: y ∈ m): x = y := by
  match m,hm,hx,hy with
  | [z],_,hx,hy =>
    simp only [List.mem_singleton] at hx hy
    rw [hx,hy]
  | [],_,hx,_ => simp at hx
  | _ :: _ :: _,hm,_,_ => simp at hm
theorem gtB_iff (a b c: ℕ) (x: ℕ × ℕ × ℕ): gtB a b c x = true ↔ GT a b c x := by
  simp only [gtB,GT,Bool.and_eq_true,tmemB_iff,and_assoc]
theorem oldB_iff (a b c u v: ℕ) (x: ℕ × ℕ × ℕ) :
    (!gtB a b c x && tmemB u x && tmemB v x) = true ↔ ¬ GT a b c x ∧ tmem u x ∧ tmem v x := by
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',tmemB_iff,tmemB_iff,← gtB_iff]
  simp only [Bool.not_eq_true,and_assoc]
theorem pairOK_spec {F' : List (ℕ × ℕ × ℕ)} {a b c u v: ℕ} (h: pairOK F' a b c u v = true) :
    (∀ x ∈ F',∀ y ∈ F',¬ GT a b c x → ¬ GT a b c y →
      tmem u x → tmem v x → tmem u y → tmem v y → x = y) ∧
    (u < 3 → v < 3 → ∀ x ∈ F',¬ GT a b c x → tmem u x → tmem v x → False) := by
  obtain ⟨hlen,hrim⟩ := of_decide_eq_true h
  have hmem: ∀ x ∈ F',¬ GT a b c x → tmem u x → tmem v x → x ∈ oldPair F' a b c u v := by
    intro x hx h1 h2 h3
    exact List.mem_filter.2 ⟨hx,(oldB_iff a b c u v x).2 ⟨h1,h2,h3⟩⟩
  refine ⟨fun x hx y hy h1 h2 h3 h4 h5 h6 =>
    eq_of_mem_of_length_le_one hlen (hmem x hx h1 h3 h4) (hmem y hy h2 h5 h6),?_⟩
  intro hu hv x hx h1 h2 h3
  have h0 := hrim hu hv
  rw [List.length_eq_zero_iff] at h0
  have := hmem x hx h1 h2 h3
  rw [h0] at this
  simp at this
theorem mem_stackStep (F' : List (ℕ × ℕ × ℕ)) (t a b c: ℕ) (x: ℕ × ℕ × ℕ) :
    x ∈ stackStep F' t (a,b,c) ↔ (x ∈ F' ∧ sameTriangle x (a,b,c) = false) ∨
      x = (a,b,t) ∨ x = (b,c,t) ∨ x = (c,a,t) := by
  simp only [stackStep,List.mem_append,List.mem_filter,List.mem_cons,List.not_mem_nil,
    or_false,Bool.not_eq_true']
theorem stepHyp_of_check {F' : List (ℕ × ℕ × ℕ)} {t a b c: ℕ}
    (h: stepCheck F' t a b c = true): StepHyp F' (stackStep F' t (a,b,c)) t a b c := by
  obtain ⟨h1,h2,h3,h4,hab,hbc,hca,hta,htb,htc,ht3,hAB,hBC,hCA⟩ :=
    of_decide_eq_true h
  rw [List.all_eq_true] at h1 h3 h4
  have hs: ∀ x ∈ F',(sameTriangle x (a,b,c) = false ↔ ¬ GT a b c x) := by
    intro x hx
    have := h1 x hx
    rw [beq_iff_eq] at this
    rw [this,← gtB_iff,Bool.not_eq_true]
  have hg: (∃ x ∈ F',GT a b c x) ∧ ∀ x ∈ F',∀ y ∈ F',GT a b c x → GT a b c y → x = y := by
    have hmem: ∀ x ∈ F',GT a b c x → x ∈ F'.filter (gtB a b c) := fun x hx h' =>
      List.mem_filter.2 ⟨hx,(gtB_iff a b c x).2 h'⟩
    refine ⟨?_,fun x hx y hy hgx hgy =>
      eq_of_mem_of_length_le_one (le_of_eq h2) (hmem x hx hgx) (hmem y hy hgy)⟩
    obtain ⟨z,hz⟩: ∃ z,z ∈ F'.filter (gtB a b c) := by
      match hl: F'.filter (gtB a b c) with
      | [] => rw [hl] at h2; simp at h2
      | z :: _ => exact ⟨z,List.mem_cons_self⟩
    rw [List.mem_filter] at hz
    exact ⟨z,hz.1,(gtB_iff a b c z).1 hz.2⟩
  obtain ⟨uAB,rAB⟩ := pairOK_spec hAB
  obtain ⟨uBC,rBC⟩ := pairOK_spec hBC
  obtain ⟨uCA,rCA⟩ := pairOK_spec hCA
  refine
    { mem := ?_,g_mem := hg.1,g_sub := ?_,g_uniq := hg.2,fresh := ?_,
      hab := hab,hbc := hbc,hca := hca,hta := hta,htb := htb,htc := htc,t3 := ht3,
      uniqAB := uAB,uniqBC := uBC,uniqCA := uCA,rimAB := rAB,rimBC := rBC,rimCA := rCA }
  · intro x
    rw [mem_stackStep]
    constructor
    · rintro (⟨hx,hx'⟩ | hx)
      · exact Or.inl ⟨hx,(hs x hx).1 hx'⟩
      · exact Or.inr hx
    · rintro (⟨hx,hx'⟩ | hx)
      · exact Or.inl ⟨hx,(hs x hx).2 hx'⟩
      · exact Or.inr hx
  · intro x hx hgx u hu
    have := h3 x hx
    rw [(gtB_iff a b c x).2 hgx] at this
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,inABC,Bool.or_eq_true,
      beq_iff_eq] at this
    obtain ⟨p,q,r⟩ := x
    simp only [tmem] at hu
    simp only at this
    omega
  · intro x hx hxt
    have := h4 x hx
    rw [(tmemB_iff t x).2 hxt] at this
    simp at this
theorem pgood_base: Pgood [(0,1,2)] 3 := by
  intro T _
  refine ⟨id,fun _ => 0,fun v h1 h2 => absurd h2 (by omega),fun u v he hrim _ => ?_⟩
  exfalso
  obtain ⟨x,hx,-,hu,hv⟩ := he
  simp only [List.mem_singleton] at hx
  subst hx
  simp only [tmem] at hu hv
  omega
theorem pgood_stack: ∀ (gs fs: List (ℕ × ℕ × ℕ)) (t: ℕ),checkAll fs t gs = true →
    Pgood fs t → Pgood (stackFrom fs t gs) (t + gs.length)
  | [],fs,t,_,h => by simpa [stackFrom] using h
  | g :: gs,fs,t,hc,h => by
    simp only [checkAll,Bool.and_eq_true] at hc
    have hs: StepHyp fs (stackStep fs t g) t g.1 g.2.1 g.2.2 := stepHyp_of_check hc.1
    have := pgood_stack gs _ _ hc.2 (step hs h)
    rw [show t + (g :: gs).length = t + 1 + gs.length by simp only [List.length_cons]; omega]
    exact this
theorem sameTriangle_tmem {x y: ℕ × ℕ × ℕ} (h: sameTriangle x y = true) (u: ℕ) :
    tmem u x ↔ tmem u y := by
  obtain ⟨p,q,r⟩ := y
  simp only [sameTriangle,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> simp only [tmem] <;> omega
theorem stack_match {x: ℕ × ℕ × ℕ} (hx: x ∈ stackFinal) :
    ∃ y ∈ templateFaces,sameTriangle x y = true := by
  have := template_stacked.2.2.2
  rw [List.all_eq_true] at this
  exact List.any_eq_true.1 (this x hx)
theorem template_match {y: ℕ × ℕ × ℕ} (hy: y ∈ templateFaces) :
    (∃ x ∈ stackFinal,sameTriangle x y = true) ∧
    ∀ x ∈ stackFinal,∀ x' ∈ stackFinal,sameTriangle x y = true → sameTriangle x' y = true →
      x = x' := by
  have h := List.all_eq_true.1 match_check y hy
  rw [beq_iff_eq] at h
  have hmem: ∀ x ∈ stackFinal,sameTriangle x y = true →
      x ∈ stackFinal.filter fun x => sameTriangle x y := fun x hx h' => List.mem_filter.2 ⟨hx,h'⟩
  refine ⟨?_,fun x hx x' hx' h1 h2 =>
    eq_of_mem_of_length_le_one (le_of_eq h) (hmem x hx h1) (hmem x' hx' h2)⟩
  obtain ⟨z,hz⟩: ∃ z,z ∈ stackFinal.filter fun x => sameTriangle x y := by
    match hl: stackFinal.filter fun x => sameTriangle x y with
    | [] => rw [hl] at h; simp at h
    | z :: _ => exact ⟨z,List.mem_cons_self⟩
  rw [List.mem_filter] at hz
  exact ⟨z,hz.1,hz.2⟩
theorem rtg_cross {α: Type} {R: α → α → Prop} {P: α → Prop} {a b: α}
    (h: Relation.ReflTransGen R a b) (ha: P a) (hb: ¬ P b) :
    ∃ c d,R c d ∧ P c ∧ ¬ P d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b' c' _ hcd ih =>
    by_cases hb' : P b'
    · exact ⟨b',c',hcd,hb',hb⟩
    · exact ih hb'
theorem cutConn_final (T: ℕ → ℕ → Prop) (hT: FacesConnectedBy T): CutConn stackFinal T := by
  intro Φ ⟨x0,hx0,hΦ0⟩ ⟨x1,hx1,hΦ1⟩
  obtain ⟨y0,hy0,hs0⟩ := stack_match hx0
  obtain ⟨y1,hy1,hs1⟩ := stack_match hx1
  obtain ⟨c,d,⟨hc,hd,u,v,huv,huc,hvc,hud,hvd,hTuv⟩,⟨x,hx,hsx,hΦx⟩,hnd⟩ :=
    rtg_cross (P := fun y => ∃ x ∈ stackFinal,sameTriangle x y = true ∧ Φ x)
      (hT y0 hy0 y1 hy1) ⟨x0,hx0,hs0,hΦ0⟩
      (by
        rintro ⟨x,hx,hs,hΦ⟩
        rw [(template_match hy1).2 x hx x1 hx1 hs hs1] at hΦ
        exact hΦ1 hΦ)
  obtain ⟨x',hx',hsx'⟩ := (template_match hd).1
  refine ⟨x,hx,x',hx',hΦx,fun h => hnd ⟨x',hx',hsx',h⟩,u,v,huv,
    (sameTriangle_tmem hsx u).2 huc,(sameTriangle_tmem hsx v).2 hvc,
    (sameTriangle_tmem hsx' u).2 hud,(sameTriangle_tmem hsx' v).2 hvd,hTuv⟩
theorem fedge_template {u v: ℕ} (h: FEdge stackFinal u v) :
    ∃ f ∈ templateFaces,u ≠ v ∧ tmem u f ∧ tmem v f := by
  obtain ⟨x,hx,huv,hu,hv⟩ := h
  obtain ⟨y,hy,hs⟩ := stack_match hx
  exact ⟨y,hy,huv,(sameTriangle_tmem hs u).1 hu,(sameTriangle_tmem hs v).1 hv⟩
theorem tEdgeB_of_fedge {u v: ℕ} (h: FEdge stackFinal u v): tEdgeB u v = true := by
  obtain ⟨f,hf,huv,hu,hv⟩ := fedge_template h
  unfold tEdgeB
  rw [List.any_eq_true]
  refine ⟨f,hf,?_⟩
  obtain ⟨p,q,r⟩ := f
  simp only [tmem] at hu hv
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  omega
theorem lt71_of_fedge {u v: ℕ} (h: FEdge stackFinal u v): v < 71 := by
  obtain ⟨f,hf,-,-,hv⟩ := fedge_template h
  have := List.all_eq_true.1 templateFaces_check f hf
  simp only [decide_eq_true_eq] at this
  obtain ⟨p,q,r⟩ := f
  simp only [tmem] at hv
  simp only at this
  omega
theorem fedge_of_tEdgeB {u v: ℕ} (h: tEdgeB u v = true): FEdge stackFinal u v := by
  unfold tEdgeB at h
  obtain ⟨f,hf,hfuv⟩ := List.any_eq_true.1 h
  have hd := List.all_eq_true.1 templateFaces_check f hf
  simp only [decide_eq_true_eq] at hd
  obtain ⟨x,hx,hs⟩ := (template_match hf).1
  have key: u ≠ v ∧ tmem u f ∧ tmem v f := by
    obtain ⟨p,q,r⟩ := f
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hfuv
    simp only at hd
    simp only [tmem]
    omega
  exact ⟨x,hx,key.1,(sameTriangle_tmem hs u).2 key.2.1,(sameTriangle_tmem hs v).2 key.2.2⟩
end Forest
open Forest in
theorem forest_rimForest_of_connected (T: ℕ → ℕ → Prop) (hT: FacesConnectedBy T) :
    ∃ par: ℕ → ℕ,IsRimForest par ∧
      ∀ u v,tIntEdgeB u v = true → ¬ IsParentEdge par u v → T u v ∨ T v u := by
  have hP: Pgood stackFinal 71 := by
    have := pgood_stack templateBirth [(0,1,2)] 3 checkAll_template pgood_base
    rw [templateBirth_length] at this
    exact this
  obtain ⟨par,ht,hfor,hcov⟩ := hP T (cutConn_final T hT)
  refine ⟨par,⟨fun v hv => ?_,ht,fun v hv => (hfor v hv.1 hv.2).2⟩,fun u v he hpe => ?_⟩
  · have he := (hfor v hv.1 hv.2).1
    exact ⟨tEdgeB_of_fedge he,lt71_of_fedge he⟩
  · unfold tIntEdgeB at he
    rw [Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,
      decide_eq_false_iff_not] at he
    refine hcov u v (fedge_of_tEdgeB he.1) (by omega) (fun hpe' => hpe ?_)
    rcases hpe' with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · exact Or.inl ⟨⟨h1,h2⟩,h3⟩
    · exact Or.inr ⟨⟨h1,h2⟩,h3⟩
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
def cdet (a b: ℂ): ℝ := a.re * b.im - a.im * b.re
def cdot (a b: ℂ): ℝ := a.re * b.re + a.im * b.im
theorem cdet_eq_im (a b: ℂ): cdet a b = ((starRingEnd ℂ) a * b).im := by
  simp [cdet,mul_im]; ring
theorem cdot_eq_re (a b: ℂ): cdot a b = ((starRingEnd ℂ) a * b).re := by
  simp [cdot,mul_re]
theorem abs_cdet_le (a b: ℂ): |cdet a b| ≤ ‖a‖ * ‖b‖ := by
  rw [cdet_eq_im]
  calc |((starRingEnd ℂ) a * b).im| ≤ ‖(starRingEnd ℂ) a * b‖ := Complex.abs_im_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul,Complex.norm_conj]
theorem abs_cdot_le (a b: ℂ): |cdot a b| ≤ ‖a‖ * ‖b‖ := by
  rw [cdot_eq_re]
  calc |((starRingEnd ℂ) a * b).re| ≤ ‖(starRingEnd ℂ) a * b‖ := Complex.abs_re_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul,Complex.norm_conj]
theorem cdet_add_right (a b c: ℂ): cdet a (b + c) = cdet a b + cdet a c := by
  simp [cdet]; ring
theorem cdet_sub_left (a b c: ℂ): cdet (a - b) c = cdet a c - cdet b c := by
  simp [cdet]; ring
theorem cdet_sub_right (a b c: ℂ): cdet a (b - c) = cdet a b - cdet a c := by
  simp [cdet]; ring
theorem cdet_smul_left (r: ℝ) (a b: ℂ): cdet ((r: ℂ) * a) b = r * cdet a b := by
  simp [cdet]; ring
theorem cdet_smul_right (r: ℝ) (a b: ℂ): cdet a ((r: ℂ) * b) = r * cdet a b := by
  simp [cdet]; ring
theorem cdet_swap (a b: ℂ): cdet b a = - cdet a b := by simp [cdet]; ring
theorem cdet_I_right (a b: ℂ): cdet a (I * b) = cdot a b := by
  simp only [cdet,cdot,mul_re,mul_im,I_re,I_im]; ring
theorem cdot_comm (a b: ℂ): cdot a b = cdot b a := by simp [cdot]; ring
theorem cdot_add_right (a b c: ℂ): cdot a (b + c) = cdot a b + cdot a c := by
  simp [cdot]; ring
theorem cdot_sub_right (a b c: ℂ): cdot a (b - c) = cdot a b - cdot a c := by
  simp [cdot]; ring
theorem cdot_smul_right (r: ℝ) (a b: ℂ): cdot a ((r: ℂ) * b) = r * cdot a b := by
  simp [cdot]; ring
theorem cdot_self (a: ℂ): cdot a a = normSq a := by simp [cdot,normSq_apply]
theorem cdet_mul_mul (ρ a b: ℂ): cdet (ρ * a) (ρ * b) = normSq ρ * cdet a b := by
  simp [cdet,normSq_apply]; ring
theorem cdet_conj (a b: ℂ): cdet ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) = - cdet a b := by
  simp [cdet]; ring
theorem lagrange (a b: ℂ): cdot a b ^ 2 + cdet a b ^ 2 = normSq a * normSq b := by
  simp [cdot,cdet,normSq_apply]; ring
theorem normSq_sub_eq (u e: ℂ): normSq (u - e) = normSq u - 2 * cdot e u + normSq e := by
  simp [cdot,normSq_apply]; ring
theorem cdet_three (a b c y: ℂ) :
    cdet (b - a) (y - a) + cdet (c - b) (y - b) + cdet (a - c) (y - c) = cdet (b - a) (c - a) := by
  simp [cdet]; ring
def InsideTri (a b c y: ℂ): Prop :=
  (0 < cdet (b - a) (y - a) ∧ 0 < cdet (c - b) (y - b) ∧ 0 < cdet (a - c) (y - c)) ∨
  (cdet (b - a) (y - a) < 0 ∧ cdet (c - b) (y - b) < 0 ∧ cdet (a - c) (y - c) < 0)
theorem insideTri_rotate {a b c y: ℂ}: InsideTri a b c y ↔ InsideTri b c a y := by
  unfold InsideTri; constructor <;> rintro (⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩) <;> tauto
theorem insideTri_swap {a b c y: ℂ}: InsideTri a b c y ↔ InsideTri a c b y := by
  have e1: ∀ a b c: ℂ,cdet (c - a) (y - a) = - cdet (a - c) (y - c) := by
    intro a b c; simp [cdet]; ring
  have e2: ∀ a b c: ℂ,cdet (b - c) (y - c) = - cdet (c - b) (y - b) := by
    intro a b c; simp [cdet]; ring
  have e3: ∀ a b c: ℂ,cdet (a - b) (y - b) = - cdet (b - a) (y - a) := by
    intro a b c; simp [cdet]; ring
  unfold InsideTri
  rw [e1 a b c,e2 a b c,e3 a b c]
  constructor <;> rintro (⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩)
  · right; refine ⟨?_,?_,?_⟩ <;> linarith
  · left; refine ⟨?_,?_,?_⟩ <;> linarith
  · right; refine ⟨?_,?_,?_⟩ <;> linarith
  · left; refine ⟨?_,?_,?_⟩ <;> linarith
theorem insideTri_motion {ρ τ a b c y: ℂ} (hρ: ρ ≠ 0) :
    InsideTri (ρ * a + τ) (ρ * b + τ) (ρ * c + τ) (ρ * y + τ) ↔ InsideTri a b c y := by
  have hp: 0 < normSq ρ := normSq_pos.mpr hρ
  have e: ∀ u v w: ℂ,cdet ((ρ * v + τ) - (ρ * u + τ)) ((ρ * w + τ) - (ρ * u + τ)) =
      normSq ρ * cdet (v - u) (w - u) := by
    intro u v w
    rw [show (ρ * v + τ) - (ρ * u + τ) = ρ * (v - u) by ring,
      show (ρ * w + τ) - (ρ * u + τ) = ρ * (w - u) by ring,cdet_mul_mul]
  have hpos: ∀ x: ℝ,0 < normSq ρ * x ↔ 0 < x := fun x => mul_pos_iff_of_pos_left hp
  have hneg: ∀ x: ℝ,normSq ρ * x < 0 ↔ x < 0 := fun x => by
    constructor
    · intro h; by_contra h'; have := not_lt.mp h'; nlinarith
    · intro h; nlinarith
  unfold InsideTri
  rw [e a b y,e b c y,e c a y]
  simp only [hpos,hneg]
theorem insideTri_conj {a b c y: ℂ} :
    InsideTri ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) ((starRingEnd ℂ) c) ((starRingEnd ℂ) y) ↔
      InsideTri a b c y := by
  have e: ∀ u v w: ℂ,cdet ((starRingEnd ℂ) v - (starRingEnd ℂ) u)
      ((starRingEnd ℂ) w - (starRingEnd ℂ) u) = - cdet (v - u) (w - u) := by
    intro u v w; rw [← map_sub,← map_sub,cdet_conj]
  unfold InsideTri
  rw [e a b y,e b c y,e c a y]
  constructor <;> rintro (⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩)
  · right; refine ⟨?_,?_,?_⟩ <;> linarith
  · left; refine ⟨?_,?_,?_⟩ <;> linarith
  · right; refine ⟨?_,?_,?_⟩ <;> linarith
  · left; refine ⟨?_,?_,?_⟩ <;> linarith
def toC (v: E2): ℂ := ⟨v 0,v 1⟩
def ofC (z: ℂ): E2 := !₂[z.re,z.im]
@[simp] theorem toC_ofC (z: ℂ): toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC,ofC]
theorem dist_eq_norm_toC (v w: E2): dist v w = ‖toC v - toC w‖ := by
  rw [EuclideanSpace.dist_eq,Complex.norm_def,normSq_apply]
  simp [Fin.sum_univ_two,toC,Real.dist_eq,sq]
theorem interior_of_insideTri_pos {A B C Y: E2}
    (h1: 0 < cdet (toC B - toC A) (toC Y - toC A)) (h2: 0 < cdet (toC C - toC B) (toC Y - toC B))
    (h3: 0 < cdet (toC A - toC C) (toC Y - toC C)) :
    Y ∈ interior (convexHull ℝ ({A,B,C}: Set E2)) := by
  let g1: E2 → ℝ := fun z => cdet (toC B - toC A) (toC z - toC A)
  let g2: E2 → ℝ := fun z => cdet (toC C - toC B) (toC z - toC B)
  let g3: E2 → ℝ := fun z => cdet (toC A - toC C) (toC z - toC C)
  have hc1: Continuous g1 := by simp only [g1,cdet,toC,sub_re,sub_im]; fun_prop
  have hc2: Continuous g2 := by simp only [g2,cdet,toC,sub_re,sub_im]; fun_prop
  have hc3: Continuous g3 := by simp only [g3,cdet,toC,sub_re,sub_im]; fun_prop
  let O: Set E2 := {z | 0 < g1 z} ∩ {z | 0 < g2 z} ∩ {z | 0 < g3 z}
  have hO: IsOpen O :=
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)).inter
      (isOpen_lt continuous_const hc3)
  have hYO: Y ∈ O := ⟨⟨h1,h2⟩,h3⟩
  have hsub: O ⊆ convexHull ℝ ({A,B,C}: Set E2) := by
    rintro z ⟨⟨hz1,hz2⟩,hz3⟩
    have hz1' : 0 < g1 z := hz1
    have hz2' : 0 < g2 z := hz2
    have hz3' : 0 < g3 z := hz3
    set D := g1 z + g2 z + g3 z with hD
    have hDpos: 0 < D := by linarith
    have hA: A ∈ convexHull ℝ ({A,B,C}: Set E2) := subset_convexHull ℝ _ (by simp)
    have hB: B ∈ convexHull ℝ ({A,B,C}: Set E2) := subset_convexHull ℝ _ (by simp)
    have hC: C ∈ convexHull ℝ ({A,B,C}: Set E2) := subset_convexHull ℝ _ (by simp)
    have hcvx := convex_convexHull ℝ ({A,B,C}: Set E2)
    have hw: (g3 z / (g3 z + g1 z)) • B + (g1 z / (g3 z + g1 z)) • C ∈
        convexHull ℝ ({A,B,C}: Set E2) :=
      hcvx hB hC (by positivity) (by positivity) (by field_simp)
    have hz: z = (g2 z / D) • A + ((g3 z + g1 z) / D) •
        ((g3 z / (g3 z + g1 z)) • B + (g1 z / (g3 z + g1 z)) • C) := by
      have hne: g3 z + g1 z ≠ 0 := by positivity
      have hD0: D ≠ 0 := hDpos.ne'
      have e0: z 0 = (g2 z / D) * A 0 + ((g3 z + g1 z) / D) *
          ((g3 z / (g3 z + g1 z)) * B 0 + (g1 z / (g3 z + g1 z)) * C 0) := by
        field_simp
        simp only [hD,g1,g2,g3,cdet,toC,sub_re,sub_im]
        ring
      have e1: z 1 = (g2 z / D) * A 1 + ((g3 z + g1 z) / D) *
          ((g3 z / (g3 z + g1 z)) * B 1 + (g1 z / (g3 z + g1 z)) * C 1) := by
        field_simp
        simp only [hD,g1,g2,g3,cdet,toC,sub_re,sub_im]
        ring
      ext i
      fin_cases i
      · simp; linear_combination e0
      · simp; linear_combination e1
    rw [hz]
    exact hcvx hA hw (by positivity) (by positivity) (by field_simp; linarith)
  exact interior_maximal hsub hO hYO
theorem interior_of_insideTri {A B C Y: E2} (h: InsideTri (toC A) (toC B) (toC C) (toC Y)) :
    Y ∈ interior (convexHull ℝ ({A,B,C}: Set E2)) := by
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact interior_of_insideTri_pos h1 h2 h3
  · have h' : InsideTri (toC A) (toC C) (toC B) (toC Y) := insideTri_swap.mp (Or.inr ⟨h1,h2,h3⟩)
    rcases h' with ⟨k1,k2,k3⟩ | ⟨k1,k2,k3⟩
    · have := interior_of_insideTri_pos k1 k2 k3
      rwa [Set.pair_comm C B] at this
    · exfalso
      have := cdet_three (toC A) (toC B) (toC C) (toC Y)
      have := cdet_three (toC A) (toC C) (toC B) (toC Y)
      have e: cdet (toC C - toC A) (toC B - toC A) = - cdet (toC B - toC A) (toC C - toC A) :=
        cdet_swap _ _
      linarith
theorem sameSide_overlap {a b c c' : ℂ} (hc: 0 < cdet (b - a) (c - a))
    (hc' : 0 < cdet (b - a) (c' - a)) :
    ∃ y,InsideTri a b c y ∧ InsideTri b a c' y := by
  set D := cdet (b - a) (c - a)
  set D' := cdet (b - a) (c' - a)
  set X := cdet (c - b) (c' - b)
  set X' := cdet (a - c) (c' - c)
  set ε := D / (2 * (D + |X| + |X'|))
  have hden: 0 < D + |X| + |X'| := by positivity
  have hε: 0 < ε := by positivity
  have hε1: ε * (D + |X| + |X'|) = D / 2 := by
    simp only [ε]; field_simp
  have hε2: ε < 1 := by
    have: ε * (D + |X| + |X'|) < 1 * (D + |X| + |X'|) := by
      rw [hε1]; nlinarith [abs_nonneg X,abs_nonneg X']
    exact lt_of_mul_lt_mul_right this hden.le
  refine ⟨((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c',Or.inl ⟨?_,?_,?_⟩,Or.inr ⟨?_,?_,?_⟩⟩
  · have: cdet (b - a) (((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c' - a) = ε * D' := by
      simp only [D',cdet]; simp; ring
    rw [this]; positivity
  · have: cdet (c - b) (((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c' - b) =
        (1 - ε) * D / 2 + ε * X := by
      simp only [D,X,cdet]; simp; ring
    rw [this]
    have := neg_abs_le X
    nlinarith [abs_nonneg X',abs_nonneg X]
  · have: cdet (a - c) (((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c' - c) =
        (1 - ε) * D / 2 + ε * X' := by
      simp only [D,X',cdet]; simp; ring
    rw [this]
    have := neg_abs_le X'
    nlinarith [abs_nonneg X',abs_nonneg X]
  · have: cdet (a - b) (((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c' - b) = - (ε * D') := by
      simp only [D',cdet]; simp; ring
    rw [this]; have: 0 < ε * D' := by positivity
    linarith
  · have: cdet (c' - a) (((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c' - a) =
        - ((1 - ε) * D' / 2) := by
      simp only [D',cdet]; simp; ring
    rw [this]; have: 0 < (1 - ε) * D' / 2 := by
      have: 0 < 1 - ε := by linarith
      positivity
    linarith
  · have: cdet (b - c') (((1 - ε) / 2: ℝ) * (a + b) + (ε: ℂ) * c' - c') =
        - ((1 - ε) * D' / 2) := by
      simp only [D',cdet]; simp; ring
    rw [this]; have: 0 < (1 - ε) * D' / 2 := by
      have: 0 < 1 - ε := by linarith
      positivity
    linarith
theorem nearHinge_inside {a b c a' b' c' : ℂ} (l: ℝ)
    (h1: 0 < cdet (b - a) ((a' + (l: ℂ) * (b' - a')) - (a + (l: ℂ) * (b - a))))
    (h2: ‖c - b‖ * ‖(a' + (l: ℂ) * (b' - a')) - (a + (l: ℂ) * (b - a))‖ <
      2 * cdet (c - b) ((a + (l: ℂ) * (b - a)) - b))
    (h3: ‖a - c‖ * ‖(a' + (l: ℂ) * (b' - a')) - (a + (l: ℂ) * (b - a))‖ <
      2 * cdet (a - c) ((a + (l: ℂ) * (b - a)) - c))
    (h4: 0 < cdet (a' - b') ((a + (l: ℂ) * (b - a)) - (a' + (l: ℂ) * (b' - a'))))
    (h5: ‖c' - a'‖ * ‖(a + (l: ℂ) * (b - a)) - (a' + (l: ℂ) * (b' - a'))‖ <
      2 * cdet (c' - a') ((a' + (l: ℂ) * (b' - a')) - a'))
    (h6: ‖b' - c'‖ * ‖(a + (l: ℂ) * (b - a)) - (a' + (l: ℂ) * (b' - a'))‖ <
      2 * cdet (b' - c') ((a' + (l: ℂ) * (b' - a')) - c')) :
    InsideTri a b c (((a + (l: ℂ) * (b - a)) + (a' + (l: ℂ) * (b' - a'))) / 2) ∧
      InsideTri b' a' c' (((a + (l: ℂ) * (b - a)) + (a' + (l: ℂ) * (b' - a'))) / 2) := by
  set m := a + (l: ℂ) * (b - a)
  set m' := a' + (l: ℂ) * (b' - a')
  have ey: ((m + m') / 2: ℂ) = m + ((1 / 2: ℝ): ℂ) * (m' - m) := by push_cast; ring
  have ey' : ((m + m') / 2: ℂ) = m' + ((1 / 2: ℝ): ℂ) * (m - m') := by push_cast; ring
  have key: ∀ u v w: ℂ,cdet u (v + ((1 / 2: ℝ): ℂ) * w) = cdet u v + (1 / 2) * cdet u w := by
    intro u v w; rw [cdet_add_right,cdet_smul_right]
  have hm: cdet (b - a) (m - a) = 0 := by
    simp only [m,cdet]; simp; ring
  have hm' : cdet (a' - b') (m' - b') = 0 := by
    simp only [m',cdet]; simp; ring
  have b1 := abs_cdet_le (c - b) (m' - m)
  have b2 := abs_cdet_le (a - c) (m' - m)
  have b3 := abs_cdet_le (c' - a') (m - m')
  have b4 := abs_cdet_le (b' - c') (m - m')
  refine ⟨Or.inl ⟨?_,?_,?_⟩,Or.inl ⟨?_,?_,?_⟩⟩
  · rw [ey,show m + ((1 / 2: ℝ): ℂ) * (m' - m) - a = (m - a) + ((1 / 2: ℝ): ℂ) * (m' - m) by
      ring,key,hm]
    linarith
  · rw [ey,show m + ((1 / 2: ℝ): ℂ) * (m' - m) - b = (m - b) + ((1 / 2: ℝ): ℂ) * (m' - m) by
      ring,key]
    have := neg_abs_le (cdet (c - b) (m' - m))
    linarith
  · rw [ey,show m + ((1 / 2: ℝ): ℂ) * (m' - m) - c = (m - c) + ((1 / 2: ℝ): ℂ) * (m' - m) by
      ring,key]
    have := neg_abs_le (cdet (a - c) (m' - m))
    linarith
  · rw [ey',show m' + ((1 / 2: ℝ): ℂ) * (m - m') - b' =
      (m' - b') + ((1 / 2: ℝ): ℂ) * (m - m') by ring,key,hm']
    linarith
  · rw [ey',show m' + ((1 / 2: ℝ): ℂ) * (m - m') - a' =
      (m' - a') + ((1 / 2: ℝ): ℂ) * (m - m') by ring,key]
    have := neg_abs_le (cdet (c' - a') (m - m'))
    linarith
  · rw [ey',show m' + ((1 / 2: ℝ): ℂ) * (m - m') - c' =
      (m' - c') + ((1 / 2: ℝ): ℂ) * (m - m') by ring,key]
    have := neg_abs_le (cdet (b' - c') (m - m'))
    linarith
theorem apex_unique {e u₁ u₂: ℂ} (he: e ≠ 0) (h1: normSq u₁ = normSq u₂)
    (h2: normSq (u₁ - e) = normSq (u₂ - e)) (h3: 0 < cdet e u₁) (h4: 0 < cdet e u₂) :
    u₁ = u₂ := by
  have hd: cdot e u₁ = cdot e u₂ := by
    rw [normSq_sub_eq,normSq_sub_eq,h1] at h2; linarith
  have l1 := lagrange e u₁
  have l2 := lagrange e u₂
  have hc: cdet e u₁ = cdet e u₂ := by
    have: cdet e u₁ ^ 2 = cdet e u₂ ^ 2 := by rw [hd,h1] at l1; linarith
    have := (sq_eq_sq₀ h3.le h4.le).mp this
    exact this
  have hne: 0 < normSq e := normSq_pos.mpr he
  simp only [cdot,cdet] at hd hc
  rw [normSq_apply] at hne
  apply Complex.ext
  · have: (e.re * e.re + e.im * e.im) * (u₁.re - u₂.re) = 0 := by
      linear_combination e.re * hd - e.im * hc
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · have: (e.re * e.re + e.im * e.im) * (u₁.im - u₂.im) = 0 := by
      linear_combination e.im * hd + e.re * hc
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
theorem direct_congr {a b c a' b' c' : ℂ} (h: 0 < cdet (b - a) (c - a))
    (h' : 0 < cdet (b' - a') (c' - a')) (hab: normSq (b - a) = normSq (b' - a'))
    (hac: normSq (c - a) = normSq (c' - a')) (hbc: normSq (c - b) = normSq (c' - b')) :
    ∃ ρ τ: ℂ,normSq ρ = 1 ∧ a' = ρ * a + τ ∧ b' = ρ * b + τ ∧ c' = ρ * c + τ := by
  have hba: b - a ≠ 0 := by
    intro h0; rw [h0] at h; simp [cdet] at h
  have hba' : normSq (b - a) ≠ 0 := by rwa [Ne,normSq_eq_zero]
  set ρ := (b' - a') / (b - a)
  have hρ: normSq ρ = 1 := by
    simp only [ρ,map_div₀,← hab]; field_simp
  have hρb: ρ * (b - a) = b' - a' := by simp only [ρ]; field_simp
  refine ⟨ρ,a' - ρ * a,hρ,by ring,by linear_combination -hρb,?_⟩
  have hu: c' - a' = ρ * (c - a) := by
    apply apex_unique (e := b' - a')
    · intro h0; rw [h0] at h'; simp [cdet] at h'
    · rw [map_mul,hρ,one_mul,hac]
    · rw [show c' - a' - (b' - a') = c' - b' by ring,← hρb,
        show ρ * (c - a) - ρ * (b - a) = ρ * (c - b) by ring,map_mul,hρ,one_mul,hbc]
    · exact h'
    · rw [← hρb,cdet_mul_mul,hρ,one_mul]; exact h
  linear_combination hu
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
def flatK (t: ℝ) (G: ℂ): ℝ := t / (1 + Real.sqrt (1 + t * normSq G))
def flat (t: ℝ) (G p: ℂ): ℂ := p + ((flatK t G * cdot G p: ℝ): ℂ) * G
section
variable {t: ℝ} (ht: 0 ≤ t) (G: ℂ)
include ht
theorem one_le_sqrt_flat: 1 ≤ Real.sqrt (1 + t * normSq G) := by
  calc (1: ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [normSq_nonneg G])
theorem flatK_nonneg: 0 ≤ flatK t G := by
  unfold flatK; have := one_le_sqrt_flat ht G; positivity
theorem flatK_le: flatK t G ≤ t / 2 := by
  unfold flatK
  have := one_le_sqrt_flat ht G
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith
theorem flatK_spec: 2 * flatK t G + flatK t G ^ 2 * normSq G = t := by
  unfold flatK
  set S := Real.sqrt (1 + t * normSq G)
  have hS: S ^ 2 = 1 + t * normSq G := Real.sq_sqrt (by nlinarith [normSq_nonneg G])
  have h1: 1 ≤ S := one_le_sqrt_flat ht G
  have hne: (1 + S) ≠ 0 := by linarith
  field_simp
  nlinarith [hS]
theorem abs_flatK_sub_le: |flatK t G - t / 2| ≤ t ^ 2 * normSq G / 8 := by
  have hk0 := flatK_nonneg ht G
  have hk1 := flatK_le ht G
  have hs := flatK_spec ht G
  rw [abs_of_nonpos (by linarith)]
  have: t / 2 - flatK t G = flatK t G ^ 2 * normSq G / 2 := by linarith
  rw [neg_sub,this]
  have hn := normSq_nonneg G
  have: flatK t G ^ 2 ≤ (t / 2) ^ 2 := pow_le_pow_left₀ hk0 hk1 2
  nlinarith
end
theorem flat_add (t: ℝ) (G p q: ℂ): flat t G (p + q) = flat t G p + flat t G q := by
  simp only [flat,cdot_add_right]; push_cast; ring
theorem flat_sub (t: ℝ) (G p q: ℂ): flat t G p - flat t G q = flat t G (p - q) := by
  simp only [flat,cdot_sub_right]; push_cast; ring
theorem flat_smul (t: ℝ) (G: ℂ) (r: ℝ) (p: ℂ): flat t G ((r: ℂ) * p) = (r: ℂ) * flat t G p := by
  simp only [flat,cdot_smul_right]; push_cast; ring
theorem normSq_flat {t: ℝ} (ht: 0 ≤ t) (G u: ℂ) :
    normSq (flat t G u) = normSq u + t * cdot G u ^ 2 := by
  have hs := flatK_spec ht G
  have e: normSq (flat t G u) = normSq u + cdot G u ^ 2 * (2 * flatK t G + flatK t G ^ 2 * normSq G) := by
    simp only [flat,normSq_apply,cdot,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
    ring
  rw [e,hs]; ring
theorem cdet_flat (t: ℝ) (G u v: ℂ) :
    cdet (flat t G u) (flat t G v) = (1 + flatK t G * normSq G) * cdet u v := by
  simp only [flat,cdet,cdot,normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring
theorem norm_flat_sub_le {t: ℝ} (ht: 0 ≤ t) (G u: ℂ) :
    ‖flat t G u - u‖ ≤ t / 2 * ‖G‖ ^ 2 * ‖u‖ := by
  have e: flat t G u - u = ((flatK t G * cdot G u: ℝ): ℂ) * G := by simp [flat]
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (flatK_nonneg ht G)]
  have h1 := abs_cdot_le G u
  have h2 := flatK_le ht G
  have h3 := flatK_nonneg ht G
  have hG := norm_nonneg G
  have hu := norm_nonneg u
  calc flatK t G * |cdot G u| * ‖G‖ ≤ (t / 2) * (‖G‖ * ‖u‖) * ‖G‖ := by gcongr
    _ = t / 2 * ‖G‖ ^ 2 * ‖u‖ := by ring
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
def Pc (i: ℕ): ℂ := ⟨((tP i).1: ℝ),((tP i).2: ℝ)⟩
def hasDEdge (f: ℕ × ℕ × ℕ) (u v: ℕ): Bool :=
  (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v)
def nbrs (z: ℕ): List ℕ := (List.range 71).filter (fun w => tEdgeB z w)
def facesAt (z: ℕ): List (ℕ × ℕ × ℕ) := templateFaces.filter (fun f => tmemB z f)
theorem tmem_of_hasDEdge {f: ℕ × ℕ × ℕ} {u v: ℕ} (h: hasDEdge f u v = true) :
    tmem u f ∧ tmem v f := by
  obtain ⟨a,b,c⟩ := f
  simp only [hasDEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  simp only [tmem]
  rcases h with (⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨h1,h2⟩ <;> subst h1 h2 <;> simp
theorem succIn_of_hasDEdge {f: ℕ × ℕ × ℕ} {u v: ℕ} (h: hasDEdge f u v = true) (hf: f.1 ≠ f.2.1)
    (hf2: f.2.1 ≠ f.2.2) (hf3: f.1 ≠ f.2.2): succIn u f = v := by
  obtain ⟨a,b,c⟩ := f
  simp only [hasDEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  simp only at hf hf2 hf3
  rcases h with (⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨h1,h2⟩ <;> subst h1 h2 <;>
    simp [succIn,Ne.symm hf,Ne.symm hf2,Ne.symm hf3]
theorem tEdgeB_comm (u v: ℕ): tEdgeB u v = tEdgeB v u := by
  rw [Bool.eq_iff_iff]
  simp only [tEdgeB,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor <;> rintro ⟨f,hf,h⟩ <;> exact ⟨f,hf,by tauto⟩
theorem face_facts: ∀ f ∈ templateFaces,
    2 ^ 54 ≤ orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) ∧
    f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2 ∧ f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71 := by
  decide +kernel
theorem grad_small: ∀ f ∈ templateFaces,(grad f).1 ^ 2 + (grad f).2 ^ 2 < 25 := by
  decide +kernel
theorem row_in_triangle: ∀ i < 71,0 ≤ (templateRow i).1 ∧ 0 ≤ (templateRow i).2.1 ∧
    (templateRow i).1 + (templateRow i).2.1 ≤ 2 ^ 168 := by
  decide +kernel
theorem row_distinct: ∀ i < 71,∀ j < 71,i ≠ j →
    ((templateRow i).1 ≠ (templateRow j).1 ∨ (templateRow i).2.1 ≠ (templateRow j).2.1) := by
  decide +kernel
theorem tEdgeB_lt {u v: ℕ} (h: tEdgeB u v = true): u < 71 ∧ v < 71 ∧ u ≠ v := by
  simp only [tEdgeB,List.any_eq_true] at h
  obtain ⟨f,hf,h⟩ := h
  have := face_facts f hf
  obtain ⟨a,b,c⟩ := f
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  simp only at this
  omega
def edgeOK (u v: ℕ): Bool :=
  decide (leftFace u v ∈ templateFaces) && decide (leftFace v u ∈ templateFaces) &&
  hasDEdge (leftFace u v) u v && hasDEdge (leftFace v u) v u &&
  !tmemB (succIn v (leftFace u v)) (leftFace v u) &&
  !tmemB (succIn u (leftFace v u)) (leftFace u v) &&
  decide (2 ^ 104 ≤ ((templateRow u).1 - (templateRow v).1) ^ 2 +
    ((templateRow u).2.1 - (templateRow v).2.1) ^ 2)
def vertexOK (z: ℕ): Bool :=
  ((nbrs z).map (leftFace z)).isPerm (facesAt z) &&
  ((nbrs z).map (fun w => leftFace w z)).isPerm (facesAt z) &&
  (nbrs z).all (fun w => edgeOK z w)
theorem vertexOK_0: ∀ i < 4,vertexOK (i + 3) = true := by decide +kernel
theorem vertexOK_1: ∀ i < 4,vertexOK (i + 7) = true := by decide +kernel
theorem vertexOK_2: ∀ i < 4,vertexOK (i + 11) = true := by decide +kernel
theorem vertexOK_3: ∀ i < 4,vertexOK (i + 15) = true := by decide +kernel
theorem vertexOK_4: ∀ i < 4,vertexOK (i + 19) = true := by decide +kernel
theorem vertexOK_5: ∀ i < 4,vertexOK (i + 23) = true := by decide +kernel
theorem vertexOK_6: ∀ i < 4,vertexOK (i + 27) = true := by decide +kernel
theorem vertexOK_7: ∀ i < 4,vertexOK (i + 31) = true := by decide +kernel
theorem vertexOK_8: ∀ i < 4,vertexOK (i + 35) = true := by decide +kernel
theorem vertexOK_9: ∀ i < 4,vertexOK (i + 39) = true := by decide +kernel
theorem vertexOK_10: ∀ i < 4,vertexOK (i + 43) = true := by decide +kernel
theorem vertexOK_11: ∀ i < 4,vertexOK (i + 47) = true := by decide +kernel
theorem vertexOK_12: ∀ i < 4,vertexOK (i + 51) = true := by decide +kernel
theorem vertexOK_13: ∀ i < 4,vertexOK (i + 55) = true := by decide +kernel
theorem vertexOK_14: ∀ i < 4,vertexOK (i + 59) = true := by decide +kernel
theorem vertexOK_15: ∀ i < 4,vertexOK (i + 63) = true := by decide +kernel
theorem vertexOK_16: ∀ i < 4,vertexOK (i + 67) = true := by decide +kernel
theorem vertexOK_all: ∀ z,3 ≤ z → z < 71 → vertexOK z = true := by
  intro z h1 h2
  have hk: (z - 3) / 4 < 17 := by omega
  have hi: (z - 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hz: z = (z - 3) % 4 + (4 * ((z - 3) / 4) + 3) := by omega
  rw [hz]
  generalize (z - 3) / 4 = k at hk
  generalize (z - 3) % 4 = i at hi
  interval_cases k
  · exact vertexOK_0 i hi
  · exact vertexOK_1 i hi
  · exact vertexOK_2 i hi
  · exact vertexOK_3 i hi
  · exact vertexOK_4 i hi
  · exact vertexOK_5 i hi
  · exact vertexOK_6 i hi
  · exact vertexOK_7 i hi
  · exact vertexOK_8 i hi
  · exact vertexOK_9 i hi
  · exact vertexOK_10 i hi
  · exact vertexOK_11 i hi
  · exact vertexOK_12 i hi
  · exact vertexOK_13 i hi
  · exact vertexOK_14 i hi
  · exact vertexOK_15 i hi
  · exact vertexOK_16 i hi
theorem hub_nbrs: (nbrs 3).isPerm hubSpokes = true := by decide +kernel
theorem hub_fan_0: ∀ q < 8,leftFace (hubSpokes.getD ((q + 1) % 16) 0) 3 =
    leftFace 3 (hubSpokes.getD q 0) := by
  decide +kernel
theorem hub_fan_1: ∀ q < 8,leftFace (hubSpokes.getD ((q + 9) % 16) 0) 3 =
    leftFace 3 (hubSpokes.getD (q + 8) 0) := by
  decide +kernel
theorem hub_fan: ∀ q < 16,leftFace (hubSpokes.getD ((q + 1) % 16) 0) 3 =
    leftFace 3 (hubSpokes.getD q 0) := by
  intro q hq
  by_cases h: q < 8
  · exact hub_fan_0 q h
  · have := hub_fan_1 (q - 8) (by omega)
    rwa [show q - 8 + 9 = q + 1 by omega,show q - 8 + 8 = q by omega] at this
theorem hub_faces: leftFace 3 0 = (0,4,3) ∧ leftFace 3 14 = (3,14,15) := by decide +kernel
def bfsFaces: List (ℕ × ℕ × ℕ) := [(0,1,8),(1,10,8),(0,8,9),(1,38,10),(8,10,35),(8,32,9),(0,9,29),(1,39,38),(7,10,38),(7,35,10),(8,35,36),(8,33,32),(7,9,32),(7,29,9),(0,29,30),(1,7,39),(38,39,40),(7,38,40),(7,37,35),(35,37,36),(7,8,36),(7,33,8),(32,33,34),(7,32,34),(7,31,29),(29,31,30),(0,30,7),(1,4,7),(7,40,39),(7,36,37),(7,34,33),(7,30,31),(0,7,4),(1,27,4),(0,4,3),(1,26,27),(4,27,28),(3,4,5),(0,3,2),(1,6,26),(26,28,27),(4,28,26),(4,24,5),(1,3,5),(2,3,51),(1,5,6),(4,26,6),(4,25,24),(5,24,23),(1,11,3),(3,52,51),(2,51,50),(5,23,6),(4,6,23),(4,23,25),(23,24,25),(1,12,11),(3,11,17),(3,50,52),(50,51,52),(2,50,16),(1,2,12),(11,12,42),(11,18,17),(3,17,14),(3,16,50),(2,16,15),(2,13,12),(12,41,42),(11,42,43),(11,56,18),(17,18,53),(14,17,54),(3,14,15),(3,47,16),(15,16,47),(2,15,14),(2,44,13),(12,13,41),(41,43,42),(11,43,41),(11,57,56),(14,18,56),(14,53,18),(17,53,54),(14,54,55),(3,15,48),(3,49,47),(15,47,48),(2,14,19),(2,45,44),(11,13,44),(11,41,13),(11,14,57),(56,57,58),(14,56,58),(14,55,53),(53,55,54),(3,48,49),(47,49,48),(11,19,14),(2,19,60),(2,11,45),(44,45,46),(11,44,46),(14,58,57),(11,69,19),(19,61,60),(2,60,59),(2,20,11),(11,46,45),(11,68,69),(19,69,70),(19,59,61),(59,60,61),(2,59,21),(2,21,20),(11,20,22),(11,22,68),(68,70,69),(19,70,68),(19,21,59),(20,21,62),(20,65,22),(19,68,22),(19,62,21),(20,62,63),(20,66,65),(19,22,65),(19,64,62),(62,64,63),(19,20,63),(19,66,20),(65,66,67),(19,65,67),(19,63,64),(19,67,66)]
def dualEdges: List (ℕ × ℕ) := [(1,8),(8,0),(1,10),(10,8),(8,9),(9,0),(1,38),(38,10),(10,35),(35,8),(8,32),(32,9),(9,29),(29,0),(1,39),(39,38),(38,7),(7,35),(35,36),(36,8),(8,33),(33,32),(32,7),(7,29),(29,30),(30,0),(1,7),(7,39),(7,37),(7,33),(7,31),(7,0),(1,4),(4,0),(1,27),(27,4),(4,3),(3,0),(1,26),(26,27),(28,4),(4,5),(5,3),(3,2),(1,6),(6,26),(4,24),(24,5),(1,3),(3,51),(51,2),(5,6),(6,4),(4,25),(25,24),(1,11),(11,3),(3,52),(52,51),(50,2),(1,12),(12,11),(11,17),(17,3),(3,50),(16,2),(2,12),(12,42),(42,11),(11,18),(18,17),(17,14),(14,3),(3,16),(16,15),(15,2),(2,13),(13,12),(41,42),(43,11),(11,56),(56,18),(18,53),(53,17),(54,14),(15,3),(3,47),(47,15),(14,2),(2,44),(44,13),(13,41),(11,57),(57,56),(56,14),(14,53),(53,54),(48,3),(49,47),(14,19),(19,2),(2,45),(45,44),(44,11),(14,57),(11,19),(19,60),(60,2),(2,11),(11,45),(11,69),(69,19),(19,61),(61,60),(59,2),(2,20),(20,11),(11,68),(68,69),(70,19),(19,59),(21,20),(20,22),(22,68),(19,21),(62,20),(20,65),(65,22),(19,62),(62,63),(63,20),(20,66),(66,65),(65,19),(19,64),(19,66)]
def face0: ℕ × ℕ × ℕ := (0,1,8)
theorem face0_mem: face0 ∈ templateFaces := by decide +kernel
theorem bfsFaces_facts: bfsFaces.getD 0 (0,0,0) = face0 ∧ bfsFaces.length = 137 ∧
    ∀ f ∈ templateFaces,f ∈ bfsFaces := by
  decide +kernel
def bfsStepOK (i: ℕ): Prop :=
  tIntEdgeB (dualEdges.getD i (0,0)).1 (dualEdges.getD i (0,0)).2 = true ∧
  leftFace (dualEdges.getD i (0,0)).1 (dualEdges.getD i (0,0)).2 ∈ bfsFaces.take (i + 1) ∧
  leftFace (dualEdges.getD i (0,0)).2 (dualEdges.getD i (0,0)).1 = bfsFaces.getD (i + 1) (0,0,0)
instance (i: ℕ): Decidable (bfsStepOK i) := by unfold bfsStepOK; infer_instance
theorem bfsStepOK_0: ∀ i < 17,bfsStepOK (i + 0) := by decide +kernel
theorem bfsStepOK_1: ∀ i < 17,bfsStepOK (i + 17) := by decide +kernel
theorem bfsStepOK_2: ∀ i < 17,bfsStepOK (i + 34) := by decide +kernel
theorem bfsStepOK_3: ∀ i < 17,bfsStepOK (i + 51) := by decide +kernel
theorem bfsStepOK_4: ∀ i < 17,bfsStepOK (i + 68) := by decide +kernel
theorem bfsStepOK_5: ∀ i < 17,bfsStepOK (i + 85) := by decide +kernel
theorem bfsStepOK_6: ∀ i < 17,bfsStepOK (i + 102) := by decide +kernel
theorem bfsStepOK_7: ∀ i < 17,bfsStepOK (i + 119) := by decide +kernel
theorem bfsStepOK_all: ∀ i < 136,bfsStepOK i := by
  intro z h2
  have hk: z / 17 < 8 := by omega
  have hi: z % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have hz: z = z % 17 + 17 * (z / 17) := by omega
  rw [hz]
  generalize z / 17 = k at hk
  generalize z % 17 = i at hi
  interval_cases k
  · exact bfsStepOK_0 i hi
  · exact bfsStepOK_1 i hi
  · exact bfsStepOK_2 i hi
  · exact bfsStepOK_3 i hi
  · exact bfsStepOK_4 i hi
  · exact bfsStepOK_5 i hi
  · exact bfsStepOK_6 i hi
  · exact bfsStepOK_7 i hi
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
theorem dual_closed (C: ℕ × ℕ × ℕ → Prop) (h0: C face0)
    (hC: ∀ u v,tIntEdgeB u v = true → C (leftFace u v) → C (leftFace v u)) :
    ∀ f ∈ templateFaces,C f := by
  have key: ∀ n,n ≤ 137 → ∀ g ∈ bfsFaces.take n,C g := by
    intro n
    induction n with
    | zero => intro _ g hg; simp at hg
    | succ n ih =>
      intro hn g hg
      rw [List.take_add_one] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ih (by omega) g hg
      · have hlen: n < bfsFaces.length := by rw [bfsFaces_facts.2.1]; omega
        rw [List.getElem?_eq_getElem hlen] at hg
        simp only [Option.toList_some,List.mem_singleton] at hg
        subst hg
        rcases n with _ | i
        · have := bfsFaces_facts.1
          have e: bfsFaces.getD 0 (0,0,0) = bfsFaces[0] := by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some]
          rw [e] at this
          rw [this]; exact h0
        · obtain ⟨h1,h2,h3⟩ := bfsStepOK_all i (by omega)
          have e: bfsFaces.getD (i + 1) (0,0,0) = bfsFaces[i + 1] := by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some]
          rw [e] at h3
          rw [← h3]
          exact hC _ _ h1 (ih (by omega) _ h2)
  intro f hf
  have := bfsFaces_facts
  exact key 137 le_rfl f (by rw [List.take_of_length_le (by omega)]; exact this.2.2 f hf)
structure EdgeFacts (u v: ℕ): Prop where
  memL: leftFace u v ∈ templateFaces
  memR: leftFace v u ∈ templateFaces
  dL: hasDEdge (leftFace u v) u v = true
  dR: hasDEdge (leftFace v u) v u = true
  thirdL: tmemB (succIn v (leftFace u v)) (leftFace v u) = false
  thirdR: tmemB (succIn u (leftFace v u)) (leftFace u v) = false
  long: 2 ^ 104 ≤ ((templateRow u).1 - (templateRow v).1) ^ 2 +
    ((templateRow u).2.1 - (templateRow v).2.1) ^ 2
theorem edgeFacts_of_edgeOK {u v: ℕ} (h: edgeOK u v = true): EdgeFacts u v := by
  simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩
theorem EdgeFacts.symm {u v: ℕ} (h: EdgeFacts u v): EdgeFacts v u :=
  ⟨h.memR,h.memL,h.dR,h.dL,h.thirdR,h.thirdL,by have := h.long; nlinarith⟩
theorem mem_nbrs {z w: ℕ}: w ∈ nbrs z ↔ tEdgeB z w = true := by
  simp only [nbrs,List.mem_filter,List.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(tEdgeB_lt h).2.1,h⟩
theorem nbrs_nodup (z: ℕ): (nbrs z).Nodup := (List.nodup_range).filter _
theorem edgeFacts_of_interior {z w: ℕ} (hz: 3 ≤ z) (h: tEdgeB z w = true): EdgeFacts z w := by
  have hv := vertexOK_all z hz (tEdgeB_lt h).1
  simp only [vertexOK,Bool.and_eq_true,List.all_eq_true] at hv
  exact edgeFacts_of_edgeOK (hv.2 w (mem_nbrs.mpr h))
theorem edgeFacts_of_int {u v: ℕ} (h: tIntEdgeB u v = true): EdgeFacts u v := by
  simp only [tIntEdgeB,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not,not_lt] at h
  obtain ⟨he,hu | hv⟩ := h
  · exact edgeFacts_of_interior hu he
  · exact (edgeFacts_of_interior hv (by rw [tEdgeB_comm]; exact he)).symm
theorem tIntEdgeB_of_interior {z w: ℕ} (hz: 3 ≤ z) (h: tEdgeB z w = true) :
    tIntEdgeB z w = true := by
  simp only [tIntEdgeB,h,Bool.true_and,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not,not_lt]
  exact Or.inl hz
theorem tIntEdgeB_comm (u v: ℕ): tIntEdgeB u v = tIntEdgeB v u := by
  simp only [tIntEdgeB,tEdgeB_comm u v,Bool.and_comm (decide (u < 3))]
theorem fan_perm_left {z: ℕ} (hz: 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (leftFace z)).Perm (facesAt z) := by
  have hv := vertexOK_all z hz hz'
  simp only [vertexOK,Bool.and_eq_true] at hv
  exact List.isPerm_iff.mp hv.1.1
theorem fan_perm_right {z: ℕ} (hz: 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (fun w => leftFace w z)).Perm (facesAt z) := by
  have hv := vertexOK_all z hz hz'
  simp only [vertexOK,Bool.and_eq_true] at hv
  exact List.isPerm_iff.mp hv.1.2
theorem succIn_leftFace {z w: ℕ} (hz: 3 ≤ z) (h: tEdgeB z w = true) :
    succIn z (leftFace z w) = w := by
  have e := edgeFacts_of_interior hz h
  have hf := face_facts _ e.memL
  exact succIn_of_hasDEdge e.dL hf.2.1 hf.2.2.1 hf.2.2.2.1
theorem Pc_re (i: ℕ): (Pc i).re = ((templateRow i).1: ℝ) / 2 ^ 168 := by
  simp [Pc,tP]
theorem Pc_im (i: ℕ): (Pc i).im = ((templateRow i).2.1: ℝ) / 2 ^ 168 := by
  simp [Pc,tP]
theorem normSq_Pc_le {i: ℕ} (hi: i < 71): normSq (Pc i) ≤ 1 := by
  obtain ⟨h1,h2,h3⟩ := row_in_triangle i hi
  have h1' : (0: ℝ) ≤ (templateRow i).1 := by exact_mod_cast h1
  have h2' : (0: ℝ) ≤ (templateRow i).2.1 := by exact_mod_cast h2
  have h3' : ((templateRow i).1: ℝ) + (templateRow i).2.1 ≤ 2 ^ 168 := by exact_mod_cast h3
  rw [normSq_apply,Pc_re,Pc_im]
  set x := ((templateRow i).1: ℝ)
  set y := ((templateRow i).2.1: ℝ)
  have hp: (0: ℝ) < 2 ^ 168 := by positivity
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,div_le_one (by positivity)]
  nlinarith
theorem norm_Pc_le {i: ℕ} (hi: i < 71): ‖Pc i‖ ≤ 1 := by
  rw [Complex.norm_def]
  calc Real.sqrt (normSq (Pc i)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (normSq_Pc_le hi)
    _ = 1 := Real.sqrt_one
theorem normSq_edge_ge {u v: ℕ} (h: tIntEdgeB u v = true) :
    (1 / 2: ℝ) ^ 232 ≤ normSq (Pc u - Pc v) := by
  have hl := (edgeFacts_of_int h).long
  have hl' : (2: ℝ) ^ 104 ≤ (((templateRow u).1: ℝ) - (templateRow v).1) ^ 2 +
      (((templateRow u).2.1: ℝ) - (templateRow v).2.1) ^ 2 := by exact_mod_cast hl
  have e: normSq (Pc u - Pc v) = ((((templateRow u).1: ℝ) - (templateRow v).1) ^ 2 +
      (((templateRow u).2.1: ℝ) - (templateRow v).2.1) ^ 2) / 2 ^ 336 := by
    rw [normSq_apply,sub_re,sub_im,Pc_re,Pc_im,Pc_re,Pc_im]; rw [show (336:ℕ) = 168+168 by decide,pow_add];ring
  rw [e,le_div_iff₀ (by positivity)]
  calc (1 / 2: ℝ) ^ 232 * 2 ^ 336 = 2 ^ 104 := by rw [show (336:ℕ) = 168+168 by decide,pow_add]; norm_num
    _ ≤ _ := hl'
theorem face_cdet_ge {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    (1 / 2: ℝ) ^ 282 ≤ cdet (Pc f.2.1 - Pc f.1) (Pc f.2.2 - Pc f.1) := by
  have h := (face_facts f hf).1
  have e: cdet (Pc f.2.1 - Pc f.1) (Pc f.2.2 - Pc f.1) =
      (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2): ℝ) / 2 ^ 336 := by
    simp only [cdet,sub_re,sub_im,Pc_re,Pc_im,orient2]; push_cast; rw [show (336:ℕ) = 168+168 by decide,pow_add];ring
  have h' : (2: ℝ) ^ 54 ≤ (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2): ℝ) := by
    exact_mod_cast h
  rw [e,le_div_iff₀ (by positivity)]
  calc (1 / 2: ℝ) ^ 282 * 2 ^ 336 = 2 ^ 54 := by rw [show (336:ℕ) = 168+168 by decide,pow_add,show (282:ℕ) = 141+141 by decide,pow_add]; norm_num
    _ ≤ _ := h'
theorem Pc_inj {i j: ℕ} (hi: i < 71) (hj: j < 71) (h: Pc i = Pc j): i = j := by
  by_contra hne
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Pc_re,Pc_re] at hre
  rw [Pc_im,Pc_im] at him
  have hre' : ((templateRow i).1: ℝ) = (templateRow j).1 := by
    have := (div_left_inj' (by positivity: (2: ℝ) ^ 168 ≠ 0)).mp hre; exact this
  have him' : ((templateRow i).2.1: ℝ) = (templateRow j).2.1 := by
    have := (div_left_inj' (by positivity: (2: ℝ) ^ 168 ≠ 0)).mp him; exact this
  rcases row_distinct i hi j hj hne with h1 | h1
  · exact h1 (by exact_mod_cast hre')
  · exact h1 (by exact_mod_cast him')
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
def cH: ℝ := (1 / 2) ^ 16
structure HParams where
  l0: ℝ
  l1: ℝ
  l2: ℝ
  σ: ℝ
  hσ: σ = 1 ∨ σ = -1
  hl: l1 ^ 2 + l2 ^ 2 ≤ 2
def HParams.H (hp: HParams) (i: ℕ): ℝ :=
  hp.l0 + hp.l1 * ((tP i).1: ℝ) + hp.l2 * ((tP i).2: ℝ) + hp.σ * cH * (tZ i: ℝ)
def HParams.G (hp: HParams) (f: ℕ × ℕ × ℕ): ℂ :=
  ⟨hp.l1 + hp.σ * cH * ((grad f).1: ℝ),hp.l2 + hp.σ * cH * ((grad f).2: ℝ)⟩
theorem interp_aux (x0 y0 x1 y1 x2 y2 h1 h2: ℚ)
    (hD: (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) ≠ 0) :
    ((h1 * (y2 - y0) - h2 * (y1 - y0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (x1 - x0) +
      ((h2 * (x1 - x0) - h1 * (x2 - x0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (y1 - y0) = h1 ∧
    ((h1 * (y2 - y0) - h2 * (y1 - y0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (x2 - x0) +
      ((h2 * (x1 - x0) - h1 * (x2 - x0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (y2 - y0) = h2 := by
  set D := (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) with hDdef
  constructor
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hD,hDdef]; ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hD,hDdef]; ring
theorem det2_face_ne {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    det2 (sub2 (tP f.2.1) (tP f.1)) (sub2 (tP f.2.2) (tP f.1)) ≠ 0 := by
  have h := (face_facts f hf).1
  have e: det2 (sub2 (tP f.2.1) (tP f.1)) (sub2 (tP f.2.2) (tP f.1)) =
      (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2): ℚ) / 2 ^ 336 := by
    simp only [det2,sub2,tP,orient2]; push_cast; rw [show (336:ℕ) = 168+168 by decide,pow_add];ring
  have h' : (2: ℚ) ^ 54 ≤ (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2): ℚ) := by
    exact_mod_cast h
  rw [e]
  have: (0: ℚ) < (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2): ℚ) :=
    lt_of_lt_of_le (by positivity) h'
  positivity
theorem grad_dot_first {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {i: ℕ} (hi: tmem i f) :
    dot2 (grad f) (sub2 (tP i) (tP f.1)) = tZ i - tZ f.1 := by
  have hD := det2_face_ne hf
  obtain ⟨a,b,c⟩ := f
  simp only [det2,sub2] at hD
  have key := interp_aux (tP a).1 (tP a).2 (tP b).1 (tP b).2 (tP c).1 (tP c).2
    (tZ b - tZ a) (tZ c - tZ a) hD
  rcases hi with rfl | rfl | rfl
  · simp [dot2,sub2]
  · simpa only [grad,dot2,sub2,det2] using key.1
  · simpa only [grad,dot2,sub2,det2] using key.2
theorem grad_dot {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {i j: ℕ} (hi: tmem i f)
    (hj: tmem j f): dot2 (grad f) (sub2 (tP j) (tP i)) = tZ j - tZ i := by
  have h1 := grad_dot_first hf hi
  have h2 := grad_dot_first hf hj
  simp only [dot2,sub2] at h1 h2 ⊢
  linear_combination h2 - h1
theorem HParams.cdot_G (hp: HParams) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {i j: ℕ}
    (hi: tmem i f) (hj: tmem j f): cdot (hp.G f) (Pc j - Pc i) = hp.H j - hp.H i := by
  have hq := congrArg (fun q: ℚ => (q: ℝ)) (grad_dot hf hi hj)
  simp only [dot2,sub2] at hq
  push_cast at hq
  simp only [cdot,HParams.G,HParams.H,Pc,sub_re,sub_im]
  linear_combination hp.σ * cH * hq
theorem HParams.norm_G_le (hp: HParams) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    ‖hp.G f‖ ≤ 2 := by
  have hg := grad_small f hf
  have hg' : (((grad f).1: ℚ): ℝ) ^ 2 + (((grad f).2: ℚ): ℝ) ^ 2 < 25 := by exact_mod_cast hg
  have hσ2: hp.σ ^ 2 = 1 := by rcases hp.hσ with h | h <;> rw [h] <;> norm_num
  have hl := hp.hl
  have hc: cH ^ 2 = (1 / 2) ^ 32 := by rw [cH]; norm_num
  set a := hp.σ * cH * (((grad f).1: ℚ): ℝ)
  set b := hp.σ * cH * (((grad f).2: ℚ): ℝ)
  have hab: a ^ 2 + b ^ 2 ≤ 25 * (1 / 2) ^ 32 := by
    have: a ^ 2 + b ^ 2 = hp.σ ^ 2 * cH ^ 2 *
        ((((grad f).1: ℚ): ℝ) ^ 2 + (((grad f).2: ℚ): ℝ) ^ 2) := by
      simp only [a,b]; ring
    rw [this,hσ2,hc]; nlinarith
  have hn: normSq (hp.G f) ≤ 4 := by
    rw [normSq_apply]
    simp only [HParams.G]
    change (hp.l1 + a) * (hp.l1 + a) + (hp.l2 + b) * (hp.l2 + b) ≤ 4
    nlinarith [sq_nonneg (hp.l1 - 2 * a),sq_nonneg (hp.l2 - 2 * b)]
  rw [Complex.norm_def]
  calc Real.sqrt (normSq (hp.G f)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hn
    _ = 2 := by
      rw [show (4: ℝ) = 2 ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
theorem sum_left_eq_sum_right {M: Type*} [AddCommMonoid M] (F: ℕ × ℕ × ℕ → M) {z: ℕ}
    (hz: 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (fun w => F (leftFace z w))).sum = ((nbrs z).map (fun w => F (leftFace w z))).sum := by
  have h1 := ((fan_perm_left hz hz').map F).sum_eq
  have h2 := ((fan_perm_right hz hz').map F).sum_eq
  rw [List.map_map] at h1 h2
  exact h1.trans h2.symm
theorem HParams.kappa_sum (hp: HParams) {z: ℕ} (hz: 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (fun w => cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)))).sum =
      2 * cH ^ 2 * (kappa z: ℝ) := by
  have hk: kappa z = (1 / 2) *
      ((nbrs z).map (fun w => det2 (grad (leftFace w z)) (grad (leftFace z w)))).sum := by
    unfold kappa
    have e: (templateFaces.filter fun f => tmemB z f) = facesAt z := rfl
    rw [e,← ((fan_perm_left hz hz').map _).sum_eq,List.map_map]
    congr 2
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply]
    rw [succIn_leftFace hz (mem_nbrs.mp hw)]
  have hσ2: hp.σ ^ 2 = 1 := by rcases hp.hσ with h | h <;> rw [h] <;> norm_num
  let F: ℕ × ℕ × ℕ → ℝ := fun f => hp.l1 * (((grad f).2: ℚ): ℝ) - hp.l2 * (((grad f).1: ℚ): ℝ)
  have pt: ∀ w,cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)) =
      hp.σ * cH * F (leftFace z w) + (-(hp.σ * cH) * F (leftFace w z) +
        cH ^ 2 * (((det2 (grad (leftFace w z)) (grad (leftFace z w)): ℚ): ℝ))) := by
    intro w
    simp only [cdet,HParams.G,F,det2]
    push_cast
    linear_combination (cH ^ 2 * ((((grad (leftFace w z)).1: ℚ): ℝ) * (((grad (leftFace z w)).2: ℚ): ℝ) -
      (((grad (leftFace w z)).2: ℚ): ℝ) * (((grad (leftFace z w)).1: ℚ): ℝ))) * hσ2
  rw [List.map_congr_left (fun w _ => pt w),List.sum_map_add,List.sum_map_add,
    List.sum_map_mul_left,List.sum_map_mul_left,List.sum_map_mul_left,
    sum_left_eq_sum_right F hz hz',hk]
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def]
  ring
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
def HingeRel (par: ℕ → ℕ) (f g: ℕ × ℕ × ℕ): Prop :=
  ∃ u v,tIntEdgeB u v = true ∧ ¬ IsParentEdge par u v ∧ f = leftFace u v ∧ g = leftFace v u
theorem hinge_connected (par: ℕ → ℕ) (hpar: IsRimForest par) :
    ∀ f ∈ templateFaces,Relation.ReflTransGen (HingeRel par) face0 f := by
  classical
  set C: ℕ × ℕ × ℕ → Prop := fun f => Relation.ReflTransGen (HingeRel par) face0 f with hCdef
  have hnp: ∀ u v,tIntEdgeB u v = true → ¬ IsParentEdge par u v →
      (C (leftFace u v) ↔ C (leftFace v u)) := by
    intro u v huv hp
    have hvu: tIntEdgeB v u = true := by rw [tIntEdgeB_comm]; exact huv
    have hp' : ¬ IsParentEdge par v u := by
      intro h; apply hp; rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    constructor
    · intro h; exact h.tail ⟨u,v,huv,hp,rfl,rfl⟩
    · intro h; exact h.tail ⟨v,u,hvu,hp',rfl,rfl⟩
  apply dual_closed C Relation.ReflTransGen.refl
  intro u v huv hCu
  by_contra hCv
  obtain ⟨ht,hht⟩ := hpar.2
  let S: Finset ℕ := (Finset.Ico 3 71).filter
    (fun x => (C (leftFace x (par x)) ↔ ¬ C (leftFace (par x) x)))
  have hS: S.Nonempty := by
    have hp: IsParentEdge par u v := by
      by_contra hp; exact hCv ((hnp u v huv hp).mp hCu)
    rcases hp with ⟨hu,hpu⟩ | ⟨hv,hpv⟩
    · refine ⟨u,?_⟩
      simp only [S,Finset.mem_filter,Finset.mem_Ico,hpu]
      exact ⟨hu,by tauto⟩
    · refine ⟨v,?_⟩
      simp only [S,Finset.mem_filter,Finset.mem_Ico,hpv]
      exact ⟨hv,by tauto⟩
  obtain ⟨x,hxS,hxmax⟩ := Finset.exists_max_image S ht hS
  simp only [S,Finset.mem_filter,Finset.mem_Ico] at hxS
  obtain ⟨hx,hsepx⟩ := hxS
  have hxi: tInterior x := hx
  have hspoke: ∀ w ∈ nbrs x,((C (leftFace x w) ↔ ¬ C (leftFace w x)) ↔ w = par x) := by
    intro w hw
    have hxw: tEdgeB x w = true := mem_nbrs.mp hw
    have hixw := tIntEdgeB_of_interior hx.1 hxw
    constructor
    · intro hsep
      by_contra hne
      have hp: IsParentEdge par x w := by
        by_contra hp; have := hnp x w hixw hp; tauto
      rcases hp with ⟨-,h⟩ | ⟨hwi,hpw⟩
      · exact hne h.symm
      · have hwS: w ∈ S := by
          simp only [S,Finset.mem_filter,Finset.mem_Ico,hpw]
          exact ⟨hwi,by tauto⟩
        have h1 := hxmax w hwS
        have h2 := hht w hwi
        rw [hpw] at h2
        omega
    · rintro rfl; exact hsepx
  have hpx: par x ∈ nbrs x := mem_nbrs.mpr (hpar.1 x hxi).1
  let ind: ℕ × ℕ × ℕ → ZMod 2 := fun f => if C f then 1 else 0
  have hterm: ∀ w ∈ nbrs x,ind (leftFace x w) + ind (leftFace w x) =
      if w = par x then 1 else 0 := by
    intro w hw
    have key: ((if C (leftFace x w) then (1: ZMod 2) else 0) +
        (if C (leftFace w x) then 1 else 0)) =
        if (C (leftFace x w) ↔ ¬ C (leftFace w x)) then 1 else 0 := by
      by_cases h1: C (leftFace x w) <;> by_cases h2: C (leftFace w x) <;> simp [h1,h2,show (1: ZMod 2) + 1 = 0 from rfl]
    simp only [ind]; rw [key]; exact if_congr (hspoke w hw) rfl rfl
  have hL: ((nbrs x).map (fun w => ind (leftFace x w))).sum = ((facesAt x).map ind).sum := by
    have := ((fan_perm_left hx.1 hx.2).map ind).sum_eq
    rw [List.map_map] at this; exact this
  have hR: ((nbrs x).map (fun w => ind (leftFace w x))).sum = ((facesAt x).map ind).sum := by
    have := ((fan_perm_right hx.1 hx.2).map ind).sum_eq
    rw [List.map_map] at this; exact this
  have hsum: ((nbrs x).map (fun w => ind (leftFace x w) + ind (leftFace w x))).sum = 0 := by
    rw [List.sum_map_add,hL,hR]
    generalize ((facesAt x).map ind).sum = a
    revert a; decide
  have hsum' : ((nbrs x).map (fun w => ind (leftFace x w) + ind (leftFace w x))).sum =
      ((nbrs x).map (fun w => if w = par x then (1: ZMod 2) else 0)).sum :=
    congrArg List.sum (List.map_congr_left hterm)
  rw [hsum',← List.sum_toFinset _ (nbrs_nodup x),Finset.sum_ite_eq'] at hsum
  simp [hpx] at hsum
theorem hingeRel_symm {par: ℕ → ℕ} {f g: ℕ × ℕ × ℕ} (h: HingeRel par f g) :
    HingeRel par g f := by
  obtain ⟨u,v,huv,hp,rfl,rfl⟩ := h
  refine ⟨v,u,by rw [tIntEdgeB_comm]; exact huv,?_,rfl,rfl⟩
  intro h; apply hp; rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h
theorem hingeRel_mem {par: ℕ → ℕ} {f g: ℕ × ℕ × ℕ} (h: HingeRel par f g) :
    f ∈ templateFaces ∧ g ∈ templateFaces := by
  obtain ⟨u,v,huv,-,rfl,rfl⟩ := h
  exact ⟨(edgeFacts_of_int huv).memL,(edgeFacts_of_int huv).memR⟩
theorem hinge_bounded (par: ℕ → ℕ) (hpar: IsRimForest par) (P: ℕ × ℕ × ℕ → ℕ → Prop)
    (h0: P face0 0)
    (hstep: ∀ f g n,f ∈ templateFaces → g ∈ templateFaces → HingeRel par f g → P f n →
      P g (n + 1))
    (hmono: ∀ f n m,n ≤ m → P f n → P f m) :
    ∀ f ∈ templateFaces,P f 136 := by
  classical
  let V := {f: ℕ × ℕ × ℕ // f ∈ templateFaces.toFinset}
  let G: SimpleGraph V := SimpleGraph.fromRel (fun a b: V => HingeRel par a.1 b.1)
  have hwalk: ∀ (a b: V) (p: G.Walk a b),∀ n,P a.1 n → P b.1 (n + p.length) := by
    intro a b p
    induction p with
    | nil => intro n hn; simpa using hn
    | cons h p ih =>
      intro n hn
      rename_i a' c _
      have hr: HingeRel par a'.1 c.1 := by
        rcases h.2 with h | h
        · exact h
        · exact hingeRel_symm h
      have := ih (n + 1) (hstep _ _ n (List.mem_toFinset.mp a'.2) (List.mem_toFinset.mp c.2) hr hn)
      rw [SimpleGraph.Walk.length_cons]
      rwa [show n + (p.length + 1) = n + 1 + p.length by omega]
  have h0V: face0 ∈ templateFaces.toFinset := List.mem_toFinset.mpr face0_mem
  have hreach: ∀ f,Relation.ReflTransGen (HingeRel par) face0 f →
      ∀ hf: f ∈ templateFaces.toFinset,G.Reachable ⟨face0,h0V⟩ ⟨f,hf⟩ := by
    intro f h
    induction h with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      rename_i b c _
      intro hc
      have hb: b ∈ templateFaces.toFinset := List.mem_toFinset.mpr (hingeRel_mem hbc).1
      refine (ih hb).trans ?_
      by_cases hbc' : b = c
      · subst hbc'; exact SimpleGraph.Reachable.refl _
      · apply SimpleGraph.Adj.reachable
        refine ⟨fun h => hbc' (congrArg Subtype.val h),Or.inl hbc⟩
  intro f hf
  obtain ⟨p⟩ := hreach f (hinge_connected par hpar f hf) (List.mem_toFinset.mpr hf)
  have hlen := p.toPath.2.length_lt
  have hcard: Fintype.card V ≤ 137 := by
    rw [Fintype.card_coe]
    have := List.toFinset_card_le templateFaces
    have hl: templateFaces.length = 137 := by decide +kernel
    omega
  have := hwalk _ _ p.toPath.1 0 h0
  exact hmono _ _ _ (by omega) this
theorem pstep_rim {par: ℕ → ℕ} {z: ℕ} (hz: z < 3): pstep par z = z := by
  simp [pstep,hz]
theorem pstep_int {par: ℕ → ℕ} {z: ℕ} (hz: tInterior z): pstep par z = par z := by
  have: ¬ z < 3 := by have := hz.1; omega
  simp [pstep,this]
theorem chain_interior (par: ℕ → ℕ) (hpar: IsRimForest par) {y x n: ℕ} (hy: tInterior y)
    (hx: tInterior x) (h: (pstep par)^[n] y = x): ∀ k ≤ n,tInterior ((pstep par)^[k] y) := by
  have hrim: ∀ k,(pstep par)^[k] y < 3 → ∀ j,(pstep par)^[j + k] y < 3 := by
    intro k hk j
    induction j with
    | zero => simpa using hk
    | succ j ih =>
      rw [show j + 1 + k = (j + k) + 1 by omega,Function.iterate_succ_apply',pstep_rim ih]
      exact ih
  have hge: ∀ k ≤ n,3 ≤ (pstep par)^[k] y := by
    intro k hk
    by_contra hlt
    have := hrim k (by omega) (n - k)
    rw [show n - k + k = n by omega,h] at this
    have := hx.1; omega
  intro k hk
  induction k with
  | zero => exact hy
  | succ k ih =>
    have hi := ih (by omega)
    refine ⟨hge _ hk,?_⟩
    rw [Function.iterate_succ_apply',pstep_int hi]
    exact (hpar.1 _ hi).2
theorem chain_short (par: ℕ → ℕ) (hpar: IsRimForest par) {y x n: ℕ} (hy: tInterior y)
    (hx: tInterior x) (h: (pstep par)^[n] y = x): n < 68 := by
  obtain ⟨ht,hht⟩ := hpar.2
  have hint := chain_interior par hpar hy hx h
  have hdec: ∀ k j,k + j + 1 ≤ n →
      ht ((pstep par)^[k + j + 1] y) < ht ((pstep par)^[k] y) := by
    intro k j
    induction j with
    | zero =>
      intro hk
      have hi := hint k (by omega)
      rw [Function.iterate_succ_apply',pstep_int hi]
      exact hht _ hi
    | succ j ih =>
      intro hk
      have hi := hint (k + j + 1) (by omega)
      rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by omega,Function.iterate_succ_apply',pstep_int hi]
      exact lt_trans (hht _ hi) (ih (by omega))
  have hinj: Set.InjOn (fun k => (pstep par)^[k] y) (Finset.range (n + 1): Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range,Set.mem_Iio] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hdec a (b - a - 1) (by omega)
      rw [show a + (b - a - 1) + 1 = b by omega] at this
      simp only at hab; rw [hab] at this; exact lt_irrefl _ this
    · have := hdec b (a - b - 1) (by omega)
      rw [show b + (a - b - 1) + 1 = a by omega] at this
      simp only at hab; rw [hab] at this; exact lt_irrefl _ this
  have hmaps: ∀ k ∈ Finset.range (n + 1),(pstep par)^[k] y ∈ Finset.Ico 3 71 := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have := hint k (by omega)
    simp only [Finset.mem_Ico]; exact this
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simp at this
  omega
theorem ancB_self (par: ℕ → ℕ) (x: ℕ): ancB par x x = true := by
  simp only [ancB,List.any_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨0,by norm_num,rfl⟩
theorem ancB_rim (par: ℕ → ℕ) {x w: ℕ} (hw: w < 3) (h: ancB par x w = true): x = w := by
  simp only [ancB,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨n,-,hn⟩ := h
  have key: ∀ k,(pstep par)^[k] w = w := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,pstep_rim hw]
  rw [key] at hn
  exact hn.symm
theorem ancB_parent (par: ℕ → ℕ) {x z: ℕ} (hz: tInterior z) (hxz: z ≠ x)
    (h: ancB par x z = true): ancB par x (par z) = true := by
  simp only [ancB,List.any_eq_true,List.mem_range,beq_iff_eq] at h ⊢
  obtain ⟨n,hn,hx⟩ := h
  rcases n with _ | n
  · exact absurd hx hxz
  · refine ⟨n,by omega,?_⟩
    rw [Function.iterate_succ_apply,pstep_int hz] at hx
    exact hx
theorem ancB_child (par: ℕ → ℕ) (hpar: IsRimForest par) {x w: ℕ} (hx: tInterior x)
    (hw: tInterior w) (h: ancB par x (par w) = true): ancB par x w = true := by
  simp only [ancB,List.any_eq_true,List.mem_range,beq_iff_eq] at h ⊢
  obtain ⟨n,-,hn⟩ := h
  have hx' : (pstep par)^[n + 1] w = x := by
    rw [Function.iterate_succ_apply,pstep_int hw]
    exact hn
  exact ⟨n + 1,by have := chain_short par hpar hw hx hx'; omega,hx'⟩
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
structure Layout (hp: HParams) (t: ℝ) (par: ℕ → ℕ) (Q: ℕ × ℕ × ℕ → ℕ → ℂ): Prop where
  len: ∀ f ∈ templateFaces,∀ i j,tmem i f → tmem j f →
    normSq (Q f i - Q f j) = normSq (Pc i - Pc j) + t * (hp.H i - hp.H j) ^ 2
  hinge: ∀ u v,tIntEdgeB u v = true → ¬ IsParentEdge par u v →
    Q (leftFace u v) u = Q (leftFace v u) u ∧ Q (leftFace u v) v = Q (leftFace v u) v
def OverlapC (Q: ℕ × ℕ × ℕ → ℕ → ℂ): Prop :=
  ∃ f ∈ templateFaces,∃ g ∈ templateFaces,(∃ i,tmem i f ∧ ¬ tmem i g) ∧
    ∃ y,InsideTri (Q f f.1) (Q f f.2.1) (Q f f.2.2) y ∧ InsideTri (Q g g.1) (Q g g.2.1) (Q g g.2.2) y
def tileOrient (Q: ℕ × ℕ × ℕ → ℕ → ℂ) (f: ℕ × ℕ × ℕ): ℝ :=
  cdet (Q f f.2.1 - Q f f.1) (Q f f.2.2 - Q f f.1)
structure Frames (hp: HParams) (t: ℝ) (par: ℕ → ℕ) where
  ρ: ℕ × ℕ × ℕ → ℂ
  τ: ℕ × ℕ × ℕ → ℂ
  hρ: ∀ f ∈ templateFaces,normSq (ρ f) = 1
  hρ1: ∀ f ∈ templateFaces,‖ρ f - 1‖ ≤ 2 ^ 10 * t
  hτ: ∀ f ∈ templateFaces,‖τ f‖ ≤ 2 ^ 11 * t
  hinge: ∀ u v,tIntEdgeB u v = true → ¬ IsParentEdge par u v →
    ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc u) + τ (leftFace u v) =
      ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc u) + τ (leftFace v u) ∧
    ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc v) + τ (leftFace u v) =
      ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc v) + τ (leftFace v u)
def Frames.X {hp: HParams} {t: ℝ} {par: ℕ → ℕ} (F: Frames hp t par)
    (f: ℕ × ℕ × ℕ) (p: ℂ): ℂ :=
  F.ρ f * flat t (hp.G f) p + F.τ f
theorem face_rot_iff {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {u v: ℕ} (h: hasDEdge f u v = true)
    (P: ℕ → ℕ → ℕ → Prop) (hP: ∀ a b c,P a b c ↔ P b c a) :
    P f.1 f.2.1 f.2.2 ↔ P u v (succIn v f) := by
  have hd := face_facts f hf
  obtain ⟨a,b,c⟩ := f
  simp only at hd
  obtain ⟨_,h1,h2,h3,_⟩ := hd
  simp only [hasDEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩
  · simp [succIn,Ne.symm h1]
  · rw [show succIn c (a,b,c) = a by simp [succIn,Ne.symm h3,Ne.symm h2]]; exact hP a b c
  · rw [show succIn a (a,b,c) = b by simp [succIn]]; exact (hP a b c).trans (hP b c a)
theorem cdet_rot (a b c: ℂ): cdet (b - a) (c - a) = cdet (c - b) (a - b) := by
  simp [cdet]; ring
theorem insideTri_face_iff {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {u v: ℕ}
    (h: hasDEdge f u v = true) (q: ℕ → ℂ) (y: ℂ) :
    InsideTri (q f.1) (q f.2.1) (q f.2.2) y ↔ InsideTri (q u) (q v) (q (succIn v f)) y :=
  face_rot_iff hf h (fun a b c => InsideTri (q a) (q b) (q c) y) (fun _ _ _ => insideTri_rotate)
theorem cdet_face_eq {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {u v: ℕ}
    (h: hasDEdge f u v = true) (q: ℕ → ℂ) :
    cdet (q f.2.1 - q f.1) (q f.2.2 - q f.1) = cdet (q v - q u) (q (succIn v f) - q u) := by
  have := face_rot_iff hf h (fun a b c => cdet (q b - q a) (q c - q a) =
      cdet (q v - q u) (q (succIn v f) - q u)) (fun a b c => by rw [cdet_rot (q a)])
  exact this.mpr rfl
theorem cdet_sq_eq {u v u' v' : ℂ} (h1: normSq u = normSq u') (h2: normSq v = normSq v')
    (h3: normSq (u - v) = normSq (u' - v')): cdet u v ^ 2 = cdet u' v' ^ 2 := by
  have l1 := lagrange u v
  have l2 := lagrange u' v'
  have e1 := normSq_sub_eq u v
  have e2 := normSq_sub_eq u' v'
  rw [cdot_comm] at e1 e2
  have hc: cdot u v = cdot u' v' := by linarith
  rw [hc,h1,h2] at l1
  linarith
theorem HingeRel.symm {par: ℕ → ℕ} {f g: ℕ × ℕ × ℕ} (h: HingeRel par f g): HingeRel par g f := by
  obtain ⟨u,v,h1,h2,rfl,rfl⟩ := h
  refine ⟨v,u,by rw [tIntEdgeB_comm]; exact h1,?_,rfl,rfl⟩
  intro hp; apply h2
  rcases hp with hp | hp
  · exact Or.inr hp
  · exact Or.inl hp
theorem HingeRel.mem {par: ℕ → ℕ} {f g: ℕ × ℕ × ℕ} (h: HingeRel par f g) :
    f ∈ templateFaces ∧ g ∈ templateFaces := by
  obtain ⟨u,v,h1,-,rfl,rfl⟩ := h
  exact ⟨(edgeFacts_of_int h1).memL,(edgeFacts_of_int h1).memR⟩
theorem flat_len {hp: HParams} {t: ℝ} (ht: 0 ≤ t) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces)
    {i j: ℕ} (hi: tmem i f) (hj: tmem j f) :
    normSq (flat t (hp.G f) (Pc i) - flat t (hp.G f) (Pc j)) =
      normSq (Pc i - Pc j) + t * (hp.H i - hp.H j) ^ 2 := by
  rw [flat_sub,normSq_flat ht,hp.cdot_G hf hj hi]
theorem flat_orient {hp: HParams} {t: ℝ} (ht: 0 ≤ t) {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) :
    0 < cdet (flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.1))
      (flat t (hp.G f) (Pc f.2.2) - flat t (hp.G f) (Pc f.1)) := by
  rw [flat_sub,flat_sub,cdet_flat]
  have h1 := face_cdet_ge hf
  have h2 := flatK_nonneg ht (hp.G f)
  have h3 := normSq_nonneg (hp.G f)
  have h4: (0: ℝ) < (1 / 2) ^ 282 := by positivity
  have h5: 0 < 1 + flatK t (hp.G f) * normSq (hp.G f) := by positivity
  exact mul_pos h5 (lt_of_lt_of_le h4 h1)
theorem tmem_succIn (z: ℕ) (f: ℕ × ℕ × ℕ): tmem (succIn z f) f := by
  unfold succIn tmem; split_ifs <;> simp
theorem tmem_corners (f: ℕ × ℕ × ℕ): tmem f.1 f ∧ tmem f.2.1 f ∧ tmem f.2.2 f := by
  simp [tmem]
theorem norm_eq_one_of_normSq {z: ℂ} (h: normSq z = 1): ‖z‖ = 1 := by
  rw [Complex.norm_def,h,Real.sqrt_one]
theorem trans_step {t: ℝ} (ht: 0 ≤ t) {ρf τf ρg τg Gf Gg pu pv: ℂ}
    (hρf: normSq ρf = 1) (hρg: normSq ρg = 1) (hGf: ‖Gf‖ ≤ 2) (hGg: ‖Gg‖ ≤ 2)
    (hu: ‖pu‖ ≤ 1) (huv: pu ≠ pv)
    (eu: ρf * flat t Gf pu + τf = ρg * flat t Gg pu + τg)
    (ev: ρf * flat t Gf pv + τf = ρg * flat t Gg pv + τg) :
    ‖ρg - 1‖ ≤ ‖ρf - 1‖ + 4 * t ∧ ‖τg‖ ≤ ‖τf‖ + 9 * t := by
  set d := pv - pu
  have hd: d ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have nf := norm_eq_one_of_normSq hρf
  have ng := norm_eq_one_of_normSq hρg
  set A := flat t Gf d
  set Bv := flat t Gg d
  have hAB: ρf * A = ρg * Bv := by
    simp only [A,Bv,d,← flat_sub]; linear_combination ev - eu
  have hBd: ‖d‖ ≤ ‖Bv‖ := by
    have := normSq_flat ht Gg d
    have h2: normSq d ≤ normSq Bv := by rw [this]; nlinarith [sq_nonneg (cdot Gg d)]
    rw [Complex.norm_def,Complex.norm_def]; exact Real.sqrt_le_sqrt h2
  have hdpos: 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hBpos: 0 < ‖Bv‖ := lt_of_lt_of_le hdpos hBd
  have hB0: Bv ≠ 0 := norm_pos_iff.mp hBpos
  have hAmB: ‖A - Bv‖ ≤ 4 * t * ‖d‖ := by
    have e: A - Bv = ((flatK t Gf * cdot Gf d: ℝ): ℂ) * Gf -
        ((flatK t Gg * cdot Gg d: ℝ): ℂ) * Gg := by simp only [A,Bv,flat]; ring
    rw [e]
    have k1 := flatK_le ht Gf
    have k2 := flatK_le ht Gg
    have k1' := flatK_nonneg ht Gf
    have k2' := flatK_nonneg ht Gg
    have c1 := abs_cdot_le Gf d
    have c2 := abs_cdot_le Gg d
    have hn1: ‖((flatK t Gf * cdot Gf d: ℝ): ℂ) * Gf‖ ≤ 2 * t * ‖d‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg k1']
      calc flatK t Gf * |cdot Gf d| * ‖Gf‖ ≤ (t / 2) * (2 * ‖d‖) * 2 := by
            gcongr
            · nlinarith [norm_nonneg d]
        _ = 2 * t * ‖d‖ := by ring
    have hn2: ‖((flatK t Gg * cdot Gg d: ℝ): ℂ) * Gg‖ ≤ 2 * t * ‖d‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg k2']
      calc flatK t Gg * |cdot Gg d| * ‖Gg‖ ≤ (t / 2) * (2 * ‖d‖) * 2 := by
            gcongr
            · nlinarith [norm_nonneg d]
        _ = 2 * t * ‖d‖ := by ring
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * t * ‖d‖ + 2 * t * ‖d‖ := add_le_add hn1 hn2
      _ = 4 * t * ‖d‖ := by ring
  have hρgf: ρg = ρf * A / Bv := by rw [eq_div_iff hB0]; linear_combination -hAB
  have hdiff: ‖ρf - ρg‖ ≤ 4 * t := by
    have e: ρf - ρg = ρf * (Bv - A) / Bv := by rw [hρgf]; field_simp
    rw [e,norm_div,norm_mul,nf,one_mul,norm_sub_rev,div_le_iff₀ hBpos]
    calc ‖A - Bv‖ ≤ 4 * t * ‖d‖ := hAmB
      _ ≤ 4 * t * ‖Bv‖ := by gcongr
  refine ⟨?_,?_⟩
  · calc ‖ρg - 1‖ = ‖(ρf - 1) - (ρf - ρg)‖ := by ring_nf
      _ ≤ ‖ρf - 1‖ + ‖ρf - ρg‖ := norm_sub_le _ _
      _ ≤ ‖ρf - 1‖ + 4 * t := by gcongr
  · have eτ: τg = τf + (ρf * (flat t Gf pu - pu) - ρg * (flat t Gg pu - pu) + (ρf - ρg) * pu) := by
      linear_combination -eu
    have f1 := norm_flat_sub_le ht Gf pu
    have f2 := norm_flat_sub_le ht Gg pu
    have b1: t / 2 * ‖Gf‖ ^ 2 * ‖pu‖ ≤ 2 * t := by
      have: ‖Gf‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg Gf]
      calc t / 2 * ‖Gf‖ ^ 2 * ‖pu‖ ≤ t / 2 * 4 * 1 := by gcongr
        _ = 2 * t := by ring
    have b2: t / 2 * ‖Gg‖ ^ 2 * ‖pu‖ ≤ 2 * t := by
      have: ‖Gg‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg Gg]
      calc t / 2 * ‖Gg‖ ^ 2 * ‖pu‖ ≤ t / 2 * 4 * 1 := by gcongr
        _ = 2 * t := by ring
    rw [eτ]
    calc _ ≤ ‖τf‖ + ‖ρf * (flat t Gf pu - pu) - ρg * (flat t Gg pu - pu) + (ρf - ρg) * pu‖ :=
          norm_add_le _ _
      _ ≤ ‖τf‖ + (‖ρf * (flat t Gf pu - pu)‖ + ‖ρg * (flat t Gg pu - pu)‖ + ‖(ρf - ρg) * pu‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖τf‖ + (2 * t + 2 * t + 4 * t * 1) := by
          rw [norm_mul,norm_mul,norm_mul,nf,ng,one_mul,one_mul]
          gcongr
          · exact f1.trans b1
          · exact f2.trans b2
      _ ≤ ‖τf‖ + 9 * t := by nlinarith
variable {hp: HParams} {t: ℝ} {par: ℕ → ℕ} {Q: ℕ × ℕ × ℕ → ℕ → ℂ}
theorem Layout.conj (hL: Layout hp t par Q) :
    Layout hp t par (fun f i => (starRingEnd ℂ) (Q f i)) := by
  refine ⟨fun f hf i j hi hj => ?_,fun u v h1 h2 => ?_⟩
  · show normSq ((starRingEnd ℂ) (Q f i) - (starRingEnd ℂ) (Q f j)) = _
    rw [← map_sub,normSq_conj]; exact hL.len f hf i j hi hj
  · obtain ⟨a,b⟩ := hL.hinge u v h1 h2
    exact ⟨congrArg _ a,congrArg _ b⟩
theorem OverlapC.of_conj (h: OverlapC (fun f i => (starRingEnd ℂ) (Q f i))): OverlapC Q := by
  obtain ⟨f,hf,g,hg,hfg,y,h1,h2⟩ := h
  refine ⟨f,hf,g,hg,hfg,(starRingEnd ℂ) y,?_,?_⟩
  · rw [← insideTri_conj]; simpa using h1
  · rw [← insideTri_conj]; simpa using h2
theorem Layout.orient_ne (hL: Layout hp t par Q) (ht: 0 ≤ t) {f: ℕ × ℕ × ℕ}
    (hf: f ∈ templateFaces): tileOrient Q f ≠ 0 := by
  intro h0
  obtain ⟨ha,hb,hc⟩ := tmem_corners f
  have hpos := flat_orient (hp := hp) ht hf
  have e: cdet (Q f f.2.1 - Q f f.1) (Q f f.2.2 - Q f f.1) ^ 2 =
      cdet (flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.1))
        (flat t (hp.G f) (Pc f.2.2) - flat t (hp.G f) (Pc f.1)) ^ 2 := by
    apply cdet_sq_eq
    · rw [hL.len f hf _ _ hb ha,flat_len ht hf hb ha]
    · rw [hL.len f hf _ _ hc ha,flat_len ht hf hc ha]
    · rw [show Q f f.2.1 - Q f f.1 - (Q f f.2.2 - Q f f.1) = Q f f.2.1 - Q f f.2.2 by ring,
        show flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.1) -
          (flat t (hp.G f) (Pc f.2.2) - flat t (hp.G f) (Pc f.1)) =
          flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.2.2) by ring,
        hL.len f hf _ _ hb hc,flat_len ht hf hb hc]
  unfold tileOrient at h0
  rw [h0] at e
  have: (0: ℝ) < _ ^ 2 := pow_pos hpos 2
  linarith
theorem Layout.orient_hinge (hL: Layout hp t par Q) {f g: ℕ × ℕ × ℕ}
    (h: HingeRel par f g) (hf: 0 < tileOrient Q f) (hg: tileOrient Q g < 0): OverlapC Q := by
  obtain ⟨u,v,h1,h2,rfl,rfl⟩ := h
  have E := edgeFacts_of_int h1
  obtain ⟨hu,hv⟩ := hL.hinge u v h1 h2
  set L := leftFace u v
  set R := leftFace v u
  have hfL := cdet_face_eq E.memL E.dL (Q L)
  have hfR := cdet_face_eq E.memR E.dR (Q R)
  unfold tileOrient at hf hg
  rw [hfL] at hf
  rw [hfR,← hu,← hv] at hg
  have hg' : 0 < cdet (Q L v - Q L u) (Q R (succIn u R) - Q L u) := by
    have: cdet (Q L u - Q L v) (Q R (succIn u R) - Q L v) =
        - cdet (Q L v - Q L u) (Q R (succIn u R) - Q L u) := by simp [cdet]; ring
    linarith
  obtain ⟨y,hy1,hy2⟩ := sameSide_overlap hf hg'
  refine ⟨L,E.memL,R,E.memR,⟨succIn v L,?_,?_⟩,y,?_,?_⟩
  · exact tmem_succIn v L
  · rw [← tmemB_iff]; simp [E.thirdL,L,R]
  · exact (insideTri_face_iff E.memL E.dL (Q L) y).mpr hy1
  · rw [insideTri_face_iff E.memR E.dR (Q R) y,← hu,← hv]; exact hy2
theorem Layout.orient_cases (hL: Layout hp t par Q) (ht: 0 ≤ t) (hpar: IsRimForest par) :
    OverlapC Q ∨ (∀ f ∈ templateFaces,0 < tileOrient Q f) ∨
      (∀ f ∈ templateFaces,tileOrient Q f < 0) := by
  by_cases hov: OverlapC Q
  · exact Or.inl hov
  right
  have key: ∀ f,Relation.ReflTransGen (HingeRel par) face0 f →
      (0 < tileOrient Q f ↔ 0 < tileOrient Q face0) := by
    intro f hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      rename_i b c
      obtain ⟨hb,hc⟩ := hbc.mem
      have nb := hL.orient_ne ht hb
      have nc := hL.orient_ne ht hc
      rw [← ih]
      constructor
      · intro h
        by_contra h'
        exact hov (hL.orient_hinge hbc.symm h (lt_of_le_of_ne (not_lt.mp h') nb))
      · intro h
        by_contra h'
        exact hov (hL.orient_hinge hbc h (lt_of_le_of_ne (not_lt.mp h') nc))
  have n0 := hL.orient_ne ht face0_mem
  rcases lt_or_gt_of_ne n0 with h0 | h0
  · right
    intro f hf
    have := key f (hinge_connected par hpar f hf)
    have nf := hL.orient_ne ht hf
    rcases lt_or_gt_of_ne nf with h | h
    · exact h
    · exact absurd (this.mp h) (not_lt.mpr h0.le)
  · left
    intro f hf
    exact (key f (hinge_connected par hpar f hf)).mpr h0
theorem Layout.frames (hL: Layout hp t par Q) (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    (hpar: IsRimForest par) (hpos: ∀ f ∈ templateFaces,0 < tileOrient Q f) :
    ∃ F: Frames hp t par,∃ ρ₀ τ₀: ℂ,ρ₀ ≠ 0 ∧
      ∀ f ∈ templateFaces,∀ i,tmem i f → Q f i = ρ₀ * F.X f (Pc i) + τ₀ := by
  have ht' : 0 ≤ t := ht0.le
  have hM: ∀ f: ℕ × ℕ × ℕ,∃ ρ τ: ℂ,f ∈ templateFaces → normSq ρ = 1 ∧
      ∀ i,tmem i f → Q f i = ρ * flat t (hp.G f) (Pc i) + τ := by
    intro f
    by_cases hf: f ∈ templateFaces
    · obtain ⟨ha,hb,hc⟩ := tmem_corners f
      have hlen: ∀ i j,tmem i f → tmem j f →
          normSq (flat t (hp.G f) (Pc i) - flat t (hp.G f) (Pc j)) = normSq (Q f i - Q f j) := by
        intro i j hi hj; rw [flat_len ht' hf hi hj,hL.len f hf i j hi hj]
      obtain ⟨ρ,τ,hρ,e1,e2,e3⟩ := direct_congr (flat_orient ht' hf) (hpos f hf)
        (hlen _ _ hb ha) (hlen _ _ hc ha) (hlen _ _ hc hb)
      refine ⟨ρ,τ,fun _ => ⟨hρ,?_⟩⟩
      intro i hi
      rcases hi with rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
    · exact ⟨1,0,fun h => absurd h hf⟩
  choose ρM τM hM using hM
  set ρ₀ := ρM face0
  set τ₀ := τM face0
  have hρ₀: normSq ρ₀ = 1 := (hM face0 face0_mem).1
  have hρ₀ne: ρ₀ ≠ 0 := by intro h; rw [h,map_zero] at hρ₀; norm_num at hρ₀
  let ρ: ℕ × ℕ × ℕ → ℂ := fun f => ρM f / ρ₀
  let τ: ℕ × ℕ × ℕ → ℂ := fun f => (τM f - τ₀) / ρ₀
  have hQ: ∀ f ∈ templateFaces,∀ i,tmem i f →
      Q f i = ρ₀ * (ρ f * flat t (hp.G f) (Pc i) + τ f) + τ₀ := by
    intro f hf i hi
    rw [(hM f hf).2 i hi]; simp only [ρ,τ]; field_simp; ring
  have hunit: ∀ f ∈ templateFaces,normSq (ρ f) = 1 := by
    intro f hf; simp only [ρ,map_div₀,(hM f hf).1,hρ₀]; norm_num
  have hhinge: ∀ u v,tIntEdgeB u v = true → ¬ IsParentEdge par u v →
      ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc u) + τ (leftFace u v) =
        ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc u) + τ (leftFace v u) ∧
      ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc v) + τ (leftFace u v) =
        ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc v) + τ (leftFace v u) := by
    intro u v h1 h2
    have E := edgeFacts_of_int h1
    obtain ⟨hu,hv⟩ := hL.hinge u v h1 h2
    obtain ⟨tuL,tvL⟩ := tmem_of_hasDEdge E.dL
    obtain ⟨tvR,tuR⟩ := tmem_of_hasDEdge E.dR
    rw [hQ _ E.memL u tuL,hQ _ E.memR u tuR] at hu
    rw [hQ _ E.memL v tvL,hQ _ E.memR v tvR] at hv
    constructor
    · exact mul_left_cancel₀ hρ₀ne (add_right_cancel hu)
    · exact mul_left_cancel₀ hρ₀ne (add_right_cancel hv)
  have hb := hinge_bounded par hpar
    (fun f n => ‖ρ f - 1‖ ≤ 4 * n * t ∧ ‖τ f‖ ≤ 9 * n * t)
    (by
      have e1: ρ face0 = 1 := div_self hρ₀ne
      have e2: τ face0 = 0 := by simp only [τ,τ₀,sub_self,zero_div]
      rw [e1,e2]; norm_num)
    (by
      intro f g n hf hg hfg ⟨h1,h2⟩
      obtain ⟨u,v,he,hnp,rfl,rfl⟩ := hfg
      have E := edgeFacts_of_int he
      obtain ⟨eu,ev⟩ := hhinge u v he hnp
      have hfa := face_facts _ E.memL
      obtain ⟨tuL,tvL⟩ := tmem_of_hasDEdge E.dL
      have hu71: u < 71 := by
        rcases tuL with h | h | h <;> rw [h] <;> omega
      have huv: Pc u ≠ Pc v := by
        intro h
        have := normSq_edge_ge he
        rw [h,sub_self,map_zero] at this
        have: (0: ℝ) < (1 / 2) ^ 232 := by positivity
        linarith
      obtain ⟨k1,k2⟩ := trans_step ht' (hunit _ E.memL) (hunit _ E.memR)
        (hp.norm_G_le E.memL) (hp.norm_G_le E.memR) (norm_Pc_le hu71) huv eu ev
      push_cast
      constructor <;> linarith)
    (by
      intro f n m hnm ⟨h1,h2⟩
      have: (n: ℝ) ≤ m := by exact_mod_cast hnm
      constructor
      · calc _ ≤ 4 * (n: ℝ) * t := h1
          _ ≤ 4 * m * t := by gcongr
      · calc _ ≤ 9 * (n: ℝ) * t := h2
          _ ≤ 9 * m * t := by gcongr)
  refine ⟨⟨ρ,τ,hunit,?_,?_,hhinge⟩,ρ₀,τ₀,hρ₀ne,fun f hf i hi => hQ f hf i hi⟩
  · intro f hf; have := (hb f hf).1; push_cast at this; linarith
  · intro f hf; have := (hb f hf).2; push_cast at this; linarith
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
variable {hp: HParams} {t: ℝ} {par: ℕ → ℕ}
def Frames.V (F: Frames hp t par) (f: ℕ × ℕ × ℕ) (p: ℂ): ℂ :=
  (F.X f p - p) / t
def Frames.ω (F: Frames hp t par) (f: ℕ × ℕ × ℕ): ℝ := (F.ρ f).im / t
def Frames.U (F: Frames hp t par) (f: ℕ × ℕ × ℕ) (p: ℂ): ℂ :=
  ((1 / 2 * cdot (hp.G f) p: ℝ): ℂ) * hp.G f + F.τ f / t + ((F.ω f: ℝ): ℂ) * I * p
def Frames.B (F: Frames hp t par) (z w: ℕ) (p: ℂ): ℂ :=
  (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)) +
    ((F.ω (leftFace z w) - F.ω (leftFace w z) +
      1 / 2 * cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)): ℝ): ℂ) * I * (p - Pc z)
def Sx (par: ℕ → ℕ) (x: ℕ): Finset ℕ :=
  (Finset.range 71).filter (fun z => 3 ≤ z ∧ ancB par x z = true)
theorem half_gamma (gL gR d: ℂ) (h: cdot gL d = cdot gR d) :
    ((1 / 2 * cdot gL d: ℝ): ℂ) * gL - ((1 / 2 * cdot gR d: ℝ): ℂ) * gR =
      ((1 / 2 * cdet gR gL: ℝ): ℂ) * I * d := by
  simp only [cdot,cdet] at h ⊢
  apply Complex.ext <;> simp
  · linear_combination (1 / 2 * (gL.re + gR.re)) * h
  · linear_combination (1 / 2 * (gL.im + gR.im)) * h
theorem Frames.U_sub (F: Frames hp t par) (f: ℕ × ℕ × ℕ) (p q: ℂ) :
    F.U f p - F.U f q = ((1 / 2 * cdot (hp.G f) (p - q): ℝ): ℂ) * hp.G f +
      ((F.ω f: ℝ): ℂ) * I * (p - q) := by
  simp only [Frames.U,cdot_sub_right]; push_cast; ring
theorem cdot_G_edge {z w: ℕ} (hzw: tIntEdgeB z w = true) :
    cdot (hp.G (leftFace z w)) (Pc w - Pc z) = cdot (hp.G (leftFace w z)) (Pc w - Pc z) := by
  have E := edgeFacts_of_int hzw
  obtain ⟨a1,a2⟩ := tmem_of_hasDEdge E.dL
  obtain ⟨b2,b1⟩ := tmem_of_hasDEdge E.dR
  rw [hp.cdot_G E.memL a1 a2,hp.cdot_G E.memR b1 b2]
variable (F: Frames hp t par)
theorem Frames.V_sub_U (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536) {f: ℕ × ℕ × ℕ}
    (hf: f ∈ templateFaces) {p: ℂ} (hp1: ‖p‖ ≤ 1): ‖F.V f p - F.U f p‖ ≤ 2 ^ 20 * t := by
  set ρ := F.ρ f
  set G := hp.G f
  set k := flatK t G
  set γ := cdot G p
  have ht' : 0 ≤ t := ht0.le
  have htne: (t: ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have e: F.V f p - F.U f p =
      (((ρ.re - 1: ℝ): ℂ) * p + (ρ * (k: ℂ) - ((t / 2: ℝ): ℂ)) * (γ: ℂ) * G) / t := by
    simp only [Frames.V,Frames.U,Frames.X,Frames.ω,flat]
    rw [eq_div_iff htne]
    apply Complex.ext <;> simp [ρ,G,k,γ] <;> field_simp <;> ring
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,div_le_iff₀ ht0]
  have hρ := F.hρ f hf
  have hρ1 := F.hρ1 f hf
  have nρ: ‖ρ‖ = 1 := norm_eq_one_of_normSq hρ
  have hG := hp.norm_G_le hf
  have hre: |ρ.re - 1| ≤ ‖ρ - 1‖ ^ 2 / 2 := by
    have: ‖ρ - 1‖ ^ 2 = 2 - 2 * ρ.re := by
      rw [Complex.sq_norm,normSq_apply]; rw [normSq_apply] at hρ; simp; nlinarith
    rw [this]
    have: ρ.re ≤ 1 := by
      have := Complex.re_le_norm ρ; linarith
    rw [abs_of_nonpos (by linarith)]; linarith
  have hk0 := flatK_nonneg ht' G
  have hk1 := flatK_le ht' G
  have hk2 := abs_flatK_sub_le ht' G
  have hn: normSq G ≤ 4 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg G]
  have hγ: |γ| ≤ 2 := by
    have := abs_cdot_le G p
    calc |γ| ≤ ‖G‖ * ‖p‖ := this
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by ring
  have hρk: ‖ρ * (k: ℂ) - ((t / 2: ℝ): ℂ)‖ ≤ 2 ^ 10 * t ^ 2 := by
    have e2: ρ * (k: ℂ) - ((t / 2: ℝ): ℂ) = (ρ - 1) * (k: ℂ) + ((k - t / 2: ℝ): ℂ) := by
      push_cast; ring
    rw [e2]
    calc _ ≤ ‖(ρ - 1) * (k: ℂ)‖ + ‖((k - t / 2: ℝ): ℂ)‖ := norm_add_le _ _
      _ = ‖ρ - 1‖ * k + |k - t / 2| := by
          rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_nonneg hk0]
      _ ≤ 2 ^ 10 * t * (t / 2) + t ^ 2 * 4 / 8 := by
          gcongr
          · exact hk2.trans (by gcongr)
      _ ≤ 2 ^ 10 * t ^ 2 := by nlinarith
  calc ‖((ρ.re - 1: ℝ): ℂ) * p + (ρ * (k: ℂ) - ((t / 2: ℝ): ℂ)) * (γ: ℂ) * G‖
      ≤ ‖((ρ.re - 1: ℝ): ℂ) * p‖ + ‖(ρ * (k: ℂ) - ((t / 2: ℝ): ℂ)) * (γ: ℂ) * G‖ :=
        norm_add_le _ _
    _ = |ρ.re - 1| * ‖p‖ + ‖ρ * (k: ℂ) - ((t / 2: ℝ): ℂ)‖ * |γ| * ‖G‖ := by
        rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ ((2 ^ 10 * t) ^ 2 / 2) * 1 + 2 ^ 10 * t ^ 2 * 2 * 2 := by
        gcongr
        · exact hre.trans (by gcongr)
    _ ≤ 2 ^ 20 * t * t := by nlinarith
theorem Frames.B_line {z w: ℕ} (hzw: tIntEdgeB z w = true) (l: ℝ) :
    F.B z w (Pc z + (l: ℂ) * (Pc w - Pc z)) =
      F.U (leftFace z w) (Pc z + (l: ℂ) * (Pc w - Pc z)) -
        F.U (leftFace w z) (Pc z + (l: ℂ) * (Pc w - Pc z)) := by
  have h1 := F.U_sub (leftFace z w) (Pc z + (l: ℂ) * (Pc w - Pc z)) (Pc z)
  have h2 := F.U_sub (leftFace w z) (Pc z + (l: ℂ) * (Pc w - Pc z)) (Pc z)
  have hg := half_gamma _ _ _ (cdot_G_edge (hp := hp) hzw)
  have e: Pc z + (l: ℂ) * (Pc w - Pc z) - Pc z = (l: ℂ) * (Pc w - Pc z) := by ring
  rw [e,cdot_smul_right] at h1 h2
  simp only [Frames.B,e]
  have: ((1 / 2 * (l * cdot (hp.G (leftFace z w)) (Pc w - Pc z)): ℝ): ℂ) * hp.G (leftFace z w) -
      ((1 / 2 * (l * cdot (hp.G (leftFace w z)) (Pc w - Pc z)): ℝ): ℂ) * hp.G (leftFace w z) =
      (l: ℂ) * (((1 / 2 * cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)): ℝ): ℂ) * I *
        (Pc w - Pc z)) := by
    rw [← hg]; push_cast; ring
  push_cast at h1 h2 this ⊢
  linear_combination -h1 + h2 - this
theorem Frames.B_antisymm {z w: ℕ} (hzw: tIntEdgeB z w = true) (p: ℂ) :
    F.B w z p = - F.B z w p := by
  have hl := F.B_line hzw 1
  simp only [Complex.ofReal_one,one_mul,add_sub_cancel] at hl
  have hc: cdet (hp.G (leftFace z w)) (hp.G (leftFace w z)) =
      - cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)) := cdet_swap _ _
  simp only [Frames.B] at hl ⊢
  rw [hc]
  push_cast at hl ⊢
  linear_combination hl
theorem Frames.vertex_identity {z: ℕ} (hz: tInterior z) (p: ℂ) :
    ((nbrs z).map (fun w => F.B z w p)).sum =
      ((cH ^ 2 * (kappa z: ℝ): ℝ): ℂ) * I * (p - Pc z) := by
  obtain ⟨hz1,hz2⟩ := hz
  have hnd := nbrs_nodup z
  have sLR: ∀ {M: Type} [AddCommMonoid M] (Φ: ℕ × ℕ × ℕ → M),
      ∑ w ∈ (nbrs z).toFinset,Φ (leftFace z w) = ∑ w ∈ (nbrs z).toFinset,Φ (leftFace w z) := by
    intro M _ Φ
    rw [List.sum_toFinset _ hnd,List.sum_toFinset _ hnd]
    exact sum_left_eq_sum_right Φ hz1 hz2
  have hk := hp.kappa_sum hz1 hz2
  rw [← List.sum_toFinset _ hnd] at hk ⊢
  simp only [Frames.B]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Complex.ofReal_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    sLR (fun f => F.U f (Pc z)),sLR (fun f => F.ω f),← Finset.mul_sum,hk]
  push_cast; ring
theorem Frames.hinge_B (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536) {z w: ℕ}
    (hzw: tIntEdgeB z w = true) (hnp: ¬ IsParentEdge par z w) {p: ℂ} (hp1: ‖p‖ ≤ 1) :
    ‖F.B z w p‖ ≤ 2 ^ 140 * t := by
  have E := edgeFacts_of_int hzw
  have hzw' : tEdgeB z w = true := by
    simp only [tIntEdgeB,Bool.and_eq_true] at hzw; exact hzw.1
  obtain ⟨hz71,hw71,-⟩ := tEdgeB_lt hzw'
  obtain ⟨hXz,hXw⟩ := F.hinge z w hzw hnp
  have hV: ∀ q,F.X (leftFace z w) q = F.X (leftFace w z) q →
      F.V (leftFace z w) q = F.V (leftFace w z) q := by
    intro q h; simp only [Frames.V,h]
  have hUU: ∀ q,‖q‖ ≤ 1 → F.X (leftFace z w) q = F.X (leftFace w z) q →
      ‖F.U (leftFace z w) q - F.U (leftFace w z) q‖ ≤ 2 ^ 21 * t := by
    intro q hq h
    have a1 := F.V_sub_U ht0 ht E.memL hq
    have a2 := F.V_sub_U ht0 ht E.memR hq
    rw [hV q h] at a1
    calc _ = ‖(F.V (leftFace w z) q - F.U (leftFace w z) q) -
          (F.V (leftFace w z) q - F.U (leftFace z w) q)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ 20 * t + 2 ^ 20 * t := add_le_add a2 a1
      _ = 2 ^ 21 * t := by ring
  set c: ℝ := F.ω (leftFace z w) - F.ω (leftFace w z) +
    1 / 2 * cdet (hp.G (leftFace w z)) (hp.G (leftFace z w))
  have hB: ∀ q,F.B z w q = (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)) +
      (c: ℂ) * I * (q - Pc z) := fun q => rfl
  have h1 := hUU (Pc z) (norm_Pc_le hz71) hXz
  have h2 := hUU (Pc w) (norm_Pc_le hw71) hXw
  have hl := F.B_line hzw 1
  simp only [Complex.ofReal_one,one_mul,add_sub_cancel] at hl
  rw [← hl,hB] at h2
  have hcd: |c| * ‖Pc w - Pc z‖ ≤ 2 ^ 22 * t := by
    have: (c: ℂ) * I * (Pc w - Pc z) = (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z) +
        (c: ℂ) * I * (Pc w - Pc z)) - (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)) := by
      ring
    have e: ‖(c: ℂ) * I * (Pc w - Pc z)‖ = |c| * ‖Pc w - Pc z‖ := by
      rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [← e,this]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ 21 * t + 2 ^ 21 * t := add_le_add h2 h1
      _ = 2 ^ 22 * t := by ring
  have hd: (1 / 2: ℝ) ^ 116 ≤ ‖Pc w - Pc z‖ := by
    have h := normSq_edge_ge (by rw [tIntEdgeB_comm]; exact hzw: tIntEdgeB w z = true)
    rw [Complex.norm_def]
    calc (1 / 2: ℝ) ^ 116 = Real.sqrt (((1 / 2: ℝ) ^ 116) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h)
  have hc: |c| ≤ 2 ^ 138 * t := by
    have h3: |c| * (1 / 2: ℝ) ^ 116 ≤ 2 ^ 22 * t :=
      le_trans (mul_le_mul_of_nonneg_left hd (abs_nonneg c)) hcd
    have h4: (2: ℝ) ^ 138 = 2 ^ 22 * 2 ^ 116 := by norm_num
    have h5: (1 / 2: ℝ) ^ 116 * 2 ^ 116 = 1 := by norm_num
    nlinarith [abs_nonneg c]
  have hpz: ‖p - Pc z‖ ≤ 2 := by
    calc _ ≤ ‖p‖ + ‖Pc z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hp1 (norm_Pc_le hz71)
      _ = 2 := by ring
  rw [hB]
  calc _ ≤ ‖F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)‖ + ‖(c: ℂ) * I * (p - Pc z)‖ :=
        norm_add_le _ _
    _ = ‖F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)‖ + |c| * ‖p - Pc z‖ := by
        rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ 2 ^ 21 * t + 2 ^ 138 * t * 2 := by gcongr
    _ ≤ 2 ^ 140 * t := by nlinarith
theorem ancB_par_false (hpar: IsRimForest par) {x: ℕ} (hx: tInterior x) :
    ancB par x (par x) = false := by
  obtain ⟨hpar1,ht,hht⟩ := hpar
  have key: ∀ n y,y < 71 → ht ((pstep par)^[n] y) ≤ ht y := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply]
      unfold pstep
      split_ifs with h
      · exact ih y hy
      · have hi: tInterior y := ⟨by omega,hy⟩
        exact (ih _ (hpar1 y hi).2).trans (hht y hi).le
  rw [Bool.eq_false_iff]
  intro h
  simp only [ancB,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨n,-,hn⟩ := h
  have := key n (par x) (hpar1 x hx).2
  rw [hn] at this
  have := hht x hx
  omega
theorem Frames.subtree (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536) (hpar: IsRimForest par)
    {x: ℕ} (hx: tInterior x) {p: ℂ} (hp1: ‖p‖ ≤ 1) :
    ‖F.B x (par x) p - ((cH ^ 2: ℝ): ℂ) * I *
      ∑ z ∈ Sx par x,((kappa z: ℝ): ℂ) * (p - Pc z)‖ ≤ 2 ^ 153 * t := by
  set S := Sx par x with hS
  have memS: ∀ z,z ∈ S ↔ z < 71 ∧ 3 ≤ z ∧ ancB par x z = true := by
    intro z; simp [S,Sx]
  let g: ℕ → ℕ → ℂ := fun z w => if tEdgeB z w = true then F.B z w p else 0
  have hvert: ∀ z ∈ S,∑ w ∈ Finset.range 71,g z w =
      ((cH ^ 2 * (kappa z: ℝ): ℝ): ℂ) * I * (p - Pc z) := by
    intro z hz
    obtain ⟨hz71,hz3,-⟩ := (memS z).mp hz
    have e: (nbrs z).toFinset = (Finset.range 71).filter (fun w => tEdgeB z w = true) := by
      ext w; simp [nbrs]
    rw [← F.vertex_identity ⟨hz3,hz71⟩ p,← List.sum_toFinset _ (nbrs_nodup z),e,
      Finset.sum_filter]
  have hinner: ∑ z ∈ S,∑ w ∈ S,g z w = 0 := by
    have hanti: ∀ z ∈ S,∀ w ∈ S,g w z = - g z w := by
      intro z hz w _
      obtain ⟨-,hz3,-⟩ := (memS z).mp hz
      simp only [g,tEdgeB_comm w z]
      split_ifs with h
      · exact F.B_antisymm (tIntEdgeB_of_interior hz3 h) p
      · simp
    have h2: ∑ z ∈ S,∑ w ∈ S,g z w = - ∑ z ∈ S,∑ w ∈ S,g z w := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro w hw
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro z hz
      exact hanti w hw z hz
    have: (2: ℂ) * ∑ z ∈ S,∑ w ∈ S,g z w = 0 := by linear_combination h2
    simpa using this
  have hSsub: S ⊆ Finset.range 71 := by
    intro z hz; exact Finset.mem_range.mpr ((memS z).mp hz).1
  have htot: ∑ z ∈ S,∑ w ∈ Finset.range 71,g z w =
      ∑ q ∈ S ×ˢ (Finset.range 71 \ S),g q.1 q.2 := by
    rw [Finset.sum_product]
    have: ∀ z ∈ S,∑ w ∈ Finset.range 71,g z w =
        ∑ w ∈ Finset.range 71 \ S,g z w + ∑ w ∈ S,g z w := by
      intro z _; rw [Finset.sum_sdiff hSsub]
    rw [Finset.sum_congr rfl this,Finset.sum_add_distrib,hinner,add_zero]
  have hpar1 := hpar.1
  have hxS: x ∈ S := (memS x).mpr ⟨hx.2,hx.1,ancB_self par x⟩
  have hpx: par x ∉ S := by
    intro h; have := ((memS _).mp h).2.2
    rw [ancB_par_false hpar hx] at this; exact absurd this (by simp)
  have hq0: (x,par x) ∈ S ×ˢ (Finset.range 71 \ S) := by
    simp only [Finset.mem_product,Finset.mem_sdiff,Finset.mem_range]
    exact ⟨hxS,(hpar1 x hx).2,hpx⟩
  have hgx: g x (par x) = F.B x (par x) p := by simp [g,(hpar1 x hx).1]
  rw [← Finset.add_sum_erase _ _ hq0,hgx] at htot
  have hother: ∀ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x,par x),‖g q.1 q.2‖ ≤ 2 ^ 140 * t := by
    rintro ⟨z,w⟩ hq
    simp only [Finset.mem_erase,Finset.mem_product,Finset.mem_sdiff,Finset.mem_range,ne_eq,
      Prod.mk.injEq] at hq
    obtain ⟨hne,hz,hw71,hwS⟩ := hq
    obtain ⟨hz71,hz3,hanc⟩ := (memS z).mp hz
    simp only [g]
    split_ifs with he
    · apply F.hinge_B ht0 ht (tIntEdgeB_of_interior hz3 he) _ hp1
      rintro (⟨hzi,hzw⟩ | ⟨hwi,hwz⟩)
      · by_cases hzx: z = x
        · subst hzx; exact hne ⟨rfl,hzw.symm⟩
        · have h1 := ancB_parent par hzi hzx hanc
          rw [hzw] at h1
          by_cases hw3: 3 ≤ w
          · exact hwS ((memS w).mpr ⟨hw71,hw3,h1⟩)
          · have := ancB_rim par (by omega) h1; have := hx.1; omega
      · rw [← hwz] at hanc
        exact hwS ((memS w).mpr ⟨hw71,hwi.1,ancB_child par hpar hx hwi hanc⟩)
    · simp; positivity
  have hcard: ((S ×ˢ (Finset.range 71 \ S)).erase (x,par x)).card ≤ 2 ^ 13 := by
    calc _ ≤ (S ×ˢ (Finset.range 71 \ S)).card := Finset.card_erase_le
      _ = S.card * (Finset.range 71 \ S).card := Finset.card_product _ _
      _ ≤ 71 * 71 := by
          gcongr
          · exact (Finset.card_le_card hSsub).trans (by simp)
          · exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      _ ≤ 2 ^ 13 := by norm_num
  have hmain: ((cH ^ 2: ℝ): ℂ) * I * ∑ z ∈ S,((kappa z: ℝ): ℂ) * (p - Pc z) =
      ∑ z ∈ S,∑ w ∈ Finset.range 71,g z w := by
    rw [Finset.sum_congr rfl hvert,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; push_cast; ring
  rw [hmain,htot]
  calc _ = ‖∑ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x,par x),g q.1 q.2‖ := by
        rw [norm_sub_rev]; ring_nf
    _ ≤ ∑ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x,par x),‖g q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x,par x),(2 ^ 140 * t: ℝ) :=
        Finset.sum_le_sum hother
    _ = ((S ×ˢ (Finset.range 71 \ S)).erase (x,par x)).card * (2 ^ 140 * t) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2 ^ 13 * (2 ^ 140 * t) := by
        gcongr
        exact_mod_cast hcard
    _ = 2 ^ 153 * t := by ring
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
theorem hub_gen_dets :
    0 < det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 0) (tP hub)) ∧
    0 < det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (sub2 (tP hub) (tP 14)) (sub2 (tP hub) (tP 15)) ∧
    0 < det2 (sub2 (tP 0) (tP hub)) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (sub2 (tP hub) (tP 15)) (sub2 (tP 4) (tP hub)) := by
  decide +kernel
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
def kappaDen: ℕ := (List.range 68).foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) 1
theorem kappaFold_pos (l: List ℕ) {a: ℕ} (ha: 0 < a) :
    0 < l.foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) a := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih (Nat.lcm_pos ha (kappa (x + 3)).den_pos)
theorem dvd_kappaFold (l: List ℕ) (a: ℕ) :
    a ∣ l.foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) a := by
  induction l generalizing a with
  | nil => exact dvd_rfl
  | cons x l ih => exact (Nat.dvd_lcm_left _ _).trans (ih _)
theorem den_dvd_kappaFold (l: List ℕ) (a: ℕ) {x: ℕ} (hx: x ∈ l) :
    (kappa (x + 3)).den ∣ l.foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Nat.dvd_lcm_right _ _).trans (dvd_kappaFold _ _)
    · exact ih _ hx
theorem kappaDen_pos: 0 < kappaDen := kappaFold_pos _ one_pos
theorem den_dvd_kappaDen {z: ℕ} (hz: 3 ≤ z) (hz' : z < 71): (kappa z).den ∣ kappaDen := by
  have := den_dvd_kappaFold (List.range 68) 1 (x := z - 3) (List.mem_range.mpr (by omega))
  rwa [show z - 3 + 3 = z by omega] at this
theorem kappaDen_le: kappaDen ≤ 2 ^ 33900 := by
  decide +kernel
def mEdge: ℝ := 1 / ((kappaDen: ℝ) * 2 ^ 336)
theorem mEdge_pos: 0 < mEdge := by
  have: (0: ℝ) < kappaDen := by exact_mod_cast kappaDen_pos
  rw [mEdge]; positivity
theorem mEdge_ge: (1 / 2: ℝ) ^ 34236 ≤ mEdge := by
  have h1: (0: ℝ) < kappaDen := by exact_mod_cast kappaDen_pos
  have h2: (kappaDen: ℝ) ≤ 2 ^ 33900 := by exact_mod_cast kappaDen_le
  rw [mEdge,one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (34236: ℕ) = 33900 + 336 by norm_num,pow_add]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)
def IntMul (M q: ℚ): Prop := ∃ n: ℤ,q * M = n
theorem IntMul.zero (M: ℚ): IntMul M 0 := ⟨0,by simp⟩
theorem IntMul.add {M q r: ℚ} (h1: IntMul M q) (h2: IntMul M r): IntMul M (q + r) := by
  obtain ⟨a,ha⟩ := h1; obtain ⟨b,hb⟩ := h2
  exact ⟨a + b,by push_cast; rw [add_mul,ha,hb]⟩
theorem IntMul.neg {M q: ℚ} (h1: IntMul M q): IntMul M (-q) := by
  obtain ⟨a,ha⟩ := h1
  exact ⟨-a,by push_cast; rw [neg_mul,ha]⟩
theorem IntMul.sub {M q r: ℚ} (h1: IntMul M q) (h2: IntMul M r): IntMul M (q - r) := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg
theorem IntMul.mul {M M' N q r: ℚ} (h1: IntMul M q) (h2: IntMul M' r) (hN: M * M' = N) :
    IntMul N (q * r) := by
  obtain ⟨a,ha⟩ := h1; obtain ⟨b,hb⟩ := h2
  exact ⟨a * b,by push_cast; rw [← ha,← hb,← hN]; ring⟩
theorem IntMul.list_sum {M: ℚ} {α: Type*} (l: List α) (F: α → ℚ)
    (h: ∀ x ∈ l,IntMul M (F x)): IntMul M (l.map F).sum := by
  induction l with
  | nil => exact IntMul.zero M
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))
theorem intMul_kappa {z: ℕ} (hz: 3 ≤ z) (hz' : z < 71): IntMul (kappaDen: ℚ) (kappa z) := by
  obtain ⟨m,hm⟩ := den_dvd_kappaDen hz hz'
  refine ⟨(kappa z).num * m,?_⟩
  rw [hm]; push_cast
  rw [← mul_assoc,Rat.mul_den_eq_num]
theorem intMul_tP1 (i: ℕ): IntMul (2 ^ 168) (tP i).1 :=
  ⟨(templateRow i).1,by simp only [tP]; field_simp⟩
theorem intMul_tP2 (i: ℕ): IntMul (2 ^ 168) (tP i).2 :=
  ⟨(templateRow i).2.1,by simp only [tP]; field_simp⟩
def IntMul2 (M: ℚ) (v: ℚ × ℚ): Prop := IntMul M v.1 ∧ IntMul M v.2
theorem intMul2_sub_tP (i j: ℕ): IntMul2 (2 ^ 168) (sub2 (tP i) (tP j)) :=
  ⟨(intMul_tP1 i).sub (intMul_tP1 j),(intMul_tP2 i).sub (intMul_tP2 j)⟩
theorem intMul_dot2 {M M' N: ℚ} {a b: ℚ × ℚ} (ha: IntMul2 M a) (hb: IntMul2 M' b)
    (hN: M * M' = N): IntMul N (dot2 a b) :=
  (ha.1.mul hb.1 hN).add (ha.2.mul hb.2 hN)
theorem intMul_det2 {M M' N: ℚ} {a b: ℚ × ℚ} (ha: IntMul2 M a) (hb: IntMul2 M' b)
    (hN: M * M' = N): IntMul N (det2 a b) :=
  (ha.1.mul hb.2 hN).sub (ha.2.mul hb.1 hN)
theorem IntMul2.add {M: ℚ} {a b: ℚ × ℚ} (ha: IntMul2 M a) (hb: IntMul2 M b) :
    IntMul2 M (add2 a b) := ⟨ha.1.add hb.1,ha.2.add hb.2⟩
theorem IntMul2.foldr {M: ℚ} (l: List (ℚ × ℚ)) (h: ∀ v ∈ l,IntMul2 M v) :
    IntMul2 M (l.foldr add2 (0,0)) := by
  induction l with
  | nil => exact ⟨IntMul.zero M,IntMul.zero M⟩
  | cons x l ih =>
    rw [List.foldr_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))
theorem IntMul2.foldr_map {M: ℚ} (l: List ℕ) (F: ℕ → ℚ × ℚ) (h: ∀ v,IntMul2 M (F v)) :
    IntMul2 M ((l.map F).foldr add2 (0,0)) :=
  IntMul2.foldr _ fun w hw => by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    exact h v
theorem IntMul2.smul_neg_one {M: ℚ} {v: ℚ × ℚ} (h: IntMul2 M v) :
    IntMul2 M (smul2 (-1) v) := by
  simp only [smul2,neg_one_mul]
  exact ⟨h.1.neg,h.2.neg⟩
theorem margin_of_intMul {q: ℚ} (h: IntMul ((kappaDen: ℚ) * 2 ^ 336) q) (hq: 0 < q) :
    mEdge ≤ ((q: ℚ): ℝ) := by
  obtain ⟨n,hn⟩ := h
  have hK: (0: ℚ) < kappaDen := by exact_mod_cast kappaDen_pos
  have hM: (0: ℚ) < (kappaDen: ℚ) * 2 ^ 336 := by positivity
  have hn0: (0: ℚ) < n := by rw [← hn]; positivity
  have hn1: (1: ℚ) ≤ n := by
    have: (0: ℤ) < n := by exact_mod_cast hn0
    exact_mod_cast this
  have hq' : 1 / ((kappaDen: ℚ) * 2 ^ 336) ≤ q := by
    rw [div_le_iff₀ hM,hn]; exact hn1
  have := (Rat.cast_le (K := ℝ)).mpr hq'
  rw [mEdge]
  push_cast at this
  exact this
theorem edgeScore_margin {par: ℕ → ℕ} {x: ℕ} (h: edgeScore par x < 0) :
    ((edgeScore par x: ℚ): ℝ) ≤ - mEdge := by
  have hI: IntMul ((kappaDen: ℚ) * 2 ^ 336) (-edgeScore par x) := by
    apply IntMul.neg
    unfold edgeScore
    apply IntMul.list_sum
    intro z hz
    simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hz
    exact (intMul_kappa hz.2.1 hz.1).mul
      (intMul_dot2 (intMul2_sub_tP _ _) (intMul2_sub_tP _ _) (by rw [← pow_add])) rfl
  have := margin_of_intMul hI (by linarith)
  push_cast at this
  linarith
theorem hub_margin {par: ℕ → ℕ} (h: hubWitness par) :
    mEdge ≤ ((det2 (sub2 (tP hub) (tP 14)) (hubD par): ℚ): ℝ) ∧
      mEdge ≤ ((det2 (hubD par) (sub2 (tP 4) (tP hub)): ℚ): ℝ) := by
  have hmom: ∀ v,IntMul2 ((kappaDen: ℚ) * 2 ^ 168) (subtreeMoment par v) := by
    intro v
    unfold subtreeMoment
    have h := IntMul2.foldr (M := (kappaDen: ℚ) * 2 ^ 168)
      (((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).map fun z =>
        smul2 (kappa z) (sub2 (tP z) (tP hub))) (by
          intro w hw
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
          simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hz
          exact ⟨(intMul_kappa hz.2.1 hz.1).mul (intMul2_sub_tP _ _).1 rfl,
            (intMul_kappa hz.2.1 hz.1).mul (intMul2_sub_tP _ _).2 rfl⟩)
    exact ⟨h.2.neg,h.1⟩
  have hD: IntMul2 ((kappaDen: ℚ) * 2 ^ 168) (hubD par) := by
    unfold hubD
    split_ifs
    · exact (IntMul2.foldr_map _ _ hmom).smul_neg_one
    · exact IntMul2.foldr_map _ _ hmom
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := h
  obtain ⟨g1,g2,g3,g4,g5⟩ := hub_gen_dets
  have hN: (2: ℚ) ^ 168 * ((kappaDen: ℚ) * 2 ^ 168) = (kappaDen: ℚ) * 2 ^ 336 := by rw [show (336:ℕ) = 168+168 by decide,pow_add];ring
  have hN' : ((kappaDen: ℚ) * 2 ^ 168) * 2 ^ 168 = (kappaDen: ℚ) * 2 ^ 336 := by rw [show (336:ℕ) = 168+168 by decide,pow_add];ring
  constructor
  · apply margin_of_intMul (intMul_det2 (intMul2_sub_tP _ _) hD hN)
    have e: det2 (sub2 (tP hub) (tP 14)) (hubD par) =
        a * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 0) (tP hub)) +
        b * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) +
        d * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP hub) (tP 15)) := by
      rw [he]; simp only [det2,add2,smul2,sub2]; ring
    rw [e]; positivity
  · apply margin_of_intMul (intMul_det2 hD (intMul2_sub_tP _ _) hN')
    have e: det2 (hubD par) (sub2 (tP 4) (tP hub)) =
        a * det2 (sub2 (tP 0) (tP hub)) (sub2 (tP 4) (tP hub)) +
        c * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) +
        d * det2 (sub2 (tP hub) (tP 15)) (sub2 (tP 4) (tP hub)) := by
      rw [he]; simp only [det2,add2,smul2,sub2]; ring
    rw [e]; positivity
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
theorem kappa_bounds_0: ∀ i < 17,0 ≤ kappa (i + 3) ∧ kappa (i + 3) ≤ 16 := by
  decide +kernel
theorem kappa_bounds_1: ∀ i < 17,0 ≤ kappa (i + 20) ∧ kappa (i + 20) ≤ 16 := by
  decide +kernel
theorem kappa_bounds_2: ∀ i < 17,0 ≤ kappa (i + 37) ∧ kappa (i + 37) ≤ 16 := by
  decide +kernel
theorem kappa_bounds_3: ∀ i < 17,0 ≤ kappa (i + 54) ∧ kappa (i + 54) ≤ 16 := by
  decide +kernel
theorem kappa_bounds {z: ℕ} (hz: 3 ≤ z) (hz' : z < 71): 0 ≤ kappa z ∧ kappa z ≤ 16 := by
  have hk: (z - 3) / 17 < 4 := by omega
  have hi: (z - 3) % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have e: z = (z - 3) % 17 + (17 * ((z - 3) / 17) + 3) := by omega
  rw [e]
  generalize (z - 3) / 17 = k at hk
  generalize (z - 3) % 17 = i at hi
  interval_cases k
  · exact kappa_bounds_0 i hi
  · exact kappa_bounds_1 i hi
  · exact kappa_bounds_2 i hi
  · exact kappa_bounds_3 i hi
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
variable {hp: HParams} {t: ℝ} {par: ℕ → ℕ}
theorem lerp_e2 (a b c: ℂ) (l: ℝ) :
    cdet (c - b) ((a + (l: ℂ) * (b - a)) - b) = (1 - l) * cdet (b - a) (c - a) := by
  simp only [cdet,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem lerp_e3 (a b c: ℂ) (l: ℝ) :
    cdet (a - c) ((a + (l: ℂ) * (b - a)) - c) = l * cdet (b - a) (c - a) := by
  simp only [cdet,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem lerp_e4 (a b a' b' : ℂ) (l: ℝ) :
    cdet (a' - b') ((a + (l: ℂ) * (b - a)) - (a' + (l: ℂ) * (b' - a'))) =
      cdet (b' - a') ((a' + (l: ℂ) * (b' - a')) - (a + (l: ℂ) * (b - a))) := by
  simp only [cdet,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem lerp_e5 (a' b' c' : ℂ) (l: ℝ) :
    cdet (c' - a') ((a' + (l: ℂ) * (b' - a')) - a') = l * cdet (a' - b') (c' - b') := by
  simp only [cdet,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem lerp_e6 (a' b' c' : ℂ) (l: ℝ) :
    cdet (b' - c') ((a' + (l: ℂ) * (b' - a')) - c') = (1 - l) * cdet (a' - b') (c' - b') := by
  simp only [cdet,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem aux_half (D l: ℝ) (hD: 0 ≤ D) (hl: l ≤ 1 / 2): D ≤ 2 * ((1 - l) * D) := by
  nlinarith
theorem corner_lt {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {i: ℕ} (hi: tmem i f): i < 71 := by
  have h := face_facts f hf
  rcases hi with rfl | rfl | rfl <;> omega
theorem two_pow_mul_half_pow (a b: ℕ): (2: ℝ) ^ a * (1 / 2) ^ (a + b) = (1 / 2) ^ b := by
  rw [pow_add,← mul_assoc,← mul_pow]; norm_num
theorem half_pow_le {a b: ℕ} (h: a ≤ b): (1 / 2: ℝ) ^ b ≤ (1 / 2) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem cH_sq: cH ^ 2 = (1 / 2: ℝ) ^ 32 := by unfold cH; rw [← pow_mul]
theorem cdot_sum {ι: Type*} (s: Finset ι) (a: ℂ) (f: ι → ℂ) :
    cdot a (∑ i ∈ s,f i) = ∑ i ∈ s,cdot a (f i) := by
  simp only [cdot_eq_re,Finset.mul_sum,Complex.re_sum]
theorem norm_Pc_sub_le {i j: ℕ} (hi: i < 71) (hj: j < 71): ‖Pc i - Pc j‖ ≤ 2 := by
  calc _ ≤ ‖Pc i‖ + ‖Pc j‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_Pc_le hi) (norm_Pc_le hj)
    _ = 2 := by ring
theorem norm_flat_le {t: ℝ} (ht: 0 ≤ t) {G: ℂ} (hG: ‖G‖ ≤ 2) (δ: ℂ) :
    ‖flat t G δ‖ ≤ (1 + 2 * t) * ‖δ‖ := by
  have h := norm_flat_sub_le ht G δ
  have h2: t / 2 * ‖G‖ ^ 2 * ‖δ‖ ≤ 2 * t * ‖δ‖ := by
    have: ‖G‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg G]
    calc t / 2 * ‖G‖ ^ 2 * ‖δ‖ ≤ t / 2 * 4 * ‖δ‖ := by gcongr
      _ = 2 * t * ‖δ‖ := by ring
  calc ‖flat t G δ‖ = ‖(flat t G δ - δ) + δ‖ := by ring_nf
    _ ≤ ‖flat t G δ - δ‖ + ‖δ‖ := norm_add_le _ _
    _ ≤ 2 * t * ‖δ‖ + ‖δ‖ := by linarith
    _ = (1 + 2 * t) * ‖δ‖ := by ring
theorem edgeScore_real (par: ℕ → ℕ) (x: ℕ): ((edgeScore par x: ℚ): ℝ) =
    ∑ z ∈ Sx par x,(kappa z: ℝ) * cdot (Pc (par x) - Pc x) (Pc x - Pc z) := by
  unfold edgeScore
  rw [Rat.cast_list_sum,List.map_map]
  have hnd: ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  have e: ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).toFinset = Sx par x := by
    ext z; simp [Sx]
  rw [e]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.comp,Rat.cast_mul,dot2,sub2,cdot,Pc,sub_re,sub_im]
  push_cast; ring
section
variable (F: Frames hp t par)
theorem Frames.X_sub (f: ℕ × ℕ × ℕ) (u v: ℂ) :
    F.X f v - F.X f u = F.ρ f * flat t (hp.G f) (v - u) := by
  simp only [Frames.X]; rw [← flat_sub]; ring
theorem Frames.X_affine (f: ℕ × ℕ × ℕ) (u v: ℂ) (l: ℝ) :
    F.X f (u + (l: ℂ) * (v - u)) = F.X f u + (l: ℂ) * (F.X f v - F.X f u) := by
  rw [F.X_sub]; simp only [Frames.X,flat_add,flat_smul]; ring
theorem Frames.cdet_X {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) (u v w: ℂ) :
    cdet (F.X f v - F.X f u) (F.X f w - F.X f u) =
      (1 + flatK t (hp.G f) * normSq (hp.G f)) * cdet (v - u) (w - u) := by
  rw [F.X_sub,F.X_sub,cdet_mul_mul,F.hρ f hf,one_mul,cdet_flat]
theorem Frames.rot_close (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536) {f: ℕ × ℕ × ℕ}
    (hf: f ∈ templateFaces) (δ: ℂ): ‖F.ρ f * flat t (hp.G f) δ - δ‖ ≤ 2 ^ 11 * t * ‖δ‖ := by
  have h1 := F.hρ1 f hf
  have h2 := norm_flat_le ht0.le (hp.norm_G_le hf) δ
  have h3 := norm_flat_sub_le ht0.le (hp.G f) δ
  have hG := hp.norm_G_le hf
  have h4: t / 2 * ‖hp.G f‖ ^ 2 * ‖δ‖ ≤ 2 * t * ‖δ‖ := by
    have: ‖hp.G f‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (hp.G f)]
    calc _ ≤ t / 2 * 4 * ‖δ‖ := by gcongr
      _ = 2 * t * ‖δ‖ := by ring
  have ht1: t ≤ 1 / 4 := ht.trans ((half_pow_le (show 2 ≤ 65536 by norm_num)).trans (by norm_num))
  have hd := norm_nonneg δ
  have key: (2: ℝ) ^ 10 + 2 ^ 11 * t + 2 ≤ 2 ^ 11 := by nlinarith
  calc _ = ‖(F.ρ f - 1) * flat t (hp.G f) δ + (flat t (hp.G f) δ - δ)‖ := by ring_nf
    _ ≤ ‖F.ρ f - 1‖ * ‖flat t (hp.G f) δ‖ + ‖flat t (hp.G f) δ - δ‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 ^ 10 * t * ((1 + 2 * t) * ‖δ‖) + 2 * t * ‖δ‖ := by gcongr; linarith
    _ = t * ‖δ‖ * (2 ^ 10 + 2 ^ 11 * t + 2) := by ring
    _ ≤ t * ‖δ‖ * 2 ^ 11 := mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 ^ 11 * t * ‖δ‖ := by ring
theorem Frames.rot_le (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536) {f: ℕ × ℕ × ℕ}
    (hf: f ∈ templateFaces) (δ: ℂ): ‖F.ρ f * flat t (hp.G f) δ‖ ≤ 2 * ‖δ‖ := by
  have h := F.rot_close ht0 ht hf δ
  have ht1: t ≤ (1 / 2) ^ 12 := ht.trans (half_pow_le (by norm_num))
  have: 2 ^ 11 * t ≤ 1 := by
    calc (2: ℝ) ^ 11 * t ≤ 2 ^ 11 * (1 / 2) ^ 12 := by gcongr
      _ ≤ 1 := by norm_num
  calc _ = ‖(F.ρ f * flat t (hp.G f) δ - δ) + δ‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 ^ 11 * t * ‖δ‖ + ‖δ‖ := by linarith
    _ ≤ 2 * ‖δ‖ := by nlinarith [norm_nonneg δ]
end
def Frames.InTile (F: Frames hp t par) (f: ℕ × ℕ × ℕ) (y: ℂ): Prop :=
  InsideTri (F.X f (Pc f.1)) (F.X f (Pc f.2.1)) (F.X f (Pc f.2.2)) y
set_option maxHeartbeats 2000000 in
theorem Frames.edge_overlap (F: Frames hp t par) (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    (hpar: IsRimForest par) {x: ℕ} (hx: tInterior x) (hq: edgeScore par x < 0) :
    ∃ y,F.InTile (leftFace x (par x)) y ∧ F.InTile (leftFace (par x) x) y := by
  set y := par x with hy
  obtain ⟨hedge,hy71⟩ := hpar.1 x hx
  have hxy: tIntEdgeB x y = true := tIntEdgeB_of_interior hx.1 hedge
  have E := edgeFacts_of_int hxy
  set L := leftFace x y
  set R := leftFace y x
  have ht' : 0 ≤ t := ht0.le
  set m := mEdge
  have hm0: 0 < m := mEdge_pos
  have hmge: (1 / 2: ℝ) ^ 34236 ≤ m := mEdge_ge
  have hm1: m ≤ 1 := by
    have h1: (1: ℝ) ≤ kappaDen := Nat.one_le_cast.mpr kappaDen_pos
    have h2: (1: ℝ) ≤ 2 ^ 336 := one_le_pow₀ (by norm_num)
    have h3: (1: ℝ) ≤ kappaDen * 2 ^ 336 := one_le_mul_of_one_le_of_one_le h1 h2
    simp only [m,mEdge]
    rw [div_le_one (lt_of_lt_of_le one_pos h3)]
    exact h3
  have hq: ((edgeScore par x: ℚ): ℝ) ≤ -m := edgeScore_margin hq
  rw [edgeScore_real] at hq
  set l: ℝ := m / 2 ^ 15 with hl
  have hl0: 0 < l := by positivity
  have hl1: l ≤ 1 / 2 := by rw [hl,div_le_iff₀ (by positivity)]; linarith
  clear_value l m
  set d := Pc y - Pc x
  set p := Pc x + (l: ℂ) * d with hpdef
  have hx71 := hx.2
  have hd2: ‖d‖ ≤ 2 := norm_Pc_sub_le hy71 hx71
  have hp1: ‖p‖ ≤ 1 := by
    have e: p = ((1 - l: ℝ): ℂ) * Pc x + (l: ℂ) * Pc y := by
      simp only [p,d]; push_cast; ring
    rw [e]
    calc _ ≤ ‖((1 - l: ℝ): ℂ) * Pc x‖ + ‖(l: ℂ) * Pc y‖ := norm_add_le _ _
      _ = (1 - l) * ‖Pc x‖ + l * ‖Pc y‖ := by
          rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
            Real.norm_eq_abs,abs_of_nonneg (by linarith),abs_of_pos hl0]
      _ ≤ (1 - l) * 1 + l * 1 := by
          gcongr
          · linarith
          · exact norm_Pc_le hx71
          · exact norm_Pc_le hy71
      _ = 1 := by ring
  set S := Sx par x
  set W: ℂ := ∑ z ∈ S,((kappa z: ℝ): ℂ) * (p - Pc z)
  set Bm: ℂ := ((cH ^ 2: ℝ): ℂ) * I * W
  have hS71: ∀ z ∈ S,3 ≤ z ∧ z < 71 := by
    intro z hz; simp only [S,Sx,Finset.mem_filter,Finset.mem_range] at hz; exact ⟨hz.2.1,hz.1⟩
  have hcardS: (S.card: ℝ) ≤ 71 := by
    have: S.card ≤ 71 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact_mod_cast this
  have hW: ‖W‖ ≤ 2 ^ 12 := by
    calc ‖W‖ ≤ ∑ z ∈ S,‖((kappa z: ℝ): ℂ) * (p - Pc z)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S,(32: ℝ) := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨h3,h71⟩ := hS71 z hz
          obtain ⟨k0,k1⟩ := kappa_bounds h3 h71
          have k0' : (0: ℝ) ≤ kappa z := by exact_mod_cast k0
          have k1' : (kappa z: ℝ) ≤ 16 := by exact_mod_cast k1
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k0']
          have: ‖p - Pc z‖ ≤ 2 := by
            calc _ ≤ ‖p‖ + ‖Pc z‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add hp1 (norm_Pc_le h71)
              _ = 2 := by ring
          nlinarith [norm_nonneg (p - Pc z)]
      _ = S.card * 32 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 71 * 32 := by gcongr
      _ ≤ 2 ^ 12 := by norm_num
  have hBm: ‖Bm‖ ≤ (1 / 2) ^ 20 := by
    simp only [Bm,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,cH_sq]
    rw [abs_of_pos (by positivity)]
    calc (1 / 2: ℝ) ^ 32 * ‖W‖ ≤ (1 / 2) ^ 32 * 2 ^ 12 := by gcongr
      _ = (1 / 2) ^ 20 := by norm_num
  have hdW: cdot d W ≤ -(3 / 4) * m := by
    have e: cdot d W = ∑ z ∈ S,(kappa z: ℝ) * cdot d (Pc x - Pc z) +
        l * normSq d * ∑ z ∈ S,(kappa z: ℝ) := by
      simp only [W,cdot_sum,cdot_smul_right,Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _
      rw [show p - Pc z = (Pc x - Pc z) + (l: ℂ) * d by simp only [p]; ring,cdot_add_right,
        cdot_smul_right,cdot_self]
      ring
    rw [e]
    have hsum: ∑ z ∈ S,(kappa z: ℝ) ≤ 2 ^ 11 := by
      calc _ ≤ ∑ z ∈ S,(16: ℝ) := by
            apply Finset.sum_le_sum; intro z hz
            obtain ⟨h3,h71⟩ := hS71 z hz
            exact_mod_cast (kappa_bounds h3 h71).2
        _ = S.card * 16 := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ 71 * 16 := by gcongr
        _ ≤ 2 ^ 11 := by norm_num
    have hsum0: 0 ≤ ∑ z ∈ S,(kappa z: ℝ) := by
      apply Finset.sum_nonneg; intro z hz
      obtain ⟨h3,h71⟩ := hS71 z hz
      exact_mod_cast (kappa_bounds h3 h71).1
    have hnd: normSq d ≤ 4 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg d]
    have: l * normSq d * ∑ z ∈ S,(kappa z: ℝ) ≤ m / 4 := by
      calc _ ≤ l * 4 * 2 ^ 11 := by gcongr
        _ = m / 4 := by rw [hl]; ring
    linarith
  set a := F.X L (Pc x)
  set b := F.X L (Pc y)
  set c := F.X L (Pc (succIn y L))
  set a' := F.X R (Pc x)
  set b' := F.X R (Pc y)
  set c' := F.X R (Pc (succIn x R))
  have hmL: F.X L p = a + (l: ℂ) * (b - a) := F.X_affine L (Pc x) (Pc y) l
  have hmR: F.X R p = a' + (l: ℂ) * (b' - a') := F.X_affine R (Pc x) (Pc y) l
  set Δ := (a' + (l: ℂ) * (b' - a')) - (a + (l: ℂ) * (b - a))
  have htne: (t: ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hΔ: ‖Δ + (t: ℂ) * Bm‖ ≤ 2 ^ 154 * t ^ 2 := by
    have hline := F.B_line hxy l
    have hsub := F.subtree ht0 ht hpar hx hp1
    have v1 := F.V_sub_U ht0 ht E.memL hp1
    have v2 := F.V_sub_U ht0 ht E.memR hp1
    have e: Δ + (t: ℂ) * Bm = (t: ℂ) * ((F.V R p - F.U R p) - (F.V L p - F.U L p) -
        (F.B x y p - Bm)) := by
      simp only [Δ,Frames.V]
      rw [← hmL,← hmR,hline]
      field_simp
      ring
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    calc t * ‖(F.V R p - F.U R p) - (F.V L p - F.U L p) - (F.B x y p - Bm)‖
        ≤ t * (2 ^ 20 * t + 2 ^ 20 * t + 2 ^ 153 * t) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add v2 v1))
            hsub)
      _ ≤ 2 ^ 154 * t ^ 2 := by nlinarith
  have ht12: t ≤ (1 / 2) ^ 300 := ht.trans (half_pow_le (by norm_num))
  have hΔn: ‖Δ‖ ≤ t := by
    have: ‖(t: ℂ) * Bm‖ ≤ t * (1 / 2) ^ 20 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]; gcongr
    have h2: 2 ^ 154 * t ^ 2 ≤ t * (1 / 2) ^ 20 := by
      have: 2 ^ 154 * t ≤ (1 / 2) ^ 20 := by
        calc (2: ℝ) ^ 154 * t ≤ 2 ^ 154 * (1 / 2) ^ 300 := by gcongr
          _ ≤ (1 / 2) ^ 20 := by rw [show 300 = 154 + 146 by norm_num,two_pow_mul_half_pow];
                                 exact half_pow_le (by norm_num)
      nlinarith
    calc ‖Δ‖ = ‖(Δ + (t: ℂ) * Bm) - (t: ℂ) * Bm‖ := by ring_nf
      _ ≤ ‖Δ + (t: ℂ) * Bm‖ + ‖(t: ℂ) * Bm‖ := norm_sub_le _ _
      _ ≤ t * (1 / 2) ^ 20 + t * (1 / 2) ^ 20 := add_le_add (hΔ.trans h2) this
      _ ≤ t := by nlinarith
  have hmain: ∀ dX: ℂ,‖dX - d‖ ≤ 2 ^ 12 * t → 0 < cdet dX Δ := by
    intro dX hdX
    have e1: cdet d (-((t: ℂ) * Bm)) = - (t * cH ^ 2) * cdot d W := by
      have: -((t: ℂ) * Bm) = ((-(t * cH ^ 2): ℝ): ℂ) * (I * W) := by
        simp only [Bm]; push_cast; ring
      rw [this,cdet_smul_right,cdet_I_right]
    have e2: cdet dX Δ = cdet d (-((t: ℂ) * Bm)) + cdet d (Δ + (t: ℂ) * Bm) +
        cdet (dX - d) Δ := by
      rw [← cdet_add_right]; simp only [cdet]; simp; ring
    have b1 := abs_cdet_le d (Δ + (t: ℂ) * Bm)
    have b2 := abs_cdet_le (dX - d) Δ
    have b3: |cdet d (Δ + (t: ℂ) * Bm)| ≤ 2 ^ 155 * t ^ 2 := by
      calc _ ≤ ‖d‖ * ‖Δ + (t: ℂ) * Bm‖ := b1
        _ ≤ 2 * (2 ^ 154 * t ^ 2) := by gcongr
        _ = 2 ^ 155 * t ^ 2 := by ring
    have b4: |cdet (dX - d) Δ| ≤ 2 ^ 12 * t ^ 2 := by
      calc _ ≤ ‖dX - d‖ * ‖Δ‖ := b2
        _ ≤ 2 ^ 12 * t * t := by gcongr
        _ = 2 ^ 12 * t ^ 2 := by ring
    have hmain1: (t * cH ^ 2) * ((3 / 4) * m) ≤ cdet d (-((t: ℂ) * Bm)) := by
      rw [e1]
      have: 0 ≤ t * cH ^ 2 := by unfold cH; positivity
      nlinarith
    have hsmall: (2 ^ 155 + 2 ^ 12) * t < cH ^ 2 * ((3 / 4) * m) := by
      rw [cH_sq]
      have h1: (2 ^ 155 + 2 ^ 12: ℝ) * t ≤ 2 ^ 156 * t := by nlinarith
      have h2: (2: ℝ) ^ 156 * t ≤ (1 / 2) ^ 34300 := by
        calc (2: ℝ) ^ 156 * t ≤ 2 ^ 156 * (1 / 2) ^ 65536 := by gcongr
          _ = (1 / 2) ^ 65380 := by
              rw [show 65536 = 156 + 65380 by norm_num,two_pow_mul_half_pow]
          _ ≤ (1 / 2) ^ 34300 := half_pow_le (by norm_num)
      have h3: (1 / 2: ℝ) ^ 34300 < (1 / 2) ^ 32 * ((3 / 4) * (1 / 2) ^ 34236) := by
        have e: (1 / 2: ℝ) ^ 34300 = (1 / 2) ^ 32 * (1 / 2) ^ 34236 * (1 / 2) ^ 32 := by
          rw [← pow_add,← pow_add]
        rw [e]
        have hA: (0: ℝ) < (1 / 2) ^ 32 := by positivity
        have hB: (0: ℝ) < (1 / 2) ^ 34236 := by positivity
        have h5: (1 / 2: ℝ) ^ 32 < 3 / 4 := by norm_num
        have h6 := mul_lt_mul_of_pos_left h5 (mul_pos hA hB)
        calc (1 / 2: ℝ) ^ 32 * (1 / 2) ^ 34236 * (1 / 2) ^ 32
            < (1 / 2) ^ 32 * (1 / 2) ^ 34236 * (3 / 4) := h6
          _ = (1 / 2) ^ 32 * ((3 / 4) * (1 / 2) ^ 34236) := by ring
      have h4: (1 / 2: ℝ) ^ 32 * ((3 / 4) * (1 / 2) ^ 34236) ≤ (1 / 2) ^ 32 * ((3 / 4) * m) := by
        gcongr
      exact lt_of_lt_of_le (lt_of_le_of_lt (h1.trans h2) h3) h4
    rw [e2]
    have n1 := neg_abs_le (cdet d (Δ + (t: ℂ) * Bm))
    have n2 := neg_abs_le (cdet (dX - d) Δ)
    have n3 := mul_lt_mul_of_pos_left hsmall ht0
    have n4: t * ((2 ^ 155 + 2 ^ 12) * t) = 2 ^ 155 * t ^ 2 + 2 ^ 12 * t ^ 2 := by ring
    have n5: t * (cH ^ 2 * ((3 / 4) * m)) = t * cH ^ 2 * ((3 / 4) * m) := by ring
    linarith
  have hdL: ‖(b - a) - d‖ ≤ 2 ^ 12 * t := by
    rw [show b - a = F.ρ L * flat t (hp.G L) d from F.X_sub L (Pc x) (Pc y)]
    calc _ ≤ 2 ^ 11 * t * ‖d‖ := F.rot_close ht0 ht E.memL d
      _ ≤ 2 ^ 11 * t * 2 := by gcongr
      _ = 2 ^ 12 * t := by ring
  have hdR: ‖(b' - a') - d‖ ≤ 2 ^ 12 * t := by
    rw [show b' - a' = F.ρ R * flat t (hp.G R) d from F.X_sub R (Pc x) (Pc y)]
    calc _ ≤ 2 ^ 11 * t * ‖d‖ := F.rot_close ht0 ht E.memR d
      _ ≤ 2 ^ 11 * t * 2 := by gcongr
      _ = 2 ^ 12 * t := by ring
  have k1 := hmain (b - a) hdL
  have k4 := hmain (b' - a') hdR
  have hc71: succIn y L < 71 := corner_lt E.memL (tmem_succIn y L)
  have hc'71: succIn x R < 71 := corner_lt E.memR (tmem_succIn x R)
  set DL := cdet (b - a) (c - a)
  set DR := cdet (a' - b') (c' - b')
  have hfac: ∀ f,1 ≤ 1 + flatK t (hp.G f) * normSq (hp.G f) := by
    intro f; have := flatK_nonneg ht' (hp.G f); have := normSq_nonneg (hp.G f); nlinarith
  have hDL: (1 / 2: ℝ) ^ 282 ≤ DL := by
    have h := face_cdet_ge E.memL
    rw [cdet_face_eq E.memL E.dL Pc] at h
    simp only [DL,a,b,c]
    rw [F.cdet_X E.memL]
    have := hfac L
    have: (0: ℝ) < (1 / 2) ^ 282 := by positivity
    nlinarith
  have hDR: (1 / 2: ℝ) ^ 282 ≤ DR := by
    have h := face_cdet_ge E.memR
    rw [cdet_face_eq E.memR E.dR Pc] at h
    simp only [DR,a',b',c']
    rw [F.cdet_X E.memR]
    have := hfac R
    have: (0: ℝ) < (1 / 2) ^ 282 := by positivity
    nlinarith
  have hedge4: ∀ f ∈ templateFaces,∀ i j,tmem i f → tmem j f →
      ‖F.X f (Pc i) - F.X f (Pc j)‖ ≤ 4 := by
    intro f hf i j hi hj
    rw [F.X_sub f (Pc j) (Pc i)]
    calc _ ≤ 2 * ‖Pc i - Pc j‖ := F.rot_le ht0 ht hf _
      _ ≤ 2 * 2 := by gcongr; exact norm_Pc_sub_le (corner_lt hf hi) (corner_lt hf hj)
      _ = 4 := by ring
  obtain ⟨txL,tyL⟩ := tmem_of_hasDEdge E.dL
  obtain ⟨tyR,txR⟩ := tmem_of_hasDEdge E.dR
  have ncb: ‖c - b‖ ≤ 4 := hedge4 L E.memL _ _ (tmem_succIn y L) tyL
  have nac: ‖a - c‖ ≤ 4 := hedge4 L E.memL _ _ txL (tmem_succIn y L)
  have nca: ‖c' - a'‖ ≤ 4 := hedge4 R E.memR _ _ (tmem_succIn x R) txR
  have nbc: ‖b' - c'‖ ≤ 4 := hedge4 R E.memR _ _ tyR (tmem_succIn x R)
  have hΔn' : ‖(a + (l: ℂ) * (b - a)) - (a' + (l: ℂ) * (b' - a'))‖ ≤ t := by
    rw [norm_sub_rev]; exact hΔn
  have h4t: 4 * t < (1 / 2) ^ 282 := by
    have hA: (0: ℝ) < (1 / 2) ^ 282 := by positivity
    have h18: (4: ℝ) * (1 / 2) ^ 18 < 1 := by norm_num
    calc 4 * t ≤ 4 * (1 / 2) ^ 300 := by gcongr
      _ = (1 / 2) ^ 282 * (4 * (1 / 2) ^ 18) := by
          rw [show (300: ℕ) = 282 + 18 from rfl,pow_add]; ring
      _ < (1 / 2) ^ 282 * 1 := mul_lt_mul_of_pos_left h18 hA
      _ = (1 / 2) ^ 282 := mul_one _
  have hl2: 4 * t < 2 * l * (1 / 2) ^ 282 := by
    have hlb: (1 / 2: ℝ) ^ 34251 ≤ l := by
      rw [hl,show (34251: ℕ) = 34236 + 15 by norm_num,pow_add]
      rw [le_div_iff₀ (by positivity)]
      calc (1 / 2: ℝ) ^ 34236 * (1 / 2) ^ 15 * 2 ^ 15 = (1 / 2) ^ 34236 := by
            rw [mul_assoc,← mul_pow]; norm_num
        _ ≤ m := hmge
    have e: (1 / 2: ℝ) ^ 34533 = (1 / 2) ^ 34251 * (1 / 2) ^ 282 := by rw [← pow_add]
    have h5: (1 / 2: ℝ) ^ 34533 ≤ l * (1 / 2) ^ 282 := by
      rw [e]; gcongr
    have h6: 4 * t ≤ (1 / 2) ^ 34533 := by
      calc 4 * t ≤ 4 * (1 / 2) ^ 65536 := by gcongr
        _ = (1 / 2) ^ 65534 := by
            rw [show 65536 = 2 + 65534 by norm_num,← two_pow_mul_half_pow 2 65534]; norm_num
        _ ≤ (1 / 2) ^ 34533 := half_pow_le (by norm_num)
    have hpos: (0: ℝ) < l * (1 / 2) ^ 282 := by positivity
    calc 4 * t ≤ l * (1 / 2) ^ 282 := h6.trans h5
      _ < 2 * l * (1 / 2) ^ 282 := by linarith
  have e2 := lerp_e2 a b c l
  have e3 := lerp_e3 a b c l
  have e4 := lerp_e4 a b a' b' l
  have e5 := lerp_e5 a' b' c' l
  have e6 := lerp_e6 a' b' c' l
  have hΔ0 := norm_nonneg Δ
  obtain ⟨hI1,hI2⟩ := nearHinge_inside (a := a) (b := b) (c := c) (a' := a') (b' := b')
    (c' := c') l k1
    (by
      rw [e2]
      calc ‖c - b‖ * ‖Δ‖ ≤ 4 * t := mul_le_mul ncb hΔn hΔ0 (by norm_num)
        _ < (1 / 2) ^ 282 := h4t
        _ ≤ DL := hDL
        _ ≤ 2 * ((1 - l) * DL) := aux_half DL l (le_trans (by positivity) hDL) hl1)
    (by
      rw [e3]
      calc ‖a - c‖ * ‖Δ‖ ≤ 4 * t := mul_le_mul nac hΔn hΔ0 (by norm_num)
        _ < 2 * l * (1 / 2) ^ 282 := hl2
        _ ≤ 2 * (l * DL) := by
            rw [mul_assoc]; gcongr)
    (by rw [e4]; exact k4)
    (by
      rw [e5]
      calc _ ≤ 4 * t := mul_le_mul nca hΔn' (norm_nonneg _) (by norm_num)
        _ < 2 * l * (1 / 2) ^ 282 := hl2
        _ ≤ 2 * (l * DR) := by
            rw [mul_assoc]; gcongr)
    (by
      rw [e6]
      calc _ ≤ 4 * t := mul_le_mul nbc hΔn' (norm_nonneg _) (by norm_num)
        _ < (1 / 2) ^ 282 := h4t
        _ ≤ DR := hDR
        _ ≤ 2 * ((1 - l) * DR) := aux_half DR l (le_trans (by positivity) hDR) hl1)
  refine ⟨((a + (l: ℂ) * (b - a)) + (a' + (l: ℂ) * (b' - a'))) / 2,?_,?_⟩
  · unfold Frames.InTile
    rw [insideTri_face_iff E.memL E.dL (fun i => F.X L (Pc i))]
    exact hI1
  · unfold Frames.InTile
    rw [insideTri_face_iff E.memR E.dR (fun i => F.X R (Pc i))]
    exact hI2
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
def qc (a: ℚ × ℚ): ℂ := ⟨((a.1: ℚ): ℝ),((a.2: ℚ): ℝ)⟩
theorem qc_add2 (a b: ℚ × ℚ): qc (add2 a b) = qc a + qc b := by
  apply Complex.ext <;> simp [qc,add2]
theorem qc_zero: qc (0,0) = 0 := by apply Complex.ext <;> simp [qc]
theorem qc_smul2 (c: ℚ) (a: ℚ × ℚ): qc (smul2 c a) = (((c: ℚ): ℝ): ℂ) * qc a := by
  apply Complex.ext <;> simp [qc,smul2]
theorem qc_J2 (a: ℚ × ℚ): qc (J2 a) = I * qc a := by
  apply Complex.ext <;> simp [qc,J2]
theorem qc_sub_tP (i j: ℕ): qc (sub2 (tP i) (tP j)) = Pc i - Pc j := by
  apply Complex.ext <;> simp [qc,sub2,Pc]
theorem qc_foldr (l: List (ℚ × ℚ)): qc (l.foldr add2 (0,0)) = (l.map qc).sum := by
  induction l with
  | nil => simp [qc_zero]
  | cons x l ih => simp [qc_add2,ih]
theorem qc_foldr_filter (l: List ℕ) (p: ℕ → Bool) (g: ℕ → ℚ × ℚ) :
    qc (((l.filter p).map g).foldr add2 (0,0)) =
      (l.map fun v => if p v = true then qc (g v) else 0).sum := by
  rw [qc_foldr,List.map_map]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.map_cons,List.sum_cons,ih]; simp [h]
    · rw [ih]; simp [h]
theorem cdet_qc (a b: ℚ × ℚ): ((det2 a b: ℚ): ℝ) = cdet (qc a) (qc b) := by
  simp [det2,cdet,qc]
def momC (par: ℕ → ℕ) (v: ℕ): ℂ :=
  I * ∑ z ∈ Sx par v,((kappa z: ℝ): ℂ) * (Pc z - Pc 3)
theorem qc_subtreeMoment (par: ℕ → ℕ) (v: ℕ): qc (subtreeMoment par v) = momC par v := by
  unfold subtreeMoment momC
  rw [qc_J2,qc_foldr,List.map_map]
  congr 1
  have hnd: ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  have e: ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).toFinset = Sx par v := by
    ext z; simp [Sx]
  rw [e]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.comp,qc_smul2,qc_sub_tP,hub]
def spokeC (par: ℕ → ℕ) (v: ℕ): ℂ :=
  if par v = 3 ∧ 3 ≤ v then momC par v else 0
theorem qc_hubD_arc {par: ℕ → ℕ} (h: par hub ∈ hubArc) :
    qc (hubD par) = -(spokeC par 0 + spokeC par 15 + spokeC par 48 + spokeC par 49 +
      spokeC par 47 + spokeC par 16 + spokeC par 50 + spokeC par 52 + spokeC par 51 +
      spokeC par 2) := by
  unfold hubD
  simp only [h,↓reduceIte]
  rw [qc_smul2,qc_foldr_filter]
  simp [hubSpokes,hubArc,hub,spokeC,qc_subtreeMoment]
  ring
theorem qc_hubD_notArc {par: ℕ → ℕ} (h: par hub ∉ hubArc) :
    qc (hubD par) = spokeC par 4 + spokeC par 5 + spokeC par 1 + spokeC par 11 +
      spokeC par 17 + spokeC par 14 := by
  unfold hubD
  simp only [h,↓reduceIte]
  rw [qc_foldr_filter]
  simp [hubArc,hub,spokeC,qc_subtreeMoment]
  ring
variable {hp: HParams} {t: ℝ} {par: ℕ → ℕ}
theorem Frames.B_at (F: Frames hp t par) (z w: ℕ) :
    F.B z w (Pc z) = F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z) := by
  simp [Frames.B]
theorem Frames.norm_U_le (F: Frames hp t par) (ht0: 0 < t) {f: ℕ × ℕ × ℕ}
    (hf: f ∈ templateFaces) {p: ℂ} (hp1: ‖p‖ ≤ 1): ‖F.U f p‖ ≤ 2 ^ 12 := by
  have hG := hp.norm_G_le hf
  have h1: ‖((1 / 2 * cdot (hp.G f) p: ℝ): ℂ) * hp.G f‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have := abs_cdot_le (hp.G f) p
    have h2: |cdot (hp.G f) p| ≤ 2 := by
      calc _ ≤ ‖hp.G f‖ * ‖p‖ := this
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := by ring
    calc |(1 / 2: ℝ)| * |cdot (hp.G f) p| * ‖hp.G f‖ ≤ 1 / 2 * 2 * 2 := by
          rw [abs_of_pos (by norm_num: (0: ℝ) < 1 / 2)]; gcongr
      _ = 2 := by norm_num
  have h2: ‖F.τ f / t‖ ≤ 2 ^ 11 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,div_le_iff₀ ht0]
    exact F.hτ f hf
  have h3: ‖((F.ω f: ℝ): ℂ) * I * p‖ ≤ 2 ^ 10 := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hω: |F.ω f| ≤ 2 ^ 10 := by
      simp only [Frames.ω]
      rw [abs_div,abs_of_pos ht0,div_le_iff₀ ht0]
      have := Complex.abs_im_le_norm (F.ρ f - 1)
      simp only [sub_im,one_im,sub_zero] at this
      exact this.trans (F.hρ1 f hf)
    calc |F.ω f| * ‖p‖ ≤ 2 ^ 10 * 1 := by gcongr
      _ = 2 ^ 10 := by ring
  simp only [Frames.U]
  calc _ ≤ ‖((1 / 2 * cdot (hp.G f) p: ℝ): ℂ) * hp.G f + F.τ f / t‖ +
        ‖((F.ω f: ℝ): ℂ) * I * p‖ := norm_add_le _ _
    _ ≤ (‖((1 / 2 * cdot (hp.G f) p: ℝ): ℂ) * hp.G f‖ + ‖F.τ f / t‖) +
        ‖((F.ω f: ℝ): ℂ) * I * p‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 + 2 ^ 11) + 2 ^ 10 := by gcongr
    _ ≤ 2 ^ 12 := by norm_num
theorem Frames.spoke_bound (F: Frames hp t par) (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    (hpar: IsRimForest par) {w: ℕ} (hw: tEdgeB 3 w = true) (hne: par 3 ≠ w) :
    ‖F.B 3 w (Pc 3) - ((cH ^ 2: ℝ): ℂ) * spokeC par w‖ ≤ 2 ^ 153 * t := by
  have hw71 := (tEdgeB_lt hw).2.1
  have hP3: ‖Pc 3‖ ≤ 1 := norm_Pc_le (by norm_num)
  unfold spokeC
  split_ifs with hc
  · obtain ⟨hpw,hw3⟩ := hc
    have hwi: tInterior w := ⟨hw3,hw71⟩
    have hs := F.subtree ht0 ht hpar hwi hP3
    rw [hpw] at hs
    have ha := F.B_antisymm (tIntEdgeB_of_interior hw3 (by rw [tEdgeB_comm]; exact hw)) (Pc 3)
    rw [ha]
    have hsum: ∑ z ∈ Sx par w,((kappa z: ℝ): ℂ) * (Pc z - Pc 3) =
        -∑ z ∈ Sx par w,((kappa z: ℝ): ℂ) * (Pc 3 - Pc z) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro z _; ring
    have e: -F.B w 3 (Pc 3) - ((cH ^ 2: ℝ): ℂ) * momC par w =
        -(F.B w 3 (Pc 3) - ((cH ^ 2: ℝ): ℂ) * I *
          ∑ z ∈ Sx par w,((kappa z: ℝ): ℂ) * (Pc 3 - Pc z)) := by
      simp only [momC]; rw [hsum]; ring
    rw [e,norm_neg]
    exact hs
  · have hnp: ¬ IsParentEdge par 3 w := by
      rintro (⟨-,h⟩ | ⟨hwi,h⟩)
      · exact hne h
      · exact hc ⟨h,hwi.1⟩
    have hb := F.hinge_B ht0 ht (tIntEdgeB_of_interior le_rfl hw) hnp hP3
    rw [mul_zero,sub_zero]
    calc _ ≤ 2 ^ 140 * t := hb
      _ ≤ 2 ^ 153 * t := by gcongr <;> norm_num
theorem norm_list_sum_le' (l: List ℕ) (E: ℕ → ℂ) (C: ℝ) (h: ∀ w ∈ l,‖E w‖ ≤ C) :
    ‖(l.map E).sum‖ ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun w hw => h w (by simp [hw]))
    calc _ ≤ ‖E x‖ + ‖(l.map E).sum‖ := norm_add_le _ _
      _ ≤ C + l.length * C := add_le_add h1 h2
      _ = ((l.length + 1: ℕ): ℝ) * C := by push_cast; ring
theorem Frames.hub_approx (F: Frames hp t par) (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    (hpar: IsRimForest par) :
    ‖(F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)) - ((cH ^ 2: ℝ): ℂ) * qc (hubD par)‖ ≤
      2 ^ 157 * t := by
  have f1: leftFace 4 3 = leftFace 3 0 := hub_fan 0 (by norm_num)
  have f2: leftFace 5 3 = leftFace 3 4 := hub_fan 1 (by norm_num)
  have f3: leftFace 1 3 = leftFace 3 5 := hub_fan 2 (by norm_num)
  have f4: leftFace 11 3 = leftFace 3 1 := hub_fan 3 (by norm_num)
  have f5: leftFace 17 3 = leftFace 3 11 := hub_fan 4 (by norm_num)
  have f6: leftFace 14 3 = leftFace 3 17 := hub_fan 5 (by norm_num)
  have htel: F.B 3 4 (Pc 3) + F.B 3 5 (Pc 3) + F.B 3 1 (Pc 3) + F.B 3 11 (Pc 3) +
      F.B 3 17 (Pc 3) + F.B 3 14 (Pc 3) = F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3) := by
    simp only [Frames.B_at]
    rw [f1,f2,f3,f4,f5,f6,hub_faces.1,hub_faces.2]
    ring
  have hperm: (nbrs 3).Perm hubSpokes := List.isPerm_iff.mp hub_nbrs
  have hsum: ((hubSpokes.map fun w => F.B 3 w (Pc 3))).sum = 0 := by
    rw [← (hperm.map _).sum_eq,F.vertex_identity ⟨le_rfl,by norm_num⟩ (Pc 3)]
    simp
  simp only [hubSpokes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hsum
  have hsp: ∀ w ∈ hubSpokes,tEdgeB 3 w = true := fun w hw =>
    mem_nbrs.mp (hperm.mem_iff.mpr hw)
  set E: ℕ → ℂ := fun w => F.B 3 w (Pc 3) - ((cH ^ 2: ℝ): ℂ) * spokeC par w with hE
  by_cases h: par hub ∈ hubArc
  · rw [qc_hubD_arc h]
    set rest: List ℕ := [0,15,48,49,47,16,50,52,51,2] with hrest
    have hb: ∀ w ∈ rest,‖E w‖ ≤ 2 ^ 153 * t := by
      intro w hw
      have hw' : w ∈ hubSpokes := by
        simp only [hrest,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hna: w ∉ hubArc := by
        simp only [hrest,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact F.spoke_bound ht0 ht hpar (hsp w hw') (fun h0 => hna (h0 ▸ h))
    have e: (F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)) - ((cH ^ 2: ℝ): ℂ) *
        -(spokeC par 0 + spokeC par 15 + spokeC par 48 + spokeC par 49 +
        spokeC par 47 + spokeC par 16 + spokeC par 50 + spokeC par 52 + spokeC par 51 +
        spokeC par 2) = -(rest.map E).sum := by
      simp only [hrest,hE,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      linear_combination -htel + hsum
    rw [e,norm_neg]
    calc _ ≤ rest.length * (2 ^ 153 * t) := norm_list_sum_le' rest E _ hb
      _ ≤ 2 ^ 157 * t := by simp only [hrest,List.length_cons,List.length_nil]; norm_num; nlinarith
  · rw [qc_hubD_notArc h]
    set arc: List ℕ := [4,5,1,11,17,14] with harc
    have hb: ∀ w ∈ arc,‖E w‖ ≤ 2 ^ 153 * t := by
      intro w hw
      have hw' : w ∈ hubSpokes := by
        simp only [harc,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have ha: w ∈ hubArc := hw
      exact F.spoke_bound ht0 ht hpar (hsp w hw') (fun h0 => h (h0 ▸ ha))
    have e: (F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)) - ((cH ^ 2: ℝ): ℂ) *
        (spokeC par 4 + spokeC par 5 + spokeC par 1 + spokeC par 11 +
        spokeC par 17 + spokeC par 14) = (arc.map E).sum := by
      simp only [harc,hE,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      linear_combination -htel
    rw [e]
    calc _ ≤ arc.length * (2 ^ 153 * t) := norm_list_sum_le' arc E _ hb
      _ ≤ 2 ^ 157 * t := by simp only [harc,List.length_cons,List.length_nil]; norm_num; nlinarith
theorem bary (A B C q: ℂ) (la lb lc: ℝ) (h: la + lb + lc = 1)
    (hq: q = (la: ℂ) * A + (lb: ℂ) * B + (lc: ℂ) * C) :
    cdet (B - A) (q - A) = lc * cdet (B - A) (C - A) ∧
      cdet (C - B) (q - B) = la * cdet (B - A) (C - A) ∧
      cdet (A - C) (q - C) = lb * cdet (B - A) (C - A) := by
  have hla: la = 1 - lb - lc := by linarith
  subst hq hla
  refine ⟨?_,?_,?_⟩ <;>
  · simp only [cdet,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem cdet_decomp (u v w: ℂ) :
    ((cdet u v: ℝ): ℂ) * w = ((cdet w v: ℝ): ℂ) * u + ((cdet u w: ℝ): ℂ) * v := by
  apply Complex.ext <;>
  · simp only [cdet,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]; ring
theorem det_pert {u v w: ℂ} {M: ℝ} (hu: ‖u‖ ≤ 4) (h: 4 * ‖w - v‖ < M) (hM: M ≤ cdet u v) :
    0 < cdet u w := by
  have e: cdet u w = cdet u v + cdet u (w - v) := by rw [← cdet_add_right]; ring_nf
  have b := abs_cdet_le u (w - v)
  have b2: ‖u‖ * ‖w - v‖ ≤ 4 * ‖w - v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have := neg_abs_le (cdet u (w - v))
  linarith
theorem hub_K_ge: (1 / 2: ℚ) ^ 60 ≤ det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) := by
  decide +kernel
theorem hub_faces_mem: ((0: ℕ),(4: ℕ),(3: ℕ)) ∈ templateFaces ∧
    ((3: ℕ),(14: ℕ),(15: ℕ)) ∈ templateFaces := by
  decide +kernel
theorem tpow {t: ℝ} (ht: t ≤ (1 / 2) ^ 65536) {a b: ℕ} (hab: a + b ≤ 65536) :
    (2: ℝ) ^ a * t ≤ (1 / 2) ^ b := by
  have e := two_pow_mul_half_pow a (65536 - a)
  rw [show a + (65536 - a) = 65536 by omega] at e
  calc (2: ℝ) ^ a * t ≤ 2 ^ a * (1 / 2) ^ 65536 := by gcongr
    _ = (1 / 2) ^ (65536 - a) := e
    _ ≤ (1 / 2) ^ b := half_pow_le (by omega)
theorem hub_final_num {t: ℝ} (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536) :
    2 ^ 161 * t ^ 2 < t * ((1 / 2) ^ 34272 * (1 / 2) ^ 282) := by
  have h1: (2: ℝ) ^ 161 * t ≤ (1 / 2) ^ 34555 := tpow ht (by norm_num)
  have h2: (1 / 2: ℝ) ^ 34555 < (1 / 2) ^ 34272 * (1 / 2) ^ 282 := by
    rw [← pow_add,show (34555: ℕ) = 34272 + 282 + 1 by norm_num,pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) ht0
  calc (2: ℝ) ^ 161 * t ^ 2 = t * (2 ^ 161 * t) := by ring
    _ < _ := h3
set_option maxHeartbeats 4000000 in
theorem Frames.hub_overlap (F: Frames hp t par) (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    (hpar: IsRimForest par) (hw: hubWitness par) :
    ∃ y,F.InTile (0,4,3) y ∧ F.InTile (3,14,15) y := by
  have ht' : 0 ≤ t := ht0.le
  obtain ⟨hF,hF'⟩ := hub_faces_mem
  have happ := F.hub_approx ht0 ht hpar
  obtain ⟨hm1,hm2⟩ := hub_margin hw
  rw [cdet_qc,qc_sub_tP] at hm1
  rw [cdet_qc,qc_sub_tP] at hm2
  simp only [hub] at hm1 hm2
  have hK: (1 / 2: ℝ) ^ 60 ≤ cdet (Pc 3 - Pc 14) (Pc 4 - Pc 3) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hub_K_ge
    rw [cdet_qc,qc_sub_tP,qc_sub_tP] at h'
    push_cast at h'
    simpa only [hub] using h'
  generalize qc (hubD par) = D at happ hm1 hm2
  have hmge := mEdge_ge
  have hm0 := mEdge_pos
  have hm1' : mEdge ≤ 1 := by
    have h1: (1: ℝ) ≤ kappaDen := Nat.one_le_cast.mpr kappaDen_pos
    have h2: (1: ℝ) ≤ 2 ^ 336 := one_le_pow₀ (by norm_num)
    have h3: (1: ℝ) ≤ kappaDen * 2 ^ 336 := one_le_mul_of_one_le_of_one_le h1 h2
    simp only [mEdge]
    rw [div_le_one (lt_of_lt_of_le one_pos h3)]
    exact h3
  generalize mEdge = m at hm1 hm2 hmge hm0 hm1'
  have hc: cH ^ 2 = (1 / 2: ℝ) ^ 32 := cH_sq
  have n157: (2: ℝ) ^ 157 * t ≤ 1 := by simpa using tpow ht (a := 157) (b := 0) (by norm_num)
  have n77: (2: ℝ) ^ 77 * t ≤ 1 / 2 := by simpa using tpow ht (a := 77) (b := 1) (by norm_num)
  have nfin := hub_final_num ht0 ht
  have nP: ∀ i j: ℕ,i < 71 → j < 71 → ‖Pc i - Pc j‖ ≤ 2 := fun i j hi hj => norm_Pc_sub_le hi hj
  have n0 := nP 0 3 (by norm_num) (by norm_num)
  have n4 := nP 4 3 (by norm_num) (by norm_num)
  have n14 := nP 14 3 (by norm_num) (by norm_num)
  have n15 := nP 15 3 (by norm_num) (by norm_num)
  have ne1 := nP 3 14 (by norm_num) (by norm_num)
  have n015 := nP 0 15 (by norm_num) (by norm_num)
  have hP3: ‖Pc 3‖ ≤ 1 := norm_Pc_le (by norm_num)
  obtain ⟨Dc,hDc⟩: ∃ Dc: ℂ,Dc = ((cH ^ 2: ℝ): ℂ) * D := ⟨_,rfl⟩
  rw [← hDc] at happ
  have hDcn: ‖Dc‖ ≤ 2 ^ 14 := by
    have hU1 := F.norm_U_le ht0 hF hP3
    have hU2 := F.norm_U_le ht0 hF' hP3
    calc ‖Dc‖ = ‖(F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)) -
          ((F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)) - Dc)‖ := by ring_nf
      _ ≤ ‖F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)‖ +
          ‖(F.U (3,14,15) (Pc 3) - F.U (0,4,3) (Pc 3)) - Dc‖ := norm_sub_le _ _
      _ ≤ (2 ^ 12 + 2 ^ 12) + 2 ^ 157 * t := add_le_add ((norm_sub_le _ _).trans
          (add_le_add hU2 hU1)) happ
      _ ≤ 2 ^ 14 := by linarith
  obtain ⟨ε,hε⟩: ∃ ε: ℝ,ε = (1 / 2) ^ 32 * m * (1 / 2) ^ 4 := ⟨_,rfl⟩
  have hε0: 0 < ε := by rw [hε]; positivity
  have hεge: (1 / 2: ℝ) ^ 34272 ≤ ε := by
    rw [hε,show (34272: ℕ) = 32 + 34236 + 4 by norm_num,pow_add,pow_add]
    gcongr
  have hε1: ε ≤ 1 := by
    rw [hε]
    calc (1 / 2: ℝ) ^ 32 * m * (1 / 2) ^ 4 ≤ (1 / 2) ^ 32 * 1 * (1 / 2) ^ 4 := by gcongr
      _ ≤ 1 := by norm_num
  obtain ⟨K,hKdef⟩: ∃ K: ℝ,K = cdet (Pc 3 - Pc 14) (Pc 4 - Pc 3) := ⟨_,rfl⟩
  rw [← hKdef] at hK
  have hK0: 0 < K := lt_of_lt_of_le (by positivity) hK
  have hK4: K ≤ 4 := by
    rw [hKdef]
    calc _ ≤ |cdet (Pc 3 - Pc 14) (Pc 4 - Pc 3)| := le_abs_self _
      _ ≤ ‖Pc 3 - Pc 14‖ * ‖Pc 4 - Pc 3‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  obtain ⟨W,hW⟩: ∃ W: ℂ,W = Dc - (ε: ℂ) * (Pc 0 - Pc 15) := ⟨_,rfl⟩
  have hWn: ‖W‖ ≤ 2 ^ 15 := by
    rw [hW]
    calc _ ≤ ‖Dc‖ + ‖(ε: ℂ) * (Pc 0 - Pc 15)‖ := norm_sub_le _ _
      _ = ‖Dc‖ + ε * ‖Pc 0 - Pc 15‖ := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε0]
      _ ≤ 2 ^ 14 + 1 * 2 := by gcongr
      _ ≤ 2 ^ 15 := by norm_num
  have hWa: cdet W (Pc 4 - Pc 3) =
      cH ^ 2 * cdet D (Pc 4 - Pc 3) - ε * cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3) := by
    rw [hW,hDc,cdet_sub_left,cdet_smul_left,cdet_smul_left]
  have hWb: cdet (Pc 3 - Pc 14) W =
      cH ^ 2 * cdet (Pc 3 - Pc 14) D - ε * cdet (Pc 3 - Pc 14) (Pc 0 - Pc 15) := by
    rw [hW,hDc,cdet_sub_right,cdet_smul_right,cdet_smul_right]
  have b1: |cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3)| ≤ 4 := by
    calc _ ≤ ‖Pc 0 - Pc 15‖ * ‖Pc 4 - Pc 3‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have b2: |cdet (Pc 3 - Pc 14) (Pc 0 - Pc 15)| ≤ 4 := by
    calc _ ≤ ‖Pc 3 - Pc 14‖ * ‖Pc 0 - Pc 15‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have b3: |cdet W (Pc 4 - Pc 3)| ≤ 2 ^ 16 := by
    calc _ ≤ ‖W‖ * ‖Pc 4 - Pc 3‖ := abs_cdet_le _ _
      _ ≤ 2 ^ 15 * 2 := by gcongr
      _ = 2 ^ 16 := by norm_num
  have b4: |cdet (Pc 3 - Pc 14) W| ≤ 2 ^ 16 := by
    calc _ ≤ ‖Pc 3 - Pc 14‖ * ‖W‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 ^ 15 := by gcongr
      _ = 2 ^ 16 := by norm_num
  have hK76: (2: ℝ) ^ 16 ≤ 2 ^ 76 * K := by
    calc (2: ℝ) ^ 16 = 2 ^ 76 * (1 / 2) ^ 60 := by norm_num
      _ ≤ 2 ^ 76 * K := by gcongr
  obtain ⟨α,hα⟩: ∃ α: ℝ,α = cdet W (Pc 4 - Pc 3) / K := ⟨_,rfl⟩
  obtain ⟨β,hβ⟩: ∃ β: ℝ,β = cdet (Pc 3 - Pc 14) W / K := ⟨_,rfl⟩
  have hαge: ε ≤ α := by
    rw [hα,le_div_iff₀ hK0,hWa,hc]
    have := neg_abs_le (cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3))
    have h4: ε * K ≤ ε * 4 := mul_le_mul_of_nonneg_left hK4 hε0.le
    have h5: (1 / 2: ℝ) ^ 32 * m ≤ (1 / 2) ^ 32 * cdet D (Pc 4 - Pc 3) := by gcongr
    have h6: ε * cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3) ≤ ε * 4 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b1) hε0.le
    rw [hε] at h4 h6 ⊢
    linarith
  have hβge: ε ≤ β := by
    rw [hβ,le_div_iff₀ hK0,hWb,hc]
    have h4: ε * K ≤ ε * 4 := mul_le_mul_of_nonneg_left hK4 hε0.le
    have h5: (1 / 2: ℝ) ^ 32 * m ≤ (1 / 2) ^ 32 * cdet (Pc 3 - Pc 14) D := by gcongr
    have h6: ε * cdet (Pc 3 - Pc 14) (Pc 0 - Pc 15) ≤ ε * 4 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b2) hε0.le
    rw [hε] at h4 h6 ⊢
    linarith
  have hαle: α ≤ 2 ^ 76 := by
    rw [hα,div_le_iff₀ hK0]
    linarith [le_abs_self (cdet W (Pc 4 - Pc 3))]
  have hβle: β ≤ 2 ^ 76 := by
    rw [hβ,div_le_iff₀ hK0]
    linarith [le_abs_self (cdet (Pc 3 - Pc 14) W)]
  have hdec: W = (β: ℂ) * (Pc 4 - Pc 3) + (α: ℂ) * (Pc 3 - Pc 14) := by
    have h := cdet_decomp (Pc 3 - Pc 14) (Pc 4 - Pc 3) W
    rw [← hKdef] at h
    have hKc: (K: ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    apply mul_left_cancel₀ hKc
    rw [h,hα,hβ]
    push_cast
    field_simp
    ring
  obtain ⟨c1,hc1⟩: ∃ c: ℂ,c = (ε: ℂ) * (Pc 0 - Pc 3) + (β: ℂ) * (Pc 4 - Pc 3) := ⟨_,rfl⟩
  obtain ⟨c2,hc2⟩: ∃ c: ℂ,c = (ε: ℂ) * (Pc 15 - Pc 3) + (α: ℂ) * (Pc 14 - Pc 3) :=
    ⟨_,rfl⟩
  have hc12: c1 - c2 = Dc := by
    rw [hc1,hc2]
    linear_combination hW - hdec
  have hc1n: ‖c1‖ ≤ 2 ^ 78 := by
    rw [hc1]
    calc _ ≤ ‖(ε: ℂ) * (Pc 0 - Pc 3)‖ + ‖(β: ℂ) * (Pc 4 - Pc 3)‖ := norm_add_le _ _
      _ = ε * ‖Pc 0 - Pc 3‖ + β * ‖Pc 4 - Pc 3‖ := by
          rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
            Real.norm_eq_abs,abs_of_pos hε0,abs_of_pos (lt_of_lt_of_le hε0 hβge)]
      _ ≤ 1 * 2 + 2 ^ 76 * 2 := by gcongr
      _ ≤ 2 ^ 78 := by norm_num
  have hc2n: ‖c2‖ ≤ 2 ^ 78 := by
    rw [hc2]
    calc _ ≤ ‖(ε: ℂ) * (Pc 15 - Pc 3)‖ + ‖(α: ℂ) * (Pc 14 - Pc 3)‖ := norm_add_le _ _
      _ = ε * ‖Pc 15 - Pc 3‖ + α * ‖Pc 14 - Pc 3‖ := by
          rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
            Real.norm_eq_abs,abs_of_pos hε0,abs_of_pos (lt_of_lt_of_le hε0 hαge)]
      _ ≤ 1 * 2 + 2 ^ 76 * 2 := by gcongr
      _ ≤ 2 ^ 78 := by norm_num
  have htε: t * ε + t * β ≤ 1 / 2 := by
    have: t * ε + t * β ≤ t * (1 + 2 ^ 76) := by
      rw [← mul_add]; gcongr
    nlinarith
  have htα: t * ε + t * α ≤ 1 / 2 := by
    have: t * ε + t * α ≤ t * (1 + 2 ^ 76) := by
      rw [← mul_add]; gcongr
    nlinarith
  obtain ⟨q,hq⟩: ∃ q: ℂ,q = Pc 3 + (t: ℂ) * c1 := ⟨_,rfl⟩
  obtain ⟨q',hq'⟩: ∃ q: ℂ,q = Pc 3 + (t: ℂ) * c2 := ⟨_,rfl⟩
  have hfac: ∀ f,1 ≤ 1 + flatK t (hp.G f) * normSq (hp.G f) := by
    intro f; have := flatK_nonneg ht' (hp.G f); have := normSq_nonneg (hp.G f); nlinarith
  refine ⟨F.X (0,4,3) q,?_,?_⟩
  ·
    have hDF := face_cdet_ge hF
    simp only at hDF
    obtain ⟨e1,e2,e3⟩ := bary (Pc 0) (Pc 4) (Pc 3) q (t * ε) (t * β) (1 - t * ε - t * β)
      (by ring) (by rw [hq,hc1]; push_cast; ring)
    have hf := hfac (0,4,3)
    have hDF0: 0 < cdet (Pc 4 - Pc 0) (Pc 3 - Pc 0) := lt_of_lt_of_le (by positivity) hDF
    have hβ0: 0 < β := lt_of_lt_of_le hε0 hβge
    show InsideTri (F.X (0,4,3) (Pc 0)) (F.X (0,4,3) (Pc 4)) (F.X (0,4,3) (Pc 3))
      (F.X (0,4,3) q)
    left
    refine ⟨?_,?_,?_⟩
    · rw [F.cdet_X hF,e1]
      have: 0 < 1 - t * ε - t * β := by linarith
      positivity
    · rw [F.cdet_X hF,e2]; positivity
    · rw [F.cdet_X hF,e3]; positivity
  ·
    have hDF := face_cdet_ge hF'
    simp only at hDF
    obtain ⟨e1,e2,e3⟩ := bary (Pc 3) (Pc 14) (Pc 15) q' (1 - t * ε - t * α) (t * α) (t * ε)
      (by ring) (by rw [hq',hc2]; push_cast; ring)
    have hf := hfac (3,14,15)
    have hα0: 0 < α := lt_of_lt_of_le hε0 hαge
    have hY: ‖F.X (0,4,3) q - F.X (3,14,15) q'‖ ≤ 2 ^ 159 * t ^ 2 := by
      have htne: (t: ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hX: ∀ f p,F.X f p = p + (t: ℂ) * F.V f p := by
        intro f p; simp only [Frames.V]; field_simp; ring
      have r1 := F.rot_close ht0 ht hF ((t: ℂ) * c1)
      have r2 := F.rot_close ht0 ht hF' ((t: ℂ) * c2)
      have v1 := F.V_sub_U ht0 ht hF hP3
      have v2 := F.V_sub_U ht0 ht hF' hP3
      have s1 := F.X_sub (0,4,3) (Pc 3) q
      have s2 := F.X_sub (3,14,15) (Pc 3) q'
      rw [show q - Pc 3 = (t: ℂ) * c1 by rw [hq]; ring] at s1
      rw [show q' - Pc 3 = (t: ℂ) * c2 by rw [hq']; ring] at s2
      have h1 := hX (0,4,3) (Pc 3)
      have h2 := hX (3,14,15) (Pc 3)
      set A1 := F.ρ (0,4,3) * flat t (hp.G (0,4,3)) ((t: ℂ) * c1)
      set A2 := F.ρ (3,14,15) * flat t (hp.G (3,14,15)) ((t: ℂ) * c2)
      set V1 := F.V (0,4,3) (Pc 3)
      set V2 := F.V (3,14,15) (Pc 3)
      set U1 := F.U (0,4,3) (Pc 3)
      set U2 := F.U (3,14,15) (Pc 3)
      have e: F.X (0,4,3) q - F.X (3,14,15) q' =
          (A1 - (t: ℂ) * c1) - (A2 - (t: ℂ) * c2) -
            (t: ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc)) := by
        have := hc12
        linear_combination s1 - s2 + h1 - h2 + (t: ℂ) * hc12
      rw [e]
      have ntc1: ‖(t: ℂ) * c1‖ ≤ t * 2 ^ 78 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]; gcongr
      have ntc2: ‖(t: ℂ) * c2‖ ≤ t * 2 ^ 78 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]; gcongr
      have k1: ‖A1 - (t: ℂ) * c1‖ ≤ 2 ^ 89 * t ^ 2 := by
        calc _ ≤ 2 ^ 11 * t * ‖(t: ℂ) * c1‖ := r1
          _ ≤ 2 ^ 11 * t * (t * 2 ^ 78) := by gcongr
          _ = 2 ^ 89 * t ^ 2 := by ring
      have k2: ‖A2 - (t: ℂ) * c2‖ ≤ 2 ^ 89 * t ^ 2 := by
        calc _ ≤ 2 ^ 11 * t * ‖(t: ℂ) * c2‖ := r2
          _ ≤ 2 ^ 11 * t * (t * 2 ^ 78) := by gcongr
          _ = 2 ^ 89 * t ^ 2 := by ring
      have k3: ‖(t: ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ ≤
          t * (2 ^ 20 * t + 2 ^ 20 * t + 2 ^ 157 * t) := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add v2 v1)) happ)
      calc _ ≤ ‖(A1 - (t: ℂ) * c1) - (A2 - (t: ℂ) * c2)‖ +
            ‖(t: ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ := norm_sub_le _ _
        _ ≤ (‖A1 - (t: ℂ) * c1‖ + ‖A2 - (t: ℂ) * c2‖) +
            ‖(t: ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2 ^ 89 * t ^ 2 + 2 ^ 89 * t ^ 2) + t * (2 ^ 20 * t + 2 ^ 20 * t + 2 ^ 157 * t) := by
            gcongr
        _ ≤ 2 ^ 159 * t ^ 2 := by nlinarith
    have hedge: ∀ i j,tmem i (3,14,15) → tmem j (3,14,15) →
        ‖F.X (3,14,15) (Pc i) - F.X (3,14,15) (Pc j)‖ ≤ 4 := by
      intro i j hi hj
      rw [F.X_sub (3,14,15) (Pc j) (Pc i)]
      calc _ ≤ 2 * ‖Pc i - Pc j‖ := F.rot_le ht0 ht hF' _
        _ ≤ 2 * 2 := by gcongr; exact norm_Pc_sub_le (corner_lt hF' hi) (corner_lt hF' hj)
        _ = 4 := by ring
    have m3: tmem 3 (3,14,15) := Or.inl rfl
    have m14: tmem 14 (3,14,15) := Or.inr (Or.inl rfl)
    have m15: tmem 15 (3,14,15) := Or.inr (Or.inr rfl)
    set L := t * ((1 / 2: ℝ) ^ 34272 * (1 / 2) ^ 282) with hL
    have h4Y: 4 * ‖F.X (0,4,3) q - F.X (3,14,15) q'‖ < L := by
      calc _ ≤ 4 * (2 ^ 159 * t ^ 2) := by gcongr
        _ = 2 ^ 161 * t ^ 2 := by ring
        _ < L := nfin
    have hD0: 0 ≤ cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := le_trans (by positivity) hDF
    have hLε: L ≤ t * ε * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
      rw [hL,mul_assoc]; gcongr
    have hLα: L ≤ t * α * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
      rw [hL,mul_assoc]; gcongr; exact hεge.trans hαge
    have hLm: L ≤ (1 - t * ε - t * α) * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
      have ht1: t ≤ 1 / 2 := by nlinarith
      have hs: (1 / 2: ℝ) ^ 34272 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have: L ≤ 1 / 2 * (1 / 2) ^ 282 := by
        rw [hL]
        calc t * ((1 / 2: ℝ) ^ 34272 * (1 / 2) ^ 282) ≤ 1 / 2 * (1 * (1 / 2) ^ 282) := by
              gcongr
          _ = 1 / 2 * (1 / 2) ^ 282 := by rw [one_mul]
      calc L ≤ 1 / 2 * (1 / 2) ^ 282 := this
        _ ≤ (1 - t * ε - t * α) * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
            gcongr <;> linarith
    have hfm: ∀ x: ℝ,0 ≤ x → x ≤ (1 + flatK t (hp.G (3,14,15)) *
        normSq (hp.G (3,14,15))) * x := fun x hx => by nlinarith
    show InsideTri (F.X (3,14,15) (Pc 3)) (F.X (3,14,15) (Pc 14)) (F.X (3,14,15) (Pc 15))
      (F.X (0,4,3) q)
    left
    refine ⟨?_,?_,?_⟩
    · apply det_pert (hedge 14 3 m14 m3) (v := F.X (3,14,15) q' - F.X (3,14,15) (Pc 3))
        (M := L)
      · rw [show F.X (0,4,3) q - F.X (3,14,15) (Pc 3) -
            (F.X (3,14,15) q' - F.X (3,14,15) (Pc 3)) =
            F.X (0,4,3) q - F.X (3,14,15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF',e1]
        exact hLε.trans (by rw [mul_comm (t * ε)]; exact hfm _ (by positivity))
    · apply det_pert (hedge 15 14 m15 m14) (v := F.X (3,14,15) q' - F.X (3,14,15) (Pc 14))
        (M := L)
      · rw [show F.X (0,4,3) q - F.X (3,14,15) (Pc 14) -
            (F.X (3,14,15) q' - F.X (3,14,15) (Pc 14)) =
            F.X (0,4,3) q - F.X (3,14,15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF',e2]
        exact hLm.trans (hfm _ (by nlinarith))
    · apply det_pert (hedge 3 15 m3 m15) (v := F.X (3,14,15) q' - F.X (3,14,15) (Pc 15))
        (M := L)
      · rw [show F.X (0,4,3) q - F.X (3,14,15) (Pc 15) -
            (F.X (3,14,15) q' - F.X (3,14,15) (Pc 15)) =
            F.X (0,4,3) q - F.X (3,14,15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF',e3]
        exact hLα.trans (by rw [mul_comm (t * α)]; exact hfm _ (by positivity))
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
theorem overlapC_of_frames {hp: HParams} {t: ℝ} {par: ℕ → ℕ} {Q: ℕ × ℕ × ℕ → ℕ → ℂ}
    (F: Frames hp t par) {ρ₀ τ₀: ℂ} (hρ₀: ρ₀ ≠ 0)
    (hQ: ∀ f ∈ templateFaces,∀ i,tmem i f → Q f i = ρ₀ * F.X f (Pc i) + τ₀)
    {f g: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) (hg: g ∈ templateFaces)
    (hfg: ∃ i,tmem i f ∧ ¬ tmem i g) {y: ℂ} (h1: F.InTile f y) (h2: F.InTile g y) :
    OverlapC Q := by
  refine ⟨f,hf,g,hg,hfg,ρ₀ * y + τ₀,?_,?_⟩
  · obtain ⟨a,b,c⟩ := tmem_corners f
    rw [hQ f hf _ a,hQ f hf _ b,hQ f hf _ c,insideTri_motion hρ₀]; exact h1
  · obtain ⟨a,b,c⟩ := tmem_corners g
    rw [hQ g hg _ a,hQ g hg _ b,hQ g hg _ c,insideTri_motion hρ₀]; exact h2
theorem core_overlap_pos (hp: HParams) {t: ℝ} (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    {par: ℕ → ℕ} (hpar: IsRimForest par) {Q: ℕ × ℕ × ℕ → ℕ → ℂ} (hL: Layout hp t par Q)
    (hpos: ∀ f ∈ templateFaces,0 < tileOrient Q f)
    (hwit: (∃ x,tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par): OverlapC Q := by
  obtain ⟨F,ρ₀,τ₀,hρ₀,hQ⟩ := hL.frames ht0 ht hpar hpos
  rcases hwit with ⟨x,hx,hq⟩ | hw
  · obtain ⟨y,h1,h2⟩ := F.edge_overlap ht0 ht hpar hx hq
    have hxy: tIntEdgeB x (par x) = true := tIntEdgeB_of_interior hx.1 (hpar.1 x hx).1
    have E := edgeFacts_of_int hxy
    refine overlapC_of_frames F hρ₀ hQ E.memL E.memR ⟨succIn (par x) (leftFace x (par x)),
      tmem_succIn _ _,?_⟩ h1 h2
    rw [← tmemB_iff]; simp [E.thirdL]
  · obtain ⟨y,h1,h2⟩ := F.hub_overlap ht0 ht hpar hw
    exact overlapC_of_frames F hρ₀ hQ (by decide +kernel) (by decide +kernel)
      ⟨0,by simp [tmem],by simp [tmem]⟩ h1 h2
theorem core_overlap (hp: HParams) {t: ℝ} (ht0: 0 < t) (ht: t ≤ (1 / 2) ^ 65536)
    {par: ℕ → ℕ} (hpar: IsRimForest par) {Q: ℕ × ℕ × ℕ → ℕ → ℂ} (hL: Layout hp t par Q)
    (hwit: (∃ x,tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par): OverlapC Q := by
  rcases hL.orient_cases ht0.le hpar with h | h | h
  · exact h
  · exact core_overlap_pos hp ht0 ht hpar hL h hwit
  · apply OverlapC.of_conj
    apply core_overlap_pos hp ht0 ht hpar hL.conj _ hwit
    intro f hf
    have := h f hf
    unfold tileOrient at this ⊢
    rw [← map_sub,← map_sub,cdet_conj]
    linarith
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
theorem cell_rows: ∀ k < 4,∀ i < 71,solidRow (cellIndex k i) = cellRow k (templateRow i) := by
  decide +kernel
end Analysis
end FlatDurer
namespace FlatDurer
namespace Analysis
open Complex
def cellHP (k: ℕ): HParams :=
  match k with
  | 0 => ⟨0,0,0,-1,Or.inr rfl,by norm_num⟩
  | 1 => ⟨1,-1,-1,-1,Or.inr rfl,by norm_num⟩
  | _ => ⟨0,0,1,1,Or.inl rfl,by norm_num⟩
theorem solidPoint_apply (s: ℝ) (n: ℕ) :
    solidPoint s n 0 = ((solidRow n).1: ℝ) / 2 ^ 168 ∧
    solidPoint s n 1 = ((solidRow n).2.1: ℝ) / 2 ^ 168 ∧
    solidPoint s n 2 = s * (((solidRow n).2.2: ℝ) / 2 ^ 312) := by
  simp only [solidPoint,squeeze,rowPoint,e₃]
  refine ⟨?_,?_,?_⟩ <;> simp [EuclideanSpace.inner_single_left] <;> ring
theorem cell_coords {k: ℕ} (hk: k < 4) (s: ℝ) {i: ℕ} (hi: i < 71) :
    ((k = 0 ∨ k = 1 ∨ k = 2) ∨ k = 3) ∧
    (k = 0 → solidPoint s (cellIndex k i) 0 = (Pc i).re ∧ solidPoint s (cellIndex k i) 1 = (Pc i).im) ∧
    (k = 1 → solidPoint s (cellIndex k i) 0 = 1 - (Pc i).im ∧
      solidPoint s (cellIndex k i) 1 = 1 - (Pc i).re) ∧
    (k = 2 → solidPoint s (cellIndex k i) 0 = 1 - (Pc i).re ∧
      solidPoint s (cellIndex k i) 1 = (Pc i).im) ∧
    (k = 3 → solidPoint s (cellIndex k i) 0 = (Pc i).im ∧
      solidPoint s (cellIndex k i) 1 = 1 - (Pc i).re) ∧
    solidPoint s (cellIndex k i) 2 = s * (cellHP k).H i := by
  obtain ⟨h0,h1,h2⟩ := solidPoint_apply s (cellIndex k i)
  rw [cell_rows k hk i hi] at h0 h1 h2
  rw [h0,h1,h2,Pc_re,Pc_im]
  have n168: ((0x1000000000000000000000000000000000000000000: ℤ): ℝ) = 2 ^ 168 := by norm_num
  have m144: ((0x1000000000000000000000000000000000000: ℤ): ℝ) = 2 ^ 144 := by norm_num
  interval_cases k <;>
    simp only [cellRow,cellHP,HParams.H,tP,tZ,cH,Int.cast_sub,Int.cast_mul,Int.cast_neg,
      show (312:ℕ) = 156+156 by decide,show (296:ℕ) = 148+148 by decide,pow_add,n168,m144,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] <;>
    norm_num <;> ring_nf <;> simp
theorem cell_dist_sq {k: ℕ} (hk: k < 4) (s: ℝ) {i j: ℕ} (hi: i < 71) (hj: j < 71) :
    dist (solidPoint s (cellIndex k i)) (solidPoint s (cellIndex k j)) ^ 2 =
      normSq (Pc i - Pc j) + s ^ 2 * ((cellHP k).H i - (cellHP k).H j) ^ 2 := by
  obtain ⟨hk',ci0,ci1,ci2,ci3,ciz⟩ := cell_coords hk s hi
  obtain ⟨-,cj0,cj1,cj2,cj3,cjz⟩ := cell_coords hk s hj
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  rw [ciz,cjz,normSq_apply,sub_re,sub_im]
  rcases hk' with (rfl | rfl | rfl) | rfl
  · rw [(ci0 rfl).1,(ci0 rfl).2,(cj0 rfl).1,(cj0 rfl).2]; ring
  · rw [(ci1 rfl).1,(ci1 rfl).2,(cj1 rfl).1,(cj1 rfl).2]; ring
  · rw [(ci2 rfl).1,(ci2 rfl).2,(cj2 rfl).1,(cj2 rfl).2]; ring
  · rw [(ci3 rfl).1,(ci3 rfl).2,(cj3 rfl).1,(cj3 rfl).2]; ring
theorem cell_point_inj {k: ℕ} (hk: k < 4) (s: ℝ) {i j: ℕ} (hi: i < 71) (hj: j < 71)
    (h: solidPoint s (cellIndex k i) = solidPoint s (cellIndex k j)): i = j := by
  obtain ⟨hk',ci0,ci1,ci2,ci3,-⟩ := cell_coords hk s hi
  obtain ⟨-,cj0,cj1,cj2,cj3,-⟩ := cell_coords hk s hj
  have h0 := congrArg (fun q: E3 => q 0) h
  have h1 := congrArg (fun q: E3 => q 1) h
  simp only at h0 h1
  apply Pc_inj hi hj
  apply Complex.ext
  · rcases hk' with (rfl | rfl | rfl) | rfl
    · rw [(ci0 rfl).1,(cj0 rfl).1] at h0; exact h0
    · rw [(ci1 rfl).2,(cj1 rfl).2] at h1; linarith
    · rw [(ci2 rfl).1,(cj2 rfl).1] at h0; linarith
    · rw [(ci3 rfl).2,(cj3 rfl).2] at h1; linarith
  · rcases hk' with (rfl | rfl | rfl) | rfl
    · rw [(ci0 rfl).2,(cj0 rfl).2] at h1; exact h1
    · rw [(ci1 rfl).1,(cj1 rfl).1] at h0; linarith
    · rw [(ci2 rfl).2,(cj2 rfl).2] at h1; exact h1
    · rw [(ci3 rfl).1,(cj3 rfl).1] at h0; exact h0
theorem tmem_of_dedge {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) {u v: ℕ}
    (h: hasDEdge f u v = true) {i: ℕ} (hi: tmem i f): i = u ∨ i = v ∨ i = succIn v f :=
  (face_rot_iff hf h (fun a b c => i = a ∨ i = b ∨ i = c) (fun a b c => by tauto)).mp hi
end Analysis
open Analysis in
theorem ana_cell_overlap_of_forest (k: ℕ) (hk: k < 4) {s: ℝ} (hs0: 0 < s)
    (hs: s ≤ (1 / 2: ℝ) ^ 32768) (φ: Finset E3 → E3 → E2)
    (hdev: IsDevelopment (cellFaces k s) φ) (par: ℕ → ℕ) (hpar: IsRimForest par)
    (hhinge: ∀ u v,tIntEdgeB u v = true → ¬ IsParentEdge par u v → HingedCellEdge k s φ u v)
    (hwit: (∃ x,tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) :
    Overlaps (cellFaces k s) φ := by
  classical
  set t := s ^ 2 with htdef
  have ht0: 0 < t := by positivity
  have ht: t ≤ (1 / 2) ^ 65536 := by
    rw [htdef,show (65536: ℕ) = 32768 * 2 by norm_num,pow_mul]
    exact pow_le_pow_left₀ hs0.le hs 2
  set p: ℕ → E3 := fun i => solidPoint s (cellIndex k i) with hpdef
  let Q: ℕ × ℕ × ℕ → ℕ → ℂ := fun f i => toC (φ (cellFaceSet k s f) (p i))
  have hmemF: ∀ f ∈ templateFaces,cellFaceSet k s f ∈ cellFaces k s := by
    intro f hf; simp only [cellFaces,List.mem_toFinset,List.mem_map]; exact ⟨f,hf,rfl⟩
  have hpT: ∀ f: ℕ × ℕ × ℕ,∀ i,tmem i f → p i ∈ cellFaceSet k s f := by
    intro f i hi; rcases hi with rfl | rfl | rfl <;> simp [cellFaceSet,p]
  have hTp: ∀ f: ℕ × ℕ × ℕ,∀ q ∈ cellFaceSet k s f,∃ i,tmem i f ∧ q = p i := by
    intro f q hq
    simp only [cellFaceSet,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with h | h | h
    · exact ⟨f.1,Or.inl rfl,h⟩
    · exact ⟨f.2.1,Or.inr (Or.inl rfl),h⟩
    · exact ⟨f.2.2,Or.inr (Or.inr rfl),h⟩
  have pinj: ∀ i j,i < 71 → j < 71 → p i = p j → i = j :=
    fun i j hi hj h => cell_point_inj hk s hi hj h
  have hL: Layout (cellHP k) t par Q := by
    constructor
    · intro f hf i j hi hj
      have hd := hdev _ (hmemF f hf) _ (hpT f i hi) _ (hpT f j hj)
      show Complex.normSq (toC _ - toC _) = _
      rw [← Complex.sq_norm,← dist_eq_norm_toC,hd,
        cell_dist_sq hk s (corner_lt hf hi) (corner_lt hf hj)]
    · intro u v he hnp
      have E := edgeFacts_of_int he
      have hthird: ¬ tmem (succIn v (leftFace u v)) (leftFace v u) := by
        rw [← tmemB_iff]; simp [E.thirdL]
      have hne: leftFace u v ≠ leftFace v u := by
        intro h; apply hthird; rw [← h]; exact tmem_succIn _ _
      obtain ⟨tuL,tvL⟩ := tmem_of_hasDEdge E.dL
      obtain ⟨tvR,tuR⟩ := tmem_of_hasDEdge E.dR
      obtain ⟨p0,q0,hpq,hp0L,hq0L,hp0R,hq0R,e1,e2⟩ :=
        hhinge u v he hnp _ E.memL _ E.memR hne tuL tvL tuR tvR
      have key: ∀ q,q ∈ cellFaceSet k s (leftFace u v) → q ∈ cellFaceSet k s (leftFace v u) →
          q = p u ∨ q = p v := by
        intro q hqL hqR
        obtain ⟨i,hiL,rfl⟩ := hTp _ q hqL
        obtain ⟨j,hjR,hij⟩ := hTp _ _ hqR
        have := pinj i j (corner_lt E.memL hiL) (corner_lt E.memR hjR) hij
        subst this
        rcases tmem_of_dedge E.memL E.dL hiL with h | h | h
        · left; rw [h]
        · right; rw [h]
        · exact absurd (h ▸ hjR) hthird
      rcases key p0 hp0L hp0R with h1 | h1 <;> rcases key q0 hq0L hq0R with h2 | h2
      · exact absurd (h1.trans h2.symm) hpq
      · subst h1 h2; exact ⟨congrArg toC e1,congrArg toC e2⟩
      · subst h1 h2; exact ⟨congrArg toC e2,congrArg toC e1⟩
      · exact absurd (h1.trans h2.symm) hpq
  obtain ⟨f,hf,g,hg,⟨i,hif,hig⟩,y,h1,h2⟩ := core_overlap (cellHP k) ht0 ht hpar hL hwit
  refine ⟨_,hmemF f hf,_,hmemF g hg,?_,ofC y,?_,?_⟩
  · intro h
    have := hpT f i hif
    rw [h] at this
    obtain ⟨j,hjg,hj⟩ := hTp g _ this
    have := pinj i j (corner_lt hf hif) (corner_lt hg hjg) hj
    subst this; exact hig hjg
  · simp only [tile,cellFaceSet,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,
      Set.image_singleton]
    apply interior_of_insideTri
    rw [toC_ofC]; exact h1
  · simp only [tile,cellFaceSet,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,
      Set.image_singleton]
    apply interior_of_insideTri
    rw [toC_ofC]; exact h2
end FlatDurer
namespace FlatDurer
namespace Final
open Reduction
theorem hingedCellEdge_symm' {k: ℕ} {s: ℝ} {φ: Finset E3 → E3 → E2} {u v: ℕ}
    (h: HingedCellEdge k s φ v u): HingedCellEdge k s φ u v :=
  fun f hf g hg hfg hu hv hu' hv' => h f hf g hg hfg hv hu hv' hu'
theorem cell_overlaps' (witness: ∀ par: ℕ → ℕ,IsRimForest par → (∃ x,tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) {k: ℕ} (hk: k < 4) {s: ℝ} (hs0: 0 < s) (hs: s ≤ (1 / 2: ℝ) ^ 32768)
    (φ: Finset E3 → E3 → E2) (hdev: IsDevelopment (cellFaces k s) φ)
    (hcon: IsConnected (cellFaces k s) φ): Overlaps (cellFaces k s) φ := by
  obtain ⟨par,hpar,hcut⟩ :=
    forest_rimForest_of_connected _ (red_facesConnected_of_isConnected k hk hs0 φ hcon)
  refine ana_cell_overlap_of_forest k hk hs0 hs φ hdev par hpar ?_ (witness par hpar)
  intro u v huv hnp
  rcases hcut u v huv hnp with h | h
  · exact h
  · exact hingedCellEdge_symm' h
theorem noNet (witness: ∀ par: ℕ → ℕ,IsRimForest par → (∃ x,tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) {s: ℝ} (hs0: 0 < s) (hs: s ≤ (1 / 2: ℝ) ^ 32768) :
    ∀ φ,¬ IsNet (allFaces s) φ := by
  intro φ ⟨hdev,hcon,hno⟩
  obtain ⟨k,hk,hck⟩ := red_exists_connected_cell hs0 φ hcon
  have hsub: ∀ T ∈ cellFaces k s,T ∈ allFaces s := fun T hT => cell_subset_all hk hT
  obtain ⟨T,hT,T',hT',hne,hI⟩ :=
    cell_overlaps' witness hk hs0 hs φ (fun T hT => hdev T (hsub T hT)) hck
  exact hno ⟨T,hsub T hT,T',hsub T' hT',hne,hI⟩
end Final
end FlatDurer
namespace FlatDurer
open Classical Set AffineMap
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture (HasNonOverlappingEdgeUnfolding)
abbrev Fac := OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture.faces
abbrev hull (S: Finset E3) := convexHull ℝ (S: Set E3)
variable {S T U: Finset E3}
theorem dimLo (T: Finset E3) (ht: (hull T).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (hull T)) < T.card := by
  have hp: 0 < T.card := by
    by_contra! h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at ht
    simp [hull] at ht
  have h := finrank_vectorSpan_image_finset_le ℝ id T (Nat.sub_add_cancel hp).symm
  rw [Finset.image_id] at h
  rw [hull,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
  omega
theorem sectionEq (h: T ⊆ S) {n: E3} {c: ℝ}
    (e: ∀ x ∈ T,inner ℝ n x = c) (l: ∀ x ∈ S,x ∉ T → inner ℝ n x < c) :
    hull T = {x ∈ hull S | inner ℝ n x = c} := by
  ext x
  exact ⟨fun hx => ⟨convexHull_mono (show (T: Set E3) ⊆ S from h) hx,
    inner_eq_of_mem_convexHull e hx⟩,fun hx =>
    mem_convexHull_of_filter_subset (isFace_le e l)
      (fun p hp he => Classical.byContradiction fun hn => (l p hp hn).ne he) hx.1 hx.2.ge⟩
theorem inHull (t: IsFace S T) {p: E3} (hp: p ∈ S): p ∈ hull T ↔ p ∈ T := by
  obtain ⟨h,_,n,c,e,l⟩ := t
  exact ⟨fun hx => Classical.byContradiction fun hn => (l p hp hn).ne (inner_eq_of_mem_convexHull e hx),
    fun hm => subset_convexHull ℝ _ hm⟩
theorem facOf (hs: IsTriangulatedPolytope S) (t: IsFace S T): hull T ∈ Fac (hull S) 2 := by
  obtain ⟨h,k,n,c,e,l⟩ := t
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := Finset.card_eq_three.mp k
  have ha: a ∈ S := h (by simp)
  have hb: b ∈ S := h (by simp)
  have hd: d ∈ S := h (by simp)
  have hai := subset_convexHull ℝ (S: Set E3) ha
  have hbi := subset_convexHull ℝ (S: Set E3) hb
  have hdi := subset_convexHull ℝ (S: Set E3) hd
  have hnc: ¬ Collinear ℝ ({a,b,d}: Set E3) := by
    intro hcol
    rcases hcol.wbtw_or_wbtw_or_wbtw with q|q|q
    · exact ((mem_extremePoints_iff_forall_segment.mp (hs.1 b hb)).2 a hai d hdi
        (mem_segment_iff_wbtw.mpr q)).elim hab hbd.symm
    · exact ((mem_extremePoints_iff_forall_segment.mp (hs.1 d hd)).2 b hbi a hai
        (mem_segment_iff_wbtw.mpr q)).elim hbd had
    · exact ((mem_extremePoints_iff_forall_segment.mp (hs.1 a ha)).2 d hdi b hbi
        (mem_segment_iff_wbtw.mpr q)).elim had.symm hab.symm
  refine ⟨?_,⟨a,subset_convexHull ℝ _ (by simp)⟩,?_⟩
  · intro _
    refine ⟨InnerProductSpace.toDual ℝ E3 n,?_⟩
    rw [sectionEq h e l]
    ext x
    refine ⟨fun hx => ⟨hx.1,fun y hy => ?_⟩,fun hx => ⟨hx.1,?_⟩⟩
    · change inner ℝ n y ≤ inner ℝ n x
      rw [hx.2]
      exact inner_le_of_mem_convexHull (isFace_le e l) hy
    · exact le_antisymm (inner_le_of_mem_convexHull (isFace_le e l) hx.1)
        ((e a (by simp)).symm.le.trans (hx.2 a hai))
  · have hi := (affineIndependent_iff_not_collinear_set.mpr hnc).finrank_vectorSpan
      (n := 2) (by simp)
    rw [hull,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
    have ev: Set.range ![a,b,d] = (↑({a,b,d}: Finset E3): Set E3) := by
      ext x
      simp [eq_comm,or_left_comm,or_comm]
    rw [ev] at hi
    exact hi
theorem pickFace (hs: IsTriangulatedPolytope S) (F: Fac (hull S) 2) :
    ∃ T,IsFace S T ∧ (F: Set E3) = hull T := by
  obtain ⟨F,hf,hne,hd⟩ := F
  obtain ⟨f,rfl⟩ := hf hne
  obtain ⟨p,hp,hm⟩ := hne
  obtain ⟨n,rfl⟩ := (InnerProductSpace.toDual ℝ E3).surjective f
  let c := inner ℝ n p
  let T := S.filter (fun x => inner ℝ n x = c)
  have sub: T ⊆ S := Finset.filter_subset (fun x => inner ℝ n x = c) S
  have e: ∀ x ∈ T,inner ℝ n x = c := fun x hx => (Finset.mem_filter.mp hx).2
  have l: ∀ x ∈ S,x ∉ T → inner ℝ n x < c := fun x hx h =>
    lt_of_le_of_ne (hm x (subset_convexHull ℝ _ hx)) (fun he => h (Finset.mem_filter.mpr ⟨hx,he⟩))
  have eq: {x ∈ hull S | ∀ y ∈ hull S,InnerProductSpace.toDual ℝ E3 n y ≤
       InnerProductSpace.toDual ℝ E3 n x} = hull T := by
    rw [sectionEq sub e l]
    ext x
    exact ⟨fun h => ⟨h.1,le_antisymm (hm x h.1) (h.2 p hp)⟩,
      fun h => ⟨h.1,fun y hy => le_trans (hm y hy) h.2.ge⟩⟩
  change ∃ U,IsFace S U ∧ _ = hull U
  refine ⟨T,⟨sub,?_,n,c,e,l⟩,eq⟩
  have hn: (hull T).Nonempty := ⟨p,eq ▸ (show p ∈ {x ∈ hull S | ∀ y ∈ hull S,
    InnerProductSpace.toDual ℝ E3 n y ≤ InnerProductSpace.toDual ℝ E3 n x} from ⟨hp,hm⟩)⟩
  have hd' : Module.finrank ℝ (vectorSpan ℝ (hull T)) = 2 := by rw [← eq]; exact hd
  have lo := dimLo T hn
  have lt: T.card < S.card := by
    by_contra! h
    rw [Finset.eq_of_subset_of_card_le sub h,hull,← direction_affineSpan,
      (Convex.interior_nonempty_iff_affineSpan_eq_top (convex_convexHull ℝ (S: Set E3))).mp hs.2.1,
      AffineSubspace.direction_top,finrank_top] at hd'
    simp [E3] at hd'
  have hpos: 0 < (T.card: ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  let z := ∑ x ∈ T,(T.card: ℝ)⁻¹ • x
  have hz: z ∈ hull T := by
    apply Finset.mem_convexHull'.mpr
    exact ⟨fun _ => (T.card: ℝ)⁻¹,fun _ _ => by positivity,
      by simp [hpos.ne'],rfl⟩
  obtain ⟨U,⟨_,hu,m,d,eu,lu⟩,hz'⟩ := hs.2.2 z (face_hull_frontier sub lt
    (Finset.card_pos.mp (by omega)) e l hz)
  have he := inner_eq_of_mem_convexHull eu hz'
  have H: ∑ x ∈ T,inner ℝ m x = ∑ _ ∈ T,d := by
    change inner ℝ m z = d at he
    simp only [z,inner_sum,inner_smul_right,← Finset.mul_sum] at he
    rw [Finset.sum_const,nsmul_eq_mul,← he,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
  have hTU: T ⊆ U := by
    intro x hx
    have E := (Finset.sum_eq_sum_iff_of_le (fun y hy => isFace_le eu lu y (sub hy))).mp H x hx
    exact Classical.byContradiction fun h => (lu x (sub hx) h).ne E
  have := Finset.card_le_card hTU
  omega
theorem joinEdge {φ: Set E3 → E3 → E2} (t: IsFace S T) (u: IsFace S U)
    (dim: hull T ∩ hull U ∈ Fac (hull S) 1)
    (gl: ∀ p ∈ hull T ∩ hull U,φ (hull T) p = φ (hull U) p) :
    Hinged (fun A => φ (hull A)) T U := by
  have eq: hull T ∩ hull U = hull (T ∩ U) := by
    obtain ⟨_,_,n,c,e,l⟩ := u
    ext x
    constructor
    · intro hx
      exact mem_convexHull_of_filter_subset (fun p hp => isFace_le e l p (t.1 hp))
        (fun p hp he => Finset.mem_inter.mpr ⟨hp,Classical.byContradiction fun hn => (l p (t.1 hp) hn).ne he⟩)
        hx.1 (inner_eq_of_mem_convexHull e hx.2).ge
    · exact fun h => ⟨convexHull_mono (show (↑(T ∩ U): Set E3) ⊆ T from Finset.inter_subset_left) h,
        convexHull_mono (show (↑(T ∩ U): Set E3) ⊆ U from Finset.inter_subset_right) h⟩
  rw [eq] at dim
  have h := dimLo _ dim.2.1
  rw [dim.2.2] at h
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp h
  exact ⟨p,q,hne,(Finset.mem_inter.mp hp).1,(Finset.mem_inter.mp hq).1,
    (Finset.mem_inter.mp hp).2,(Finset.mem_inter.mp hq).2,
    gl p (eq.symm ▸ subset_convexHull ℝ (↑(T ∩ U): Set E3) hp),
    gl q (eq.symm ▸ subset_convexHull ℝ (↑(T ∩ U): Set E3) hq)⟩
theorem interiorMap {F: Set E3} (hc: Convex ℝ F)
    {f: E3 → E2} (h: ∀ x ∈ F,∀ y ∈ F,dist (f x) (f y) = dist x y) :
    interior (f '' F) ⊆ f '' intrinsicInterior ℝ F ∧ Convex ℝ (f '' F) := by
  have map: ∀ x ∈ F,∀ y ∈ F,∀ t ∈ Icc (0:ℝ) 1,
      f (lineMap x y t) = lineMap (f x) (f y) t := by
    intro x hx y hy t ht
    have ht' := hc.lineMap_mem hx hy ht
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · rw [h _ hx _ ht',h _ hx _ hy,dist_left_lineMap,Real.norm_of_nonneg ht.1]
    · rw [h _ ht' _ hy,h _ hx _ hy,dist_lineMap_right,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  constructor
  · intro p hp
    have hn: F.Nonempty := Set.image_nonempty.mp ⟨p,interior_subset hp⟩
    obtain ⟨x,hx⟩ := hn.intrinsicInterior hc
    have hx' := intrinsicInterior_subset hx
    have hc' : Continuous (lineMap (f x) p: ℝ → E2) := by
      simp only [coe_lineMap]; fun_prop
    have he: ∀ᶠ t in nhdsWithin (1:ℝ) (Ioi 1),lineMap (f x) p t ∈ f '' F :=
      (hc'.continuousWithinAt) (by rw [lineMap_apply_one];exact mem_interior_iff_mem_nhds.mp hp)
    obtain ⟨t,ht,y,hy,hy'⟩ := (eventually_mem_nhdsWithin.and he).exists
    have ht1: 1 < t := ht
    have ht2: t⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨by positivity,inv_lt_one_of_one_lt₀ ht1⟩
    refine ⟨lineMap x y t⁻¹,?_,?_⟩
    · obtain ⟨a,ha,rfl⟩ := mem_intrinsicInterior.mp hx
      let b: affineSpan ℝ F := ⟨y,subset_affineSpan ℝ F hy⟩
      have: Nonempty (affineSpan ℝ F) := ⟨a⟩
      let e := (AffineIsometryEquiv.constVSub ℝ a).symm
      let g := (affineSpan ℝ F).subtype.comp e.toAffineEquiv.toAffineMap
      let A: Set (affineSpan ℝ F) := Subtype.val ⁻¹' F
      have hi: e.symm a ∈ interior (g ⁻¹' F) := by
        change e.symm a ∈ interior (e.toHomeomorph ⁻¹' A)
        rw [← e.toHomeomorph.preimage_interior]
        change e (e.symm a) ∈ interior A
        rw [e.apply_symm_apply]; exact ha
      have hb: e.symm b ∈ g ⁻¹' F := by
        change (e (e.symm b)).val ∈ F
        rw [e.apply_symm_apply]; exact hy
      have hu := (hc.affine_preimage g).openSegment_interior_self_subset_interior hi hb
        (lineMap_mem_openSegment ℝ _ _ ht2)
      let v := lineMap (e.symm a) (e.symm b) t⁻¹
      refine ⟨e v,?_,?_⟩
      · change v ∈ e.toHomeomorph ⁻¹' interior A
        rw [e.toHomeomorph.preimage_interior];exact hu
      · change g (lineMap (e.symm a) (e.symm b) t⁻¹) = _
        rw [g.apply_lineMap]
        change lineMap (e (e.symm a)).val (e (e.symm b)).val t⁻¹ = _
        rw [e.apply_symm_apply,e.apply_symm_apply]
    · rw [map x hx' y hy _ (Ioo_subset_Icc_self ht2),hy',lineMap_lineMap_right,
        inv_mul_cancel₀ (by linarith: t ≠ 0),lineMap_apply_one]
  · apply convex_iff_segment_subset.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,hc.lineMap_mem hx hy ht,map x hx y hy t ht⟩
theorem netOf (hs: IsTriangulatedPolytope S) (H: HasNonOverlappingEdgeUnfolding (hull S)) :
    ∃ ψ,IsNet (faces S) ψ := by
  obtain ⟨E,φ,hE,tree,hi,hg,hd⟩ := H
  have mem: ∀ T,T ∈ faces S ↔ IsFace S T := fun T =>
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1,h⟩⟩
  have inj: ∀ {T U},IsFace S T → IsFace S U → hull T = hull U → T = U := by
    intro A B a b hab
    apply Finset.Subset.antisymm
    · intro x hx
      exact (inHull b (a.1 hx)).mp (hab ▸ (inHull a (a.1 hx)).mpr hx)
    · intro x hx
      exact (inHull a (b.1 hx)).mp (hab.symm ▸ (inHull b (b.1 hx)).mpr hx)
  let ψ := fun T => φ (hull T)
  refine ⟨ψ,?_,?_,?_⟩
  · intro A ha x hx y hy
    exact hi _ (facOf hs ((mem _).mp ha)) x (subset_convexHull ℝ _ hx) y (subset_convexHull ℝ _ hy)
  · intro A ha B hb
    have atA := (mem _).mp ha
    have atB := (mem _).mp hb
    choose g h1 h2 using pickFace hs
    let a: Fac (hull S) 2 := ⟨hull A,facOf hs atA⟩
    let b: Fac (hull S) 2 := ⟨hull B,facOf hs atB⟩
    have qa: A = g a := inj atA (h1 a) (h2 a)
    have qb: B = g b := inj atB (h1 b) (h2 b)
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (tree.connected a b)
    suffices Relation.ReflTransGen (fun X Y => X ∈ faces S ∧ Y ∈ faces S ∧ Hinged ψ X Y) (g a) (g b) by
      simpa only [← qa,← qb] using this
    refine Relation.ReflTransGen.lift g ?_ a b h
    intro X Y hxy
    have he: (X: Set E3) ∩ Y ∈ E := hxy.2.elim id (fun h => by rw [inter_comm];exact h)
    rw [h2 X,h2 Y] at he
    exact ⟨(mem _).mpr (h1 X),(mem _).mpr (h1 Y),joinEdge (φ := φ) (h1 X) (h1 Y) (hE he)
      (hg _ (facOf hs (h1 X)) _ (facOf hs (h1 Y)) he)⟩
  · have inc: ∀ T ∈ faces S,interior (tile ψ T) ⊆ ψ T '' intrinsicInterior ℝ (hull T) := by
      intro A ha
      have q := interiorMap (convex_convexHull ℝ (A: Set E3)) (hi _ (facOf hs ((mem _).mp ha)))
      exact (interior_mono (convexHull_min (Set.image_mono (subset_convexHull ℝ _)) q.2)).trans q.1
    rintro ⟨A,ha,B,hb,hne,p,hp,hq⟩
    have a := (mem _).mp ha
    have b := (mem _).mp hb
    exact Set.disjoint_left.mp (hd _ (facOf hs a) _ (facOf hs b) (mt (inj a b) hne))
      (inc A ha hp) (inc B hb hq)
end FlatDurer

theorem FlatDurer.refute_of_no_net {S: Finset E3}
    (hs: FlatDurer.IsTriangulatedPolytope S)
    (hn: ∀ ψ,¬ FlatDurer.IsNet (FlatDurer.faces S) ψ) :
    ¬ (type_of% @OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture.main) := by
  intro h
  obtain ⟨ψ,hψ⟩ := FlatDurer.netOf hs (h S hs.2.1)
  exact hn ψ hψ
namespace FlatDurer

-- 将上游的等距面展开转成三角形展开后，只剩对所有割边森林的有限断言。
theorem refute_of_certificate
    (witness: ∀ par: ℕ → ℕ,IsRimForest par →
      (∃ x,tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) :
    ¬ (type_of% @OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture.main) := by
  have hs: 0 < (1 / 2: ℝ) ^ 32768 := by positivity
  apply refute_of_no_net (geom_squeezed_isTriangulatedPolytope hs)
  rw [geom_faces_squeezed hs]
  exact Final.noNet witness hs le_rfl
end FlatDurer
namespace FlatDurer.Cert
open FlatDurer
def Anc (par: ℕ → ℕ) (x z: ℕ): Prop := ∃ n,(pstep par)^[n] z = x
theorem anc_self (par: ℕ → ℕ) (z: ℕ): Anc par z z := ⟨0,rfl⟩
theorem anc_step_iff (par: ℕ → ℕ) (x z: ℕ): Anc par x z ↔ x = z ∨ Anc par x (pstep par z) := by
  constructor
  · rintro ⟨n,hn⟩
    cases n with
    | zero => left; exact hn.symm
    | succ n => right; exact ⟨n,by rw [Function.iterate_succ_apply] at hn; exact hn⟩
  · rintro (rfl | ⟨n,hn⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨n + 1,by rw [Function.iterate_succ_apply]; exact hn⟩
theorem pstep_rim {par: ℕ → ℕ} {z: ℕ} (h: z < 3): pstep par z = z := by simp [pstep,h]
theorem pstep_int {par: ℕ → ℕ} {z: ℕ} (h: 3 ≤ z): pstep par z = par z := by
  unfold pstep
  split
  · omega
  · rfl
theorem iterate_rim {par: ℕ → ℕ} {z: ℕ} (h: z < 3) (n: ℕ): (pstep par)^[n] z = z :=
  Function.iterate_fixed (pstep_rim h) n
theorem anc_rim_iff {par: ℕ → ℕ} {x z: ℕ} (h: z < 3): Anc par x z ↔ x = z :=
  ⟨fun ⟨n,hn⟩ => by rw [iterate_rim h] at hn; exact hn.symm,fun e => e ▸ anc_self _ _⟩
theorem anc_par_iff {par: ℕ → ℕ} {x z: ℕ} (h: 3 ≤ z): Anc par x z ↔ x = z ∨ Anc par x (par z) := by
  rw [anc_step_iff,pstep_int h]
section forest
variable {par: ℕ → ℕ} (hpar: IsRimForest par)
include hpar
theorem par_lt {w: ℕ} (hw: tInterior w): par w < 71 := (hpar.1 w hw).2
theorem pstep_lt {w: ℕ} (hw: w < 71): pstep par w < 71 := by
  by_cases h: w < 3
  · rw [pstep_rim h]; exact hw
  · rw [pstep_int (by omega)]; exact par_lt hpar ⟨by omega,hw⟩
theorem iterate_lt {w: ℕ} (hw: w < 71) (n: ℕ): (pstep par)^[n] w < 71 := by
  induction n generalizing w with
  | zero => exact hw
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (pstep_lt hpar hw)
theorem ht_iter (ht: ℕ → ℕ) (hht: ∀ v,tInterior v → ht (par v) < ht v) :
    ∀ n w,w < 71 → 3 ≤ (pstep par)^[n + 1] w → ht ((pstep par)^[n + 1] w) < ht w := by
  intro n
  induction n with
  | zero =>
    intro w hw h3
    simp only [zero_add,Function.iterate_one] at h3 ⊢
    by_cases hr: w < 3
    · rw [pstep_rim hr] at h3; omega
    · rw [pstep_int (by omega)] at h3 ⊢
      exact hht w ⟨by omega,hw⟩
  | succ n ih =>
    intro w hw h3
    rw [Function.iterate_succ_apply] at h3 ⊢
    by_cases hr: w < 3
    · rw [pstep_rim hr,iterate_rim hr] at h3; omega
    · rw [pstep_int (by omega)] at h3 ⊢
      exact lt_trans (ih (par w) (par_lt hpar ⟨by omega,hw⟩) h3) (hht w ⟨by omega,hw⟩)
theorem not_anc_par {z: ℕ} (hz: tInterior z): ¬ Anc par z (par z) := by
  rintro ⟨n,hn⟩
  obtain ⟨ht,hht⟩ := hpar.2
  cases n with
  | zero => have := hht z hz; simp only [Function.iterate_zero,id] at hn; rw [hn] at this; omega
  | succ m =>
    have h1 := ht_iter hpar ht hht m (par z) (par_lt hpar hz) (by rw [hn]; exact hz.1)
    rw [hn] at h1
    have := hht z hz
    omega
theorem iterate_68 {w: ℕ} (hw: w < 71): (pstep par)^[68] w < 3 := by
  by_contra hc
  obtain ⟨ht,hht⟩ := hpar.2
  have hall: ∀ k,k ≤ 68 → 3 ≤ (pstep par)^[k] w := by
    intro k hk
    by_contra hk3
    have e: (pstep par)^[68] w = (pstep par)^[68 - k] ((pstep par)^[k] w) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [e,iterate_rim (by omega)] at hc
    exact hk3 (by omega)
  have hinj: Set.InjOn (fun k => (pstep par)^[k] w) (Finset.range 69: Set ℕ) := by
    intro k hk k' hk' heq
    simp only [Finset.coe_range,Set.mem_Iio] at hk hk'
    simp only at heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have e: (pstep par)^[k'] w = (pstep par)^[(k' - k - 1) + 1] ((pstep par)^[k] w) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h1 := ht_iter hpar ht hht (k' - k - 1) _ (iterate_lt hpar hw k)
        (by rw [← e]; exact hall k' (by omega))
      rw [← e,heq] at h1; omega
    · have e: (pstep par)^[k] w = (pstep par)^[(k - k' - 1) + 1] ((pstep par)^[k'] w) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h1 := ht_iter hpar ht hht (k - k' - 1) _ (iterate_lt hpar hw k')
        (by rw [← e]; exact hall k (by omega))
      rw [← e,heq] at h1; omega
  have hsub: (Finset.range 69).image (fun k => (pstep par)^[k] w) ⊆ Finset.Ico 3 71 := by
    intro v hv
    simp only [Finset.mem_image,Finset.mem_range] at hv
    obtain ⟨k,hk,rfl⟩ := hv
    simp only [Finset.mem_Ico]
    exact ⟨hall k (by omega),iterate_lt hpar hw k⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  simp at this
theorem ancB_iff {x z: ℕ} (hz: z < 71): ancB par x z = true ↔ Anc par x z := by
  unfold ancB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨n,_,hn⟩; exact ⟨n,by simpa using hn⟩
  · rintro ⟨n,hn⟩
    by_cases h: n < 72
    · exact ⟨n,List.mem_range.2 h,by simpa using hn⟩
    · refine ⟨68,List.mem_range.2 (by omega),?_⟩
      have e: (pstep par)^[n] z = (pstep par)^[n - 68] ((pstep par)^[68] z) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [e,iterate_rim (iterate_68 hpar hz)] at hn
      simpa using hn
theorem child_unique {r c₁ c₂ z: ℕ} (h₁: tInterior c₁) (h₂: tInterior c₂) (hp₁: par c₁ = r)
    (hp₂: par c₂ = r) (ha₁: Anc par c₁ z) (ha₂: Anc par c₂ z): c₁ = c₂ := by
  obtain ⟨n₁,hn₁⟩ := ha₁
  obtain ⟨n₂,hn₂⟩ := ha₂
  have key: ∀ {a b: ℕ} {m₁ m₂: ℕ},tInterior a → tInterior b → par a = r → par b = r →
      (pstep par)^[m₁] z = a → (pstep par)^[m₂] z = b → m₁ < m₂ → False := by
    intro a b m₁ m₂ ha hb hpa hpb e₁ e₂ hlt
    have e: (pstep par)^[m₂] z = (pstep par)^[m₂ - m₁ - 1] (pstep par ((pstep par)^[m₁] z)) := by
      rw [← Function.iterate_succ_apply,← Function.iterate_add_apply]; congr 1; omega
    rw [e₁,pstep_int ha.1,hpa,← hpb,e₂] at e
    exact not_anc_par hpar hb ⟨_,e.symm⟩
  rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
  · exact (key h₁ h₂ hp₁ hp₂ hn₁ hn₂ h).elim
  · subst h; rw [← hn₁,← hn₂]
  · exact (key h₂ h₁ hp₂ hp₁ hn₂ hn₁ h).elim
end forest
end FlatDurer.Cert
namespace FlatDurer.Cert
open FlatDurer
def kappaDen := FlatDurer.Analysis.kappaDen
def rowData := (List.range' 3 68).map fun i =>
 (i,(templateRow i).1,(templateRow i).2.1,(kappa i).num * (↑(kappaDen / (kappa i).den): ℤ))
end FlatDurer.Cert
namespace FlatDurer.Cert
open FlatDurer
theorem rowData_fst: rowData.map Prod.fst = List.range' 3 68 := by decide +kernel
theorem rowData_xy: rowData.all (fun e => e.2.1 == (templateRow e.1).1 &&
    e.2.2.1 == (templateRow e.1).2.1) = true := by decide +kernel
def kappaOK (e: ℕ × ℤ × ℤ × ℤ): Bool :=
  decide ((kappa e.1).num * (kappaDen: ℤ) = e.2.2.2 * ((kappa e.1).den: ℤ))
theorem rowData_kappa: rowData.all kappaOK = true := by
  apply List.all_eq_true.mpr
  intro e h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range'_1] at hi
  have d: (kappa i).den ∣ kappaDen := Analysis.den_dvd_kappaDen (by omega) (by omega)
  apply decide_eq_true
  change (kappa i).num * (kappaDen: ℤ) =
    (kappa i).num * (↑(kappaDen / (kappa i).den): ℤ) * ((kappa i).den: ℤ)
  rw [mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel d]
theorem kappaDen_pos: 0 < kappaDen := Analysis.kappaDen_pos
theorem kappa_of_kappaOK {e: ℕ × ℤ × ℤ × ℤ} (h: kappaOK e = true) :
    kappa e.1 = (e.2.2.2: ℚ) / (kappaDen: ℚ) := by
  have hK: (kappaDen: ℚ) ≠ 0 := Nat.cast_ne_zero.mpr kappaDen_pos.ne'
  have hd: ((kappa e.1).den: ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (kappa e.1).den_nz
  have h' : (kappa e.1).num * (kappaDen: ℤ) = e.2.2.2 * ((kappa e.1).den: ℤ) :=
    of_decide_eq_true h
  have h'' : ((kappa e.1).num: ℚ) * (kappaDen: ℚ) = (e.2.2.2: ℚ) * ((kappa e.1).den: ℚ) := by
    exact_mod_cast h'
  rw [eq_div_iff hK]
  calc kappa e.1 * (kappaDen: ℚ)
      = ((kappa e.1).num: ℚ) / ((kappa e.1).den: ℚ) * (kappaDen: ℚ) := by rw [Rat.num_div_den]
    _ = (e.2.2.2: ℚ) := by rw [div_mul_eq_mul_div,div_eq_iff hd]; exact h''
theorem rowData_spec {e: ℕ × ℤ × ℤ × ℤ} (he: e ∈ rowData) :
    3 ≤ e.1 ∧ e.1 < 71 ∧ e.2.1 = (templateRow e.1).1 ∧ e.2.2.1 = (templateRow e.1).2.1 ∧
      kappa e.1 = (e.2.2.2: ℚ) / (kappaDen: ℚ) := by
  have h1: e.1 ∈ List.range' 3 68 := by rw [← rowData_fst]; exact List.mem_map_of_mem he
  rw [List.mem_range'] at h1
  have h2 := List.all_eq_true.1 rowData_xy e he
  have h3 := kappa_of_kappaOK (List.all_eq_true.1 rowData_kappa e he)
  simp only [Bool.and_eq_true,beq_iff_eq] at h2
  exact ⟨by omega,by omega,h2.1,h2.2,h3⟩
end FlatDurer.Cert
namespace FlatDurer.Cert
open FlatDurer
theorem sum_map_filter {α: Type} (l: List α) (p: α → Bool) (f: α → ℚ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a = true then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h: p a = true <;> simp [h,ih]
theorem sum_map_div {α: Type} (l: List α) (b: α → ℤ) (S: ℚ) :
    (l.map fun a => (b a: ℚ) / S).sum = ((l.map b).sum: ℚ) / S := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_div]
theorem sum_comm' {α β: Type} (L: List α) (M: List β) (F: α → β → ℚ) :
    (L.map fun c => (M.map fun e => F c e).sum).sum = (M.map fun e => (L.map fun c => F c e).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]
theorem sum_unique {α: Type} [DecidableEq α] (L: List α) (hL: L.Nodup) (P: α → Bool) (a: ℚ)
    (hu: ∀ c₁ ∈ L,∀ c₂ ∈ L,P c₁ = true → P c₂ = true → c₁ = c₂) :
    (L.map fun c => if P c = true then a else 0).sum = if L.any P = true then a else 0 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2 (fun c₁ h₁ c₂ h₂ => hu c₁ (List.mem_cons_of_mem _ h₁) c₂ (List.mem_cons_of_mem _ h₂))
    simp only [List.map_cons,List.sum_cons,List.any_cons,ih']
    by_cases hc: P c = true
    · have: L.any P = false := by
        rw [Bool.eq_false_iff]
        intro hh
        obtain ⟨c',hc',hP⟩ := List.any_eq_true.1 hh
        have := hu c (List.mem_cons_self ..) c' (List.mem_cons_of_mem _ hc') hc hP
        exact hL.1 (this ▸ hc')
      simp [hc,this]
    · simp [hc]
theorem sum_interior (q: ℕ → Bool) (f: ℕ → ℚ) :
    (((List.range 71).filter fun z => decide (3 ≤ z) && q z).map f).sum =
      (rowData.map fun e => if q e.1 = true then f e.1 else 0).sum := by
  rw [sum_map_filter]
  have h: List.range 71 = [0,1,2] ++ List.range' 3 68 := by decide
  rw [h,List.map_append,List.sum_append,← rowData_fst,List.map_map]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have e: ∀ z,(decide (3 ≤ z) && q z) = true → q z = true := by
    intro z hz; simp only [Bool.and_eq_true] at hz; exact hz.2
  have hz: (rowData.map ((fun a => if (decide (3 ≤ a) && q a) = true then f a else 0) ∘ Prod.fst)) =
      rowData.map fun e => if q e.1 = true then f e.1 else 0 := by
    apply List.map_congr_left
    intro e he
    have h3 := (rowData_spec he).1
    simp only [Function.comp,h3,decide_true,Bool.true_and]
  rw [hz]
  simp
def tX (t: ℕ): ℤ := (templateRow t).1
def tY (t: ℕ): ℤ := (templateRow t).2.1
def eCoef (x y: ℕ) (e: ℕ × ℤ × ℤ × ℤ): ℤ :=
  e.2.2.2 * ((tX y - tX x) * (tX x - e.2.1) + (tY y - tY x) * (tY x - e.2.2.1))
def eBound (x y: ℕ) (ins outs: List ℕ) (e: ℕ × ℤ × ℤ × ℤ): ℤ :=
  if e.1 = x then 0 else if ins.contains e.1 = true then eCoef x y e
  else if outs.contains e.1 = true then 0 else max (eCoef x y e) 0
def edgeWorst (x y: ℕ) (ins outs: List ℕ): ℤ := (rowData.map (eBound x y ins outs)).sum
def scaleS: ℚ := (kappaDen: ℚ) * 2 ^ 336
theorem scaleS_pos: 0 < scaleS := by
  unfold scaleS; have := kappaDen_pos; positivity
theorem tP_eq (t: ℕ): tP t = ((tX t: ℚ) / 2 ^ 168,(tY t: ℚ) / 2 ^ 168) := rfl
theorem edge_term (x y: ℕ) {e: ℕ × ℤ × ℤ × ℤ} (he: e ∈ rowData) :
    kappa e.1 * dot2 (sub2 (tP y) (tP x)) (sub2 (tP x) (tP e.1)) = (eCoef x y e: ℚ) / scaleS := by
  obtain ⟨_,_,h1,h2,h3⟩ := rowData_spec he
  have hk: (kappaDen: ℚ) ≠ 0 := Nat.cast_ne_zero.mpr kappaDen_pos.ne'
  rw [h3,tP_eq,tP_eq,tP_eq]
  unfold eCoef scaleS dot2 sub2
  rw [h1,h2]
  unfold tX tY
  push_cast
  field_simp
  try rw [show (336:ℕ) = 168+168 by decide,pow_add]
  try ring
theorem edgeScore_eq (par: ℕ → ℕ) (x: ℕ): edgeScore par x =
    (rowData.map fun e => if ancB par x e.1 = true then
      kappa e.1 * dot2 (sub2 (tP (par x)) (tP x)) (sub2 (tP x) (tP e.1)) else 0).sum := by
  unfold edgeScore
  exact sum_interior (ancB par x) _
theorem edge_bound {par: ℕ → ℕ} (hpar: IsRimForest par) {x y: ℕ} {ins outs: List ℕ}
    (hy: par x = y) (hin: ∀ z ∈ ins,z ≠ x ∧ Anc par x z)
    (hout: ∀ z ∈ outs,¬ (z ≠ x ∧ Anc par x z)) :
    edgeScore par x ≤ (edgeWorst x y ins outs: ℚ) / scaleS := by
  rw [edgeScore_eq,hy,edgeWorst,← sum_map_div]
  apply List.sum_le_sum
  intro e he
  have hS := scaleS_pos
  have h71 := (rowData_spec he).2.1
  rw [edge_term x y he]
  unfold eBound
  by_cases h0: e.1 = x
  · rw [if_pos h0]
    have: (eCoef x y e: ℚ) = 0 := by
      unfold eCoef; rw [(rowData_spec he).2.2.1,(rowData_spec he).2.2.2.1,h0]; unfold tX tY; simp
    rw [this]; split_ifs <;> simp
  rw [if_neg h0]
  by_cases hi: ins.contains e.1 = true
  · rw [if_pos hi]
    have ha := (hin e.1 (by simpa using hi)).2
    rw [if_pos ((ancB_iff hpar h71).2 ha)]
  rw [if_neg hi]
  by_cases ho: outs.contains e.1 = true
  · rw [if_pos ho]
    have ha := hout e.1 (by simpa using ho)
    have: ancB par x e.1 ≠ true := fun h => ha ⟨h0,(ancB_iff hpar h71).1 h⟩
    rw [if_neg this]; simp
  rw [if_neg ho]
  push_cast
  rw [← max_div_div_right hS.le,zero_div]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
def children (par: ℕ → ℕ) (s: ℕ): List ℕ :=
  if s = 1 then hubArc.filter fun v => par v == hub && decide (3 ≤ v)
  else hubSpokes.filter fun v => !(hubArc.contains v) && par v == hub && decide (3 ≤ v)
def avia (par: ℕ → ℕ) (s z: ℕ): Bool := (children par s).any fun c => ancB par c z
theorem children_spec {par: ℕ → ℕ} {s c: ℕ} (h: c ∈ children par s) :
    par c = hub ∧ tInterior c := by
  unfold children at h
  have hl: ∀ v ∈ hubSpokes,v < 71 := by decide
  have hl' : ∀ v ∈ hubArc,v < 71 := by decide
  split_ifs at h
  · rw [List.mem_filter] at h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨h.2.1,h.2.2,hl' c h.1⟩
  · rw [List.mem_filter] at h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨h.2.1.2,h.2.2,hl c h.1⟩
theorem children_nodup (par: ℕ → ℕ) (s: ℕ): (children par s).Nodup := by
  unfold children
  have h1: hubArc.Nodup := by decide
  have h2: hubSpokes.Nodup := by decide
  split_ifs
  · exact h1.filter _
  · exact h2.filter _
def hubU: ℚ × ℚ := smul2 (-1) (sub2 (tP 14) (tP hub))
def hubV: ℚ × ℚ := sub2 (tP 4) (tP hub)
def Phi (t: ℕ) (D: ℚ × ℚ): ℚ := if t = 0 then det2 hubU D else det2 D hubV
theorem Phi_add (t: ℕ) (D E: ℚ × ℚ): Phi t (add2 D E) = Phi t D + Phi t E := by
  unfold Phi det2 add2; split_ifs <;> ring
theorem Phi_zero (t: ℕ): Phi t (0,0) = 0 := by unfold Phi det2; split_ifs <;> simp
theorem Phi_smul (t: ℕ) (c: ℚ) (D: ℚ × ℚ): Phi t (smul2 c D) = c * Phi t D := by
  unfold Phi det2 smul2; split_ifs <;> ring
theorem Phi_foldr (t: ℕ) (L: List (ℚ × ℚ)): Phi t (L.foldr add2 (0,0)) = (L.map (Phi t)).sum := by
  induction L with
  | nil => exact Phi_zero t
  | cons D L ih => rw [List.foldr_cons,Phi_add,ih]; rfl
theorem J2_add (D E: ℚ × ℚ): J2 (add2 D E) = add2 (J2 D) (J2 E) := by
  unfold J2 add2; ext <;> simp; ring
theorem J2_foldr (L: List (ℚ × ℚ)): J2 (L.foldr add2 (0,0)) = (L.map J2).foldr add2 (0,0) := by
  induction L with
  | nil => unfold J2; simp
  | cons D L ih => rw [List.foldr_cons,J2_add,ih]; rfl
def mom (z: ℕ): ℚ × ℚ := smul2 (kappa z) (sub2 (tP z) (tP hub))
theorem Phi_moment (par: ℕ → ℕ) (t v: ℕ): Phi t (subtreeMoment par v) =
    (rowData.map fun e => if ancB par v e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
  unfold subtreeMoment
  rw [J2_foldr,Phi_foldr,List.map_map,List.map_map]
  exact sum_interior (ancB par v) _
theorem Phi_children (hpar: IsRimForest par) (t s: ℕ) :
    Phi t (((children par s).map (subtreeMoment par)).foldr add2 (0,0)) =
      (rowData.map fun e => if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
  rw [Phi_foldr,List.map_map]
  have: (children par s).map (Phi t ∘ subtreeMoment par) = (children par s).map fun c =>
      (rowData.map fun e => if ancB par c e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
    apply List.map_congr_left; intro c _; exact Phi_moment par t c
  rw [this,sum_comm']
  congr 1
  apply List.map_congr_left
  intro e he
  have h71 := (rowData_spec he).2.1
  rw [sum_unique _ (children_nodup par s) (fun c => ancB par c e.1)]
  · rfl
  · intro c₁ h₁ c₂ h₂ a₁ a₂
    obtain ⟨p₁,i₁⟩ := children_spec h₁
    obtain ⟨p₂,i₂⟩ := children_spec h₂
    exact child_unique hpar i₁ i₂ p₁ p₂ ((ancB_iff hpar h71).1 a₁) ((ancB_iff hpar h71).1 a₂)
theorem Phi_hubD (hpar: IsRimForest par) (t s: ℕ)
    (hs: (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc)) :
    Phi t (hubD par) = (if s = 1 then 1 else -1) *
      (rowData.map fun e => if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
  rw [← Phi_children hpar]
  unfold hubD
  rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rw [if_neg h,if_pos rfl,one_mul]; unfold children; rw [if_pos rfl]
  · rw [if_pos h,Phi_smul,if_neg (by decide)]; unfold children; rw [if_neg (by decide)]
def hCoef (t: ℕ) (e: ℕ × ℤ × ℤ × ℤ): ℤ :=
  if t = 0 then e.2.2.2 * ((-(tX 14 - tX 3)) * (e.2.1 - tX 3) - (-(tY 14 - tY 3)) * (-(e.2.2.1 - tY 3)))
  else e.2.2.2 * ((-(e.2.2.1 - tY 3)) * (tY 4 - tY 3) - (e.2.1 - tX 3) * (tX 4 - tX 3))
theorem hub_term (t: ℕ) {e: ℕ × ℤ × ℤ × ℤ} (he: e ∈ rowData) :
    Phi t (J2 (mom e.1)) = (hCoef t e: ℚ) / scaleS := by
  obtain ⟨_,_,h1,h2,h3⟩ := rowData_spec he
  have hk: (kappaDen: ℚ) ≠ 0 := Nat.cast_ne_zero.mpr kappaDen_pos.ne'
  unfold Phi hCoef mom hubU hubV
  rw [h3,tP_eq,tP_eq,tP_eq,hub,tP_eq]
  unfold scaleS det2 sub2 smul2 J2
  rw [h1,h2]
  unfold tX tY
  split_ifs
  · push_cast; field_simp; try ring
  · push_cast; field_simp; try ring
def hBound (t s: ℕ) (ins outs: List ℕ) (e: ℕ × ℤ × ℤ × ℤ): ℤ :=
  if ins.contains e.1 = true then (if s = 1 then hCoef t e else -hCoef t e)
  else if outs.contains e.1 = true then 0 else min (if s = 1 then hCoef t e else -hCoef t e) 0
def hubWorst (t s: ℕ) (ins outs: List ℕ): ℤ := (rowData.map (hBound t s ins outs)).sum
theorem hub_lower (hpar: IsRimForest par) (t s: ℕ) {ins outs: List ℕ}
    (hs: (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc))
    (hin: ∀ z ∈ ins,avia par s z = true) (hout: ∀ z ∈ outs,avia par s z = false) :
    (hubWorst t s ins outs: ℚ) / scaleS ≤ Phi t (hubD par) := by
  rw [Phi_hubD hpar t s hs,hubWorst,← sum_map_div]
  have hS := scaleS_pos
  have key: ∀ e ∈ rowData,(hBound t s ins outs e: ℚ) / scaleS ≤ (if s = 1 then 1 else -1) *
      (if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0) := by
    intro e he
    rw [hub_term t he]
    unfold hBound
    have hc: ((if s = 1 then hCoef t e else -hCoef t e: ℤ): ℚ) / scaleS =
        (if s = 1 then 1 else -1) * ((hCoef t e: ℚ) / scaleS) := by
      split_ifs <;> push_cast <;> ring
    by_cases hi: ins.contains e.1 = true
    · rw [if_pos hi,if_pos (hin e.1 (by simpa using hi)),hc]
    rw [if_neg hi]
    by_cases ho: outs.contains e.1 = true
    · have hav: avia par s e.1 = false := hout e.1 (by simpa using ho)
      rw [if_pos ho]; simp [hav]
    rw [if_neg ho]
    push_cast
    rw [← min_div_div_right hS.le,zero_div]
    split_ifs <;> simp_all
  calc ((rowData.map fun e => (hBound t s ins outs e: ℚ) / scaleS)).sum
      ≤ (rowData.map fun e => (if s = 1 then 1 else -1) *
          (if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0)).sum := List.sum_le_sum key
    _ = _ := by rw [List.sum_map_mul_left]
end FlatDurer.Cert
namespace FlatDurer.Cert
open FlatDurer
theorem cone_gen (g0 g1 g2 g3 D: ℚ × ℚ)
    (hδ: 0 < det2 (smul2 (-1) g2) g1) (hp0: 0 < det2 g0 g1) (hq0: 0 < det2 (smul2 (-1) g2) g0)
    (hp3: 0 < det2 (smul2 (-1) g3) g1) (hq3: 0 < det2 (smul2 (-1) g2) (smul2 (-1) g3))
    (h0: 0 < det2 (smul2 (-1) g2) D) (h1: 0 < det2 D g1) :
    ∃ a b c d: ℚ,0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      D = add2 (add2 (smul2 a g0) (smul2 b g1)) (add2 (smul2 (-c) g2) (smul2 (-d) g3)) := by
  set δ := det2 (smul2 (-1) g2) g1 with hδdef
  set P := det2 D g1 with hP
  set Q := det2 (smul2 (-1) g2) D with hQ
  set p0 := det2 g0 g1 with hp0d
  set q0 := det2 (smul2 (-1) g2) g0 with hq0d
  set p3 := det2 (smul2 (-1) g3) g1 with hp3d
  set q3 := det2 (smul2 (-1) g2) (smul2 (-1) g3) with hq3d
  set ε := min (P / (2 * (p0 + p3))) (Q / (2 * (q0 + q3))) with hε
  have hε0: 0 < ε := lt_min (by positivity) (by positivity)
  have hε1: ε * (p0 + p3) ≤ P / 2 := by
    have := min_le_left (P / (2 * (p0 + p3))) (Q / (2 * (q0 + q3)))
    rw [← hε] at this
    calc ε * (p0 + p3) ≤ P / (2 * (p0 + p3)) * (p0 + p3) := by gcongr
      _ = P / 2 := by field_simp
  have hε2: ε * (q0 + q3) ≤ Q / 2 := by
    have := min_le_right (P / (2 * (p0 + p3))) (Q / (2 * (q0 + q3)))
    rw [← hε] at this
    calc ε * (q0 + q3) ≤ Q / (2 * (q0 + q3)) * (q0 + q3) := by gcongr
      _ = Q / 2 := by field_simp
  refine ⟨ε,(Q - ε * (q0 + q3)) / δ,(P - ε * (p0 + p3)) / δ,ε,hε0,?_,?_,hε0,?_⟩
  · apply div_pos _ hδ; linarith
  · apply div_pos _ hδ; linarith
  · have hδ0: δ ≠ 0 := hδ.ne'
    clear_value ε δ P Q p0 q0 p3 q3
    obtain ⟨x0,y0⟩ := g0
    obtain ⟨x1,y1⟩ := g1
    obtain ⟨x2,y2⟩ := g2
    obtain ⟨x3,y3⟩ := g3
    obtain ⟨d1,d2⟩ := D
    simp only [add2,smul2,Prod.mk.injEq]
    constructor
    · field_simp
      subst hδdef hP hQ hp0d hq0d hp3d hq3d
      simp only [det2,smul2]; ring
    · field_simp
      subst hδdef hP hQ hp0d hq0d hp3d hq3d
      simp only [det2,smul2]; ring
theorem cone_facts :
    0 < det2 (smul2 (-1) (sub2 (tP 14) (tP hub))) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (sub2 (tP 0) (tP hub)) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (smul2 (-1) (sub2 (tP 14) (tP hub))) (sub2 (tP 0) (tP hub)) ∧
    0 < det2 (smul2 (-1) (sub2 (tP 15) (tP hub))) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (smul2 (-1) (sub2 (tP 14) (tP hub))) (smul2 (-1) (sub2 (tP 15) (tP hub))) := by
  decide +kernel
theorem hubWitness_of_Phi {par: ℕ → ℕ} (h0: 0 < Phi 0 (hubD par)) (h1: 0 < Phi 1 (hubD par)) :
    hubWitness par := by
  unfold Phi at h0 h1
  simp only [ite_true,one_ne_zero,ite_false] at h0 h1
  obtain ⟨c1,c2,c3,c4,c5⟩ := cone_facts
  exact cone_gen _ _ _ _ _ c1 c2 c3 c4 c5 h0 h1
theorem hub_bound {par: ℕ → ℕ} (hpar: IsRimForest par) {s: ℕ} {ins outs: List ℕ}
    (hs: (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc))
    (hin: ∀ z ∈ ins,avia par s z = true) (hout: ∀ z ∈ outs,avia par s z = false)
    (h0: 0 < hubWorst 0 s ins outs) (h1: 0 < hubWorst 1 s ins outs): hubWitness par := by
  have hS := scaleS_pos
  apply hubWitness_of_Phi
  · refine lt_of_lt_of_le ?_ (hub_lower hpar 0 s hs hin hout)
    apply div_pos _ hS; exact_mod_cast h0
  · refine lt_of_lt_of_le ?_ (hub_lower hpar 1 s hs hin hout)
    apply div_pos _ hS; exact_mod_cast h1
end FlatDurer.Cert
namespace FlatDurer.Cert
def unpack (f n: Nat): List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih n => cond (Nat.beq n 0) [] (Nat.land n 32767 :: ih (Nat.shiftRight n 15))) f n
def LitTrue (ν: Nat → Bool) (l: Nat): Prop := ν (l / 2) = decide (l % 2 = 0)
def ClauseTrue (ν: Nat → Bool) (c: List Nat): Prop := ∃ l ∈ c,LitTrue ν l
def isSet (a l: Nat): Bool := Nat.beq (Nat.land (Nat.shiftRight a l) 1) 1
def setBit (a l: Nat): Nat := Nat.lor a (Nat.shiftLeft 1 l)
theorem isSet_iff (a l: Nat): isSet a l = true ↔ a.testBit l = true := by
  unfold isSet
  rw [Nat.testBit,Nat.beq_eq]
  show (a >>> l) &&& 1 = 1 ↔ (1 &&& a >>> l != 0) = true
  rw [Nat.and_comm,Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (a >>> l) with h | h <;> rw [h] <;> decide
theorem isSet_setBit (a l m: Nat): isSet (setBit a l) m = true ↔ isSet a m = true ∨ m = l := by
  rw [isSet_iff,isSet_iff]
  unfold setBit
  show (a ||| 1 <<< l).testBit m = true ↔ _
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  exact or_congr_right ⟨Eq.symm,Eq.symm⟩
end FlatDurer.Cert
namespace FlatDurer.Cert
open FlatDurer
def vP (z w: ℕ): ℕ := 71 * z + w
def vD (z x: ℕ): ℕ := 5041 + 71 * z + x
def vPS: ℕ := 10082
def vA (s z: ℕ): ℕ := (if s = 1 then 10083 else 10154) + z
def lp (v: ℕ): ℕ := 2 * v
def ln (v: ℕ): ℕ := 2 * v + 1
theorem litTrue_lp (ν: ℕ → Bool) (v: ℕ): LitTrue ν (lp v) ↔ ν v = true := by
  unfold LitTrue lp
  have h1: 2 * v / 2 = v := by omega
  have h2: 2 * v % 2 = 0 := by omega
  simp [h1,h2]
theorem litTrue_ln (ν: ℕ → Bool) (v: ℕ): LitTrue ν (ln v) ↔ ν v = false := by
  unfold LitTrue ln
  have h1: (2 * v + 1) / 2 = v := by omega
  have h2: (2 * v + 1) % 2 = 1 := by omega
  simp [h1,h2]
def nu (par: ℕ → ℕ) (v: ℕ): Bool :=
  if v < 5041 then par (v / 71) == v % 71
  else if v < 10082 then
    !((v - 5041) / 71 == (v - 5041) % 71) && ancB par ((v - 5041) % 71) ((v - 5041) / 71)
  else if v = 10082 then hubArc.contains (par hub)
  else if v < 10154 then avia par 1 (v - 10083)
  else avia par 2 (v - 10154)
section nu
variable {par: ℕ → ℕ}
theorem nu_P {z w: ℕ} (hz: z < 71) (hw: w < 71): nu par (vP z w) = (par z == w) := by
  unfold nu vP
  have h1: 71 * z + w < 5041 := by omega
  have h2: (71 * z + w) / 71 = z := by omega
  have h3: (71 * z + w) % 71 = w := by omega
  rw [if_pos h1,h2,h3]
theorem nu_D {z x: ℕ} (hz: z < 71) (hx: x < 71) :
    nu par (vD z x) = (!(z == x) && ancB par x z) := by
  unfold nu vD
  have h1: ¬ (5041 + 71 * z + x < 5041) := by omega
  have h2: 5041 + 71 * z + x < 10082 := by omega
  have h3: (5041 + 71 * z + x - 5041) / 71 = z := by omega
  have h4: (5041 + 71 * z + x - 5041) % 71 = x := by omega
  rw [if_neg h1,if_pos h2,h3,h4]
theorem nu_PS: nu par vPS = hubArc.contains (par hub) := by
  unfold nu vPS
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
theorem nu_A {s z: ℕ} (hs: s = 1 ∨ s = 2) (hz: z < 71): nu par (vA s z) = avia par s z := by
  rcases hs with rfl | rfl
  · have e: vA 1 z = 10083 + z := by unfold vA; simp
    rw [e]; unfold nu
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show 10083 + z - 10083 = z by omega]
  · have e: vA 2 z = 10154 + z := by unfold vA; simp
    rw [e]; unfold nu
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),show 10154 + z - 10154 = z by omega]
theorem nu_D_iff (hpar: IsRimForest par) {z x: ℕ} (hz: z < 71) (hx: x < 71) :
    nu par (vD z x) = true ↔ z ≠ x ∧ Anc par x z := by
  rw [nu_D hz hx,Bool.and_eq_true,ancB_iff hpar hz]
  simp
end nu
inductive Tag where
  | alo (z: ℕ) (ws: List ℕ)
  | amo (z a b: ℕ)
  | acyc (z w: ℕ)
  | ancR (z w x: ℕ)
  | ancS (z x: ℕ)
  | ancI (z w x: ℕ) (pol: Bool)
  | hubP (w: ℕ)
  | arcR (s z w: ℕ)
  | arcH (s z: ℕ)
  | arcI (s z w: ℕ) (pol: Bool)
  | edge (x y: ℕ) (ins outs: List ℕ)
  | hubW (s: ℕ) (ins outs: List ℕ)
def inArc (s v: ℕ): Bool :=
  if s = 1 then hubArc.contains v else hubSpokes.contains v && !(hubArc.contains v)
def gen: Tag → List ℕ
  | .alo z ws => ws.map fun w => lp (vP z w)
  | .amo z a b => [ln (vP z a),ln (vP z b)]
  | .acyc z w => [ln (vP z w),ln (vD w z)]
  | .ancR z w x => [ln (vP z w),ln (vD z x)]
  | .ancS z x => [ln (vP z x),lp (vD z x)]
  | .ancI z w x pol =>
    if pol then [ln (vP z w),ln (vD z x),lp (vD w x)] else [ln (vP z w),lp (vD z x),ln (vD w x)]
  | .hubP w => [ln (vP 3 w),if hubArc.contains w then lp vPS else ln vPS]
  | .arcR s z w => [ln (vP z w),ln (vA s z)]
  | .arcH s z => [ln (vP z 3),if inArc s z then lp (vA s z) else ln (vA s z)]
  | .arcI s z w pol =>
    if pol then [ln (vP z w),ln (vA s z),lp (vA s w)] else [ln (vP z w),lp (vA s z),ln (vA s w)]
  | .edge x y ins outs =>
    ln (vP x y) :: ((ins.map fun z => ln (vD z x)) ++ outs.map fun z => lp (vD z x))
  | .hubW s ins outs =>
    (if s = 1 then lp vPS else ln vPS) :: ((ins.map fun z => ln (vA s z)) ++ outs.map fun z => lp (vA s z))
def isInt (v: ℕ): Bool := decide (3 ≤ v) && decide (v < 71)
def isS (s: ℕ): Bool := s == 1 || s == 2
def allLt (l: List ℕ): Bool := l.all fun z => decide (z < 71)
def nbrsIn (z: ℕ) (ws: List ℕ): Bool :=
  templateFaces.all fun f => !(tmemB z f) ||
    ((f.1 == z || ws.contains f.1) && (f.2.1 == z || ws.contains f.2.1) &&
      (f.2.2 == z || ws.contains f.2.2))
def valid: Tag → Bool
  | .alo z ws => isInt z && allLt ws && nbrsIn z ws
  | .amo z a b => decide (z < 71) && decide (a < 71) && decide (b < 71) && !(a == b)
  | .acyc z w => isInt z && decide (w < 71)
  | .ancR z w x => isInt z && decide (w < 3) && isInt x
  | .ancS z x => isInt z && decide (x < 71) && !(z == x)
  | .ancI z w x _ => isInt z && isInt w && isInt x && !(z == x) && !(w == x)
  | .hubP w => decide (w < 71)
  | .arcR s z w => isS s && isInt z && decide (w < 3)
  | .arcH s z => isS s && isInt z
  | .arcI s z w _ => isS s && isInt z && isInt w && !(w == 3)
  | .edge x y ins outs =>
    isInt x && decide (y < 71) && allLt ins && allLt outs && decide (edgeWorst x y ins outs < 0)
  | .hubW s ins outs => isS s && allLt ins && allLt outs &&
    decide (0 < hubWorst 0 s ins outs) && decide (0 < hubWorst 1 s ins outs)
theorem clauseTrue_cons {ν: ℕ → Bool} {l: ℕ} {c: List ℕ} :
    ClauseTrue ν (l :: c) ↔ LitTrue ν l ∨ ClauseTrue ν c := by
  unfold ClauseTrue; simp
theorem clauseTrue_append {ν: ℕ → Bool} {c d: List ℕ} :
    ClauseTrue ν (c ++ d) ↔ ClauseTrue ν c ∨ ClauseTrue ν d := by
  unfold ClauseTrue; simp only [List.mem_append]
  constructor
  · rintro ⟨l,hl | hl,h⟩
    · exact Or.inl ⟨l,hl,h⟩
    · exact Or.inr ⟨l,hl,h⟩
  · rintro (⟨l,hl,h⟩ | ⟨l,hl,h⟩)
    · exact ⟨l,Or.inl hl,h⟩
    · exact ⟨l,Or.inr hl,h⟩
theorem clauseTrue_map {ν: ℕ → Bool} {f: ℕ → ℕ} {L: List ℕ} :
    ClauseTrue ν (L.map f) ↔ ∃ a ∈ L,LitTrue ν (f a) := by
  unfold ClauseTrue; simp
theorem tEdgeB_mem {u v: ℕ} (h: tEdgeB u v = true) :
    ∃ f ∈ templateFaces,tmem u f ∧ tmem v f := by
  unfold tEdgeB at h
  obtain ⟨f,hf,h⟩ := List.any_eq_true.1 h
  refine ⟨f,hf,?_⟩
  unfold tmem
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  omega
theorem par_ne {par: ℕ → ℕ} (hpar: IsRimForest par) {z: ℕ} (hz: tInterior z): par z ≠ z := by
  intro h
  obtain ⟨ht,hht⟩ := hpar.2
  have := hht z hz
  rw [h] at this
  omega
theorem avia_par {par: ℕ → ℕ} (hpar: IsRimForest par) {s z: ℕ} (hz: tInterior z)
    (hw: par z ≠ hub) (hz71: par z < 71): avia par s z = avia par s (par z) := by
  unfold avia
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  rw [ancB_iff hpar hz.2,ancB_iff hpar hz71,anc_par_iff hz.1]
  obtain ⟨hpc,_⟩ := children_spec hc
  constructor
  · rintro (rfl | h)
    · exact absurd hpc hw
    · exact h
  · exact Or.inr
theorem gen_true {par: ℕ → ℕ} (hpar: IsRimForest par)
    (hE: ∀ x,tInterior x → 0 ≤ edgeScore par x) (hH: ¬ hubWitness par) :
    ∀ t,valid t = true → ClauseTrue (nu par) (gen t) := by
  intro t ht
  cases t with
  | alo z ws =>
    simp only [valid,isInt,allLt,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hz3,hz71⟩,hws⟩,hn⟩ := ht
    have hzI: tInterior z := ⟨hz3,hz71⟩
    obtain ⟨he,hlt⟩ := hpar.1 z hzI
    obtain ⟨f,hf,hzf,hwf⟩ := tEdgeB_mem he
    have hne := par_ne hpar hzI
    have hmem: par z ∈ ws := by
      have := List.all_eq_true.1 hn f hf
      have hzf' : tmemB z f = true := (tmemB_iff z f).2 hzf
      rw [hzf'] at this
      simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
        List.contains_iff_mem] at this
      unfold tmem at hwf
      rcases hwf with h | h | h
      · rw [h] at hne ⊢; exact this.1.1.resolve_left hne
      · rw [h] at hne ⊢; exact this.1.2.resolve_left hne
      · rw [h] at hne ⊢; exact this.2.resolve_left hne
    simp only [gen]
    rw [clauseTrue_map]
    exact ⟨par z,hmem,(litTrue_lp _ _).2 (by rw [nu_P hz71 hlt]; simp)⟩
  | amo z a b =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hz,ha⟩,hb⟩,hab⟩ := ht
    simp only [gen,clauseTrue_cons,litTrue_ln,nu_P hz ha,nu_P hz hb]
    by_cases h: par z = a
    · right; left; rw [h]; simpa using hab
    · left; simpa using h
  | acyc z w =>
    simp only [valid,isInt,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hz3,hz71⟩,hw⟩ := ht
    simp only [gen,clauseTrue_cons,litTrue_ln,nu_P hz71 hw]
    by_cases h: par z = w
    · right; left
      rw [Bool.eq_false_iff]
      intro hd
      rw [nu_D_iff hpar hw hz71] at hd
      rw [← h] at hd
      exact not_anc_par hpar ⟨hz3,hz71⟩ hd.2
    · left; simpa using h
  | ancR z w x =>
    simp only [valid,isInt,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hz3,hz71⟩,hw⟩,hx3,hx71⟩ := ht
    simp only [gen,clauseTrue_cons,litTrue_ln,nu_P hz71 (by omega: w < 71)]
    by_cases h: par z = w
    · right; left
      rw [Bool.eq_false_iff]
      intro hd
      rw [nu_D_iff hpar hz71 hx71,anc_par_iff hz3,h,anc_rim_iff hw] at hd
      omega
    · left; simpa using h
  | ancS z x =>
    simp only [valid,isInt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hz3,hz71⟩,hx⟩,hzx⟩ := ht
    simp only [gen,clauseTrue_cons,litTrue_ln,litTrue_lp,nu_P hz71 hx]
    by_cases h: par z = x
    · right; left
      rw [nu_D_iff hpar hz71 hx,anc_par_iff hz3,h]
      exact ⟨hzx,Or.inr (anc_self _ _)⟩
    · left; simpa using h
  | ancI z w x pol =>
    simp only [valid,isInt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨⟨⟨hz3,hz71⟩,hw3,hw71⟩,hx3,hx71⟩,hzx⟩,hwx⟩ := ht
    have key: par z = w → (nu par (vD z x) = nu par (vD w x)) := by
      intro h
      apply Bool.eq_iff_iff.2
      rw [nu_D_iff hpar hz71 hx71,nu_D_iff hpar hw71 hx71,anc_par_iff hz3,h]
      constructor
      · rintro ⟨_,h1 | h1⟩
        · exact absurd h1.symm hzx
        · exact ⟨hwx,h1⟩
      · rintro ⟨_,h1⟩; exact ⟨hzx,Or.inr h1⟩
    by_cases h: par z = w
    · have k := key h
      cases pol
      · simp only [gen,Bool.false_eq_true,ite_false,clauseTrue_cons,litTrue_ln,litTrue_lp,k]
        right
        cases nu par (vD w x) <;> simp
      · simp only [gen,ite_true,clauseTrue_cons,litTrue_ln,litTrue_lp,k]
        right
        cases nu par (vD w x) <;> simp
    · cases pol <;>
      · simp only [gen,Bool.false_eq_true,ite_false,ite_true,clauseTrue_cons,litTrue_ln,
          nu_P hz71 hw71]
        left; simpa using h
  | hubP w =>
    simp only [valid,decide_eq_true_eq] at ht
    simp only [gen,clauseTrue_cons,litTrue_ln,nu_P (by decide: 3 < 71) ht]
    by_cases h: par 3 = w
    · right; left
      have h' : par hub = w := h
      split_ifs with hc
      · rw [litTrue_lp,nu_PS,h',hc]
      · rw [litTrue_ln,nu_PS,h']; simpa using hc
    · left; simpa using h
  | arcR s z w =>
    simp only [valid,isS,isInt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at ht
    obtain ⟨⟨hs,hz3,hz71⟩,hw⟩ := ht
    simp only [gen,clauseTrue_cons,litTrue_ln,nu_P hz71 (by omega: w < 71)]
    by_cases h: par z = w
    · right; left
      rw [nu_A hs hz71,Bool.eq_false_iff]
      intro ha
      unfold avia at ha
      obtain ⟨c,hc,hac⟩ := List.any_eq_true.1 ha
      obtain ⟨hpc,hcI⟩ := children_spec hc
      rw [ancB_iff hpar hz71,anc_par_iff hz3,h,anc_rim_iff hw] at hac
      rcases hac with rfl | rfl
      · rw [hpc] at h; unfold hub at h; omega
      · exact absurd hcI.1 (by omega)
    · left; simpa using h
  | arcH s z =>
    simp only [valid,isS,isInt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at ht
    obtain ⟨hs,hz3,hz71⟩ := ht
    simp only [gen,clauseTrue_cons,litTrue_ln,nu_P hz71 (by decide: 3 < 71)]
    by_cases h: par z = 3
    · right; left
      have key: avia par s z = inArc s z := by
        apply Bool.eq_iff_iff.2
        unfold avia
        rw [List.any_eq_true]
        constructor
        · rintro ⟨c,hc,hac⟩
          obtain ⟨hpc,hcI⟩ := children_spec hc
          rw [ancB_iff hpar hz71,anc_par_iff hz3,h] at hac
          rcases hac with rfl | hac
          · unfold children at hc; unfold inArc
            rcases hs with rfl | rfl
            · simp only [ite_true,List.mem_filter] at hc; simpa using hc.1
            · simp only [if_neg (by decide: ¬ (2 = 1)),List.mem_filter,Bool.and_eq_true,
                Bool.not_eq_true'] at hc
              simp only [if_neg (by decide: ¬ (2 = 1)),Bool.and_eq_true,Bool.not_eq_true']
              exact ⟨List.contains_iff_mem.2 hc.1,hc.2.1.1⟩
          · have h3: (3: ℕ) = par c := by rw [hpc]; rfl
            rw [h3] at hac
            exact absurd hac (not_anc_par hpar hcI)
        · intro hin
          refine ⟨z,?_,(ancB_iff hpar hz71).2 (anc_self _ _)⟩
          unfold children; unfold inArc at hin
          rcases hs with rfl | rfl
          · simp only [ite_true,List.mem_filter,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
            exact ⟨List.contains_iff_mem.1 hin,h,hz3⟩
          · simp only [if_neg (by decide: ¬ (2 = 1)),Bool.and_eq_true,Bool.not_eq_true'] at hin
            simp only [if_neg (by decide: ¬ (2 = 1)),List.mem_filter,Bool.and_eq_true,
              Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
            exact ⟨List.contains_iff_mem.1 hin.1,⟨hin.2,h⟩,hz3⟩
      split_ifs with hc
      · rw [litTrue_lp,nu_A hs hz71,key,hc]
      · rw [litTrue_ln,nu_A hs hz71,key]; simpa using hc
    · left; simpa using h
  | arcI s z w pol =>
    simp only [valid,isS,isInt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hs,hz3,hz71⟩,hw3,hw71⟩,hw⟩ := ht
    by_cases h: par z = w
    · have k: nu par (vA s z) = nu par (vA s w) := by
        rw [nu_A hs hz71,nu_A hs hw71,← h]
        exact avia_par hpar ⟨hz3,hz71⟩ (by rw [h]; exact hw) (by rw [h]; exact hw71)
      cases pol
      · simp only [gen,Bool.false_eq_true,ite_false,clauseTrue_cons,litTrue_ln,litTrue_lp,k]
        right
        cases nu par (vA s w) <;> simp
      · simp only [gen,ite_true,clauseTrue_cons,litTrue_ln,litTrue_lp,k]
        right
        cases nu par (vA s w) <;> simp
    · cases pol <;>
      · simp only [gen,Bool.false_eq_true,ite_false,ite_true,clauseTrue_cons,litTrue_ln,
          nu_P hz71 hw71]
        left; simpa using h
  | edge x y ins outs =>
    simp only [valid,isInt,allLt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨hx3,hx71⟩,hy⟩,hins⟩,houts⟩,hw⟩ := ht
    refine Classical.byContradiction fun hc => ?_
    simp only [gen,clauseTrue_cons,clauseTrue_append,clauseTrue_map,litTrue_ln,litTrue_lp,
      not_or,not_exists,not_and,Bool.not_eq_false] at hc
    obtain ⟨h1,h2,h3⟩ := hc
    rw [nu_P hx71 hy] at h1
    have hpy: par x = y := by simpa using h1
    have hin: ∀ z ∈ ins,z ≠ x ∧ Anc par x z := fun z hz =>
      (nu_D_iff hpar (hins z hz) hx71).1 (h2 z hz)
    have hout: ∀ z ∈ outs,¬ (z ≠ x ∧ Anc par x z) := by
      intro z hz hh
      have := h3 z hz
      rw [← nu_D_iff hpar (houts z hz) hx71] at hh
      rw [hh] at this; exact this rfl
    have hb := edge_bound hpar hpy hin hout
    have hneg: (edgeWorst x y ins outs: ℚ) / scaleS < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hw) scaleS_pos
    have := hE x ⟨hx3,hx71⟩
    linarith
  | hubW s ins outs =>
    simp only [valid,isS,allLt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.all_eq_true] at ht
    obtain ⟨⟨⟨⟨hs,hins⟩,houts⟩,hw0⟩,hw1⟩ := ht
    refine Classical.byContradiction fun hc => ?_
    simp only [gen,clauseTrue_cons,clauseTrue_append,clauseTrue_map,litTrue_ln,litTrue_lp,
      not_or,not_exists,not_and,Bool.not_eq_false] at hc
    obtain ⟨h1,h2,h3⟩ := hc
    have hcase: (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc) := by
      rcases hs with rfl | rfl
      · left; refine ⟨rfl,?_⟩
        rw [if_pos rfl,litTrue_lp,nu_PS] at h1
        simpa using h1
      · right; refine ⟨rfl,?_⟩
        rw [if_neg (by decide),litTrue_ln,nu_PS] at h1
        simpa using h1
    have hin: ∀ z ∈ ins,avia par s z = true := fun z hz => by
      rw [← nu_A hs (hins z hz)]; exact h2 z hz
    have hout: ∀ z ∈ outs,avia par s z = false := fun z hz => by
      rw [← nu_A hs (houts z hz)]; simpa using h3 z hz
    exact hH (hub_bound hpar hcase hin hout hw0 hw1)
end FlatDurer.Cert
namespace FlatDurer.Cert
abbrev Bits := ℕ × ℕ
def Holds (v: ℕ → Bool) (c: Bits): Prop :=
  ∃ i,c.1.testBit i = true ∧ v i = true ∨ c.2.testBit i = true ∧ v i = false


-- 子句由正文字和负文字的两个位集表示。一次归结只消除同一个变量的一对互补文字。
def pivotC (x: ℕ) :=
  cond (Nat.beq x 0) 1 (cond (Nat.beq (Nat.land x (Nat.sub x 1)) 0) x 1)
theorem pivotC_ok (x: ℕ): ∃ k: ℕ,pivotC x = 1 <<< k := by
  simp only [Nat.one_shiftLeft]
  unfold pivotC
  cases h: Nat.beq x 0 with
  | true => exact ⟨0,rfl⟩
  | false =>
    cases e: Nat.beq (Nat.land x (Nat.sub x 1)) 0 with
    | false => exact ⟨0,rfl⟩
    | true =>
      have ne: x ≠ 0 := fun q => by rw [q] at h; contradiction
      exact (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ne).mp (Nat.beq_eq.mp e)

def bjoin (x y: Bits): Bits :=
  let m := pivotC (Nat.land x.1 y.2)
  (Nat.lor (Nat.xor x.1 m) y.1,Nat.lor x.2 (Nat.xor y.2 m))

def res (x y: Bits): Bits :=
  cond (Nat.beq (Nat.land x.1 y.2) 0) (bjoin y x) (bjoin x y)

variable {v: ℕ → Bool}
theorem bjoin_ok {x y: Bits} (hx: Holds v x) (hy: Holds v y): Holds v (bjoin x y) := by
  obtain ⟨k,hk⟩ := pivotC_ok (Nat.land x.1 y.2)
  unfold bjoin; rw [hk]
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  change Holds v ((x.1 ^^^ (1 <<< k)) ||| y.1,x.2 ||| (y.2 ^^^ (1 <<< k)))
  simp only [Holds,Nat.testBit_or,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Bool.or_eq_true]
  rcases hi with ⟨h,a⟩ | ⟨h,a⟩
  · by_cases e: k = i
    · rcases hj with ⟨g,b⟩ | ⟨g,b⟩
      · exact ⟨j,Or.inl ⟨Or.inr g,b⟩⟩
      · have ne: k ≠ j := by intro t; rw [← t,e,a] at b; contradiction
        exact ⟨j,Or.inr ⟨Or.inr (by simp [ne,g]),b⟩⟩
    · exact ⟨i,Or.inl ⟨Or.inl (by simp [e,h]),a⟩⟩
  · exact ⟨i,Or.inr ⟨Or.inl h,a⟩⟩

theorem res_ok {x y: Bits} (hx: Holds v x) (hy: Holds v y): Holds v (res x y) := by
  unfold res
  cases Nat.beq (Nat.land x.1 y.2) 0
  · exact bjoin_ok hx hy
  · exact bjoin_ok hy hx

def topC: Bits := (1,1)
theorem top_ok: Holds v topC := by
  refine ⟨0,?_⟩
  cases v 0 <;> decide

def addLit (l: ℕ) (c: Bits): Bits :=
  cond (Nat.beq (l % 2) 0) (setBit c.1 (l/2),c.2) (c.1,setBit c.2 (l/2))
def bitsOf (c: List ℕ) := c.foldr addLit ((0,0): Bits)
theorem bits_ok {c: List ℕ} (hc: ClauseTrue v c): Holds v (bitsOf c) := by
  induction c with
  | nil => obtain ⟨_,h,_⟩ := hc; cases h
  | cons l c ih =>
    change Holds v (addLit l (bitsOf c))
    rw [clauseTrue_cons] at hc
    have ins (a i j: ℕ): (setBit a i).testBit j = true ↔ a.testBit j = true ∨ j = i := by
      rw [← isSet_iff,isSet_setBit,isSet_iff]
    rcases hc with h | h
    · refine ⟨l/2,?_⟩
      unfold LitTrue at h
      by_cases e: l%2=0
      · simp [addLit,e,ins,h]
      · have t: Nat.beq (l%2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp e)
        simp [addLit,t,ins,h,e]
    · obtain ⟨i,hi⟩ := ih h
      refine ⟨i,?_⟩
      unfold addLit
      cases Nat.beq (l%2) 0 <;> simp only [cond_false,cond_true,ins] <;> tauto

def popC: List Bits → List Bits
  | x :: y :: t => res y x :: t
  | _ => [topC]


-- 按后缀记法读入已证明的子句编号和二元归结指令。每一步维持栈上所有子句为真。
def runC (d: ℕ → Bits) (f n: ℕ) (s: List Bits): Bits :=
  Nat.rec (motive := fun _ => ℕ → List Bits → Bits) (fun _ t => t.headD topC)
    (fun _ ih a t => cond (Nat.beq a 0) (t.headD topC)
      (cond (Nat.beq (Nat.land a 1) 1) (ih (Nat.shiftRight a 1) (popC t))
        (ih (Nat.shiftRight a 13) (d (Nat.land (Nat.shiftRight a 1) 4095) :: t)))) f n s

theorem run_ok {d: ℕ → Bits} (hd: ∀ i,Holds v (d i)) (f n: ℕ) (s: List Bits)
    (hs: ∀ x ∈ s,Holds v x): Holds v (runC d f n s) := by
  have h0 (t: List Bits) (ht: ∀ x ∈ t,Holds v x): Holds v (t.headD topC) := by
    cases t with
    | nil => exact top_ok
    | cons a t => exact ht a (by simp)
  induction f generalizing n s with
  | zero => exact h0 s hs
  | succ f ih =>
    change Holds v (cond (Nat.beq n 0) (s.headD topC)
      (cond (Nat.beq (Nat.land n 1) 1) (runC d f (Nat.shiftRight n 1) (popC s))
        (runC d f (Nat.shiftRight n 13) (d (Nat.land (Nat.shiftRight n 1) 4095) :: s))))
    cases Nat.beq n 0 with
    | true => exact h0 s hs
    | false =>
      cases Nat.beq (Nat.land n 1) 1 with
      | false =>
        simp only [cond_false]
        apply ih
        simp only [List.forall_mem_cons]; exact ⟨hd _,hs⟩
      | true =>
        simp only [cond_false,cond_true]
        apply ih
        match s with
        | [] | [_] => simp [popC,top_ok]
        | x::y::t =>
          simp only [List.forall_mem_cons] at hs
          simp only [popC,List.forall_mem_cons]
          exact ⟨res_ok hs.2.1 hs.1,hs.2.2⟩

inductive Prog where
  | one (code: ℕ)
  | pair (mid: ℕ) (l r: Prog)
def expandC (p: Prog): ℕ → (ℕ → Bits) → ℕ → Bits :=
  Prog.rec (motive := fun _ => ℕ → (ℕ → Bits) → ℕ → Bits)
    (fun code lo d i => cond (Nat.beq lo i) (runC d 4096 code []) (d i))
    (fun mid _ _ l r lo d i => cond (Nat.blt i lo) (d i) (cond (Nat.blt i mid) (l lo d i) (r mid (l lo d) i))) p
theorem expand_ok (p: Prog) (lo: ℕ) (d: ℕ → Bits) (hd: ∀ i,Holds v (d i)) :
    ∀ i,Holds v (expandC p lo d i) := by
  induction p generalizing lo d with
  | one code =>
    intro i
    change Holds v (cond (Nat.beq lo i) (runC d 4096 code []) (d i))
    cases Nat.beq lo i
    · exact hd i
    · exact run_ok hd 4096 code [] (by simp)
  | pair m l r hl hr =>
    intro i
    change Holds v (cond (Nat.blt i lo) (d i) (cond (Nat.blt i m) (expandC l lo d i)
      (expandC r m (expandC l lo d) i)))
    cases Nat.blt i lo with
    | true => exact hd i
    | false =>
      cases Nat.blt i m
      · exact hr m _ (hl lo d hd) i
      · exact hl lo d hd i
theorem refuteC (p: Prog) (lo i: ℕ) (d: ℕ → Bits) (hd: ∀ j,Holds v (d j))
    (h: expandC p lo d i = (0,0)): False := by
  have a := expand_ok p lo d hd i
  rw [h] at a
  simp [Holds] at a
end FlatDurer.Cert

namespace FlatDurer.Cert
-- 一个子树若包含 z，就有一个直接子节点通向 z。
variable {par: ℕ → ℕ}
theorem via_child (hp: IsRimForest par) {x z: ℕ} (hx: tInterior x) (hz: tInterior z)
    (ha: Anc par x z) (hne: z ≠ x) :
    ∃ v,tInterior v ∧ par v = x ∧ Anc par v z := by
  obtain ⟨n,hn⟩ := ha
  cases n with
  | zero => exact (hne hn).elim
  | succ n =>
    rw [Function.iterate_succ_apply'] at hn
    have hv: 3 ≤ (pstep par)^[n] z := by
      by_contra! h
      rw [pstep_rim h] at hn
      exact (Nat.not_lt_of_ge hx.1) (hn ▸ h)
    rw [pstep_int hv] at hn
    exact ⟨_,⟨hv,iterate_lt hp hz.2 n⟩,hn,n,rfl⟩
theorem up_child {x v z: ℕ} (hv: tInterior v) (e: par v = x) (h: Anc par v z) :
    Anc par x z := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [Function.iterate_succ_apply',hn,pstep_int hv.1,e]⟩

abbrev Rows := ℕ → ℕ → List (ℕ × ℕ)

-- 掩码 m 必须包含以 x 为根的整棵子树。每行记录在一个指定顶点不在子树中时可用的界。
def Covers (par: ℕ → ℕ) (x m: ℕ) := ∀ z,tInterior z → Anc par x z → isSet m z = true
def Bounds (R: Rows) (par: ℕ → ℕ) (x: ℕ): Prop :=
  ∀ b m,(b,m) ∈ R x (par x) → ¬ (tInterior b ∧ Anc par x b) → Covers par x m
def clip (L: List (ℕ × ℕ)) (m: ℕ) :=
  L.foldr (fun q a => cond (isSet m q.1) a (Nat.land a q.2)) m
theorem band {m n z: ℕ} (hm: isSet m z = true) (hn: isSet n z = true) :
    isSet (Nat.land m n) z = true := by
  rw [isSet_iff] at *
  change (m &&& n).testBit z = true
  rw [Nat.testBit_and,hm,hn];rfl
theorem clip_ok {m x: ℕ} (h: Covers par x m) {L: List (ℕ × ℕ)}
    (hb: ∀ b n,(b,n) ∈ L → ¬ (tInterior b ∧ Anc par x b) → Covers par x n) :
    Covers par x (clip L m) := by
  induction L with
  | nil => exact h
  | cons q l ih =>
    obtain ⟨b,n⟩ := q
    have a := ih (fun a v hv => hb a v (List.mem_cons_of_mem _ hv))
    change Covers par x (cond (isSet m b) (clip l m) (Nat.land (clip l m) n))
    cases e: isSet m b with
    | true => exact a
    | false =>
      have c := hb b n (List.mem_cons_self ..) (fun ⟨hu,ha⟩ => by rw [h b hu ha] at e;contradiction)
      exact fun z hz ha => band (a z hz ha) (c z hz ha)
def delB (m x: ℕ) := Nat.xor m (Nat.land m (Nat.shiftLeft 1 x))
theorem del_ok {m x z: ℕ} (h: isSet m z = true) (hne: x ≠ z) :
    isSet (delB m x) z = true := by
  rw [isSet_iff] at *
  change (m ^^^ (m &&& (1 <<< x))).testBit z = true
  simp [Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,hne,h]
def gather (R: Rows) (N: ℕ → List ℕ) (x m: ℕ): ℕ :=
  (N x).foldr (fun v a => cond (isSet m v)
    (Nat.lor (clip (R v x) (delB m x)) a) a) (setBit 0 x)
theorem gather_ok {R: Rows} {N: ℕ → List ℕ} (hp: IsRimForest par) {x m: ℕ}
    (hx: tInterior x) (hm: Covers par x m)
    (hn: ∀ v,tInterior v → par v = x → v ∈ N x)
    (hs: ∀ v,tInterior v → par v = x → Bounds R par v) :
    Covers par x (gather R N x m) := by
  intro z hz ha
  have aux (L: List ℕ)
      (h: z = x ∨ ∃ v ∈ L,tInterior v ∧ par v = x ∧ Anc par v z) :
      isSet (L.foldr (fun v a => cond (isSet m v)
        (Nat.lor (clip (R v x) (delB m x)) a) a) (setBit 0 x)) z = true := by
    induction L with
    | nil =>
      simp only [List.not_mem_nil,false_and,exists_false,or_false] at h
      exact (isSet_setBit _ _ _).2 (.inr h)
    | cons v l ih =>
      rw [List.foldr_cons]
      have pass (a b: ℕ) (h: isSet b z = true): isSet (Nat.lor a b) z = true := by
        rw [isSet_iff] at *
        change (a ||| b).testBit z = true
        simp [Nat.testBit_or,h]
      by_cases e: tInterior v ∧ par v = x ∧ Anc par v z
      · obtain ⟨hv,he,ha'⟩ := e
        have hc: Covers par v (delB m x) := by
          intro w hw haw
          refine del_ok (hm w hw (up_child hv he haw)) ?_
          intro hh
          exact not_anc_par hp hv (by rw [he,hh];exact haw)
        have hcl := clip_ok hc (hs v hv he)
        rw [hm v hv (up_child hv he (anc_self ..)),cond_true,isSet_iff]
        have hb := (isSet_iff _ _).1 (hcl z hz ha')
        rw [he] at hb
        generalize List.foldr _ _ l = A
        change (clip (R v x) (delB m x) ||| A).testBit z = true
        rw [Nat.testBit_or,hb];rfl
      · have ht := ih (by
          rcases h with h | ⟨w,hw,hw'⟩
          · exact .inl h
          · rcases List.mem_cons.mp hw with rfl | h'
            · contradiction
            · exact .inr ⟨w,h',hw'⟩)
        cases isSet m v
        · exact ht
        · exact pass _ _ ht
  apply aux
  by_cases e: z = x
  · exact .inl e
  obtain ⟨v,hv,he,ha'⟩ := via_child hp hx hz ha e
  exact .inr ⟨v,hn v hv he,hv,he,ha'⟩
end FlatDurer.Cert

namespace FlatDurer.Cert
variable {par: ℕ → ℕ}
def tagMask (l: List ℕ) := l.foldr (fun x m => setBit m x) 0
theorem tagMask_mem (z: ℕ) (l: List ℕ): isSet (tagMask l) z = true ↔ z ∈ l := by
  induction l with
  | nil => simp [tagMask,isSet_iff]
  | cons a l ih =>
    change isSet (setBit (tagMask l) a) z = true ↔ _
    rw [isSet_setBit,ih,List.mem_cons,or_comm]
def vertB := (List.range 71).filter fun v => decide (3 ≤ v)
theorem memU (z: ℕ): z ∈ vertB ↔ tInterior z := by simp [vertB,tInterior,and_comm]
def banned (m: ℕ) := vertB.filter fun z => !(isSet m z)
abbrev RowB := ℕ × ℤ × ℤ × ℤ
def posB (x y m: ℕ) (e: RowB): ℤ :=
  if isSet m e.1 then max (eCoef x y e) 0 else 0

-- 若边的总得分非负，任一后代的负贡献都不能抵消所有可能的正贡献。
def budgetB (x y m: ℕ) := (rowData.map (posB x y m)).sum
def pruneB (x y m: ℕ) :=
  let c := budgetB x y m
  Nat.land m (tagMask ((rowData.filter fun e => e.1 == x || decide (-c ≤ eCoef x y e)).map Prod.fst))

theorem budget_ok (x y m z: ℕ) (e: RowB) (he: e ∈ rowData) (ez: e.1 = z)
    (hz: z ≠ x) (hm: isSet m z = true): edgeWorst x y [z] (banned m) ≤ budgetB x y m + eCoef x y e := by
  let f := eBound x y [z] (banned m)
  let g := posB x y m
  have base (a: RowB) (h: a ∈ rowData): f a ≤ g a := by
    have hi: tInterior a.1 := ⟨(rowData_spec h).1,(rowData_spec h).2.1⟩
    by_cases ha: isSet m a.1 = true
    · simp only [f,g,posB,eBound,ha,ite_true]
      split_ifs <;> omega
    · have hb: (banned m).contains a.1 = true := by simp [banned,memU,hi,ha]
      simp only [f,g,posB,eBound,hb,if_neg ha,ite_true]
      by_cases h' : a.1 = z
      · exact (ha (h'.symm ▸ hm)).elim
      · simp [h']
  have hit: f e ≤ g e + eCoef x y e := by
    have: 0 ≤ g e := by unfold g posB; split <;> omega
    have hf: f e = eCoef x y e := by simp [f,eBound,ez,hz]
    omega
  suffices ∀ L: List RowB,L ⊆ rowData → e ∈ L →
      (L.map f).sum ≤ (L.map g).sum + eCoef x y e from this rowData (fun _ h => h) he
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro h ha
    have sub: L ⊆ rowData := fun _ h' => h (List.mem_cons_of_mem _ h')
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|h'
    · have: (L.map f).sum ≤ (L.map g).sum := List.sum_le_sum (fun i hi => base i (sub hi))
      omega
    · have := ih sub h'
      have := base a (h (List.mem_cons_self ..))
      omega
theorem prune_ok (hp: IsRimForest par) {x m: ℕ} (hx: tInterior x)
    (he: 0 ≤ edgeScore par x) (hm: Covers par x m) :
    Covers par x (pruneB x (par x) m) := by
  intro z hz ha
  apply band (hm z hz ha)
  rw [tagMask_mem,List.mem_map]
  have inz: z ∈ rowData.map Prod.fst := by
    rw [rowData_fst,List.mem_range'_1]
    obtain ⟨_,_⟩ := hz
    omega
  obtain ⟨e,h,ez⟩ := List.mem_map.mp inz
  refine ⟨e,List.mem_filter.mpr ⟨h,?_⟩,ez⟩
  rw [Bool.or_eq_true,beq_iff_eq,ez,decide_eq_true_eq]
  by_cases a: z = x
  · exact .inl a
  right
  have ht := edge_bound hp (x:=x) (y:=par x) (ins:=[z]) (outs:=banned m)
    rfl (by simpa using And.intro a ha) (by
      intro v hv b
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hv
      simp [hm v ((memU _).mp h1) b.2] at h2)
  have h0: 0 ≤ edgeWorst x (par x) [z] (banned m) := by
    by_contra! hn
    exact (not_lt_of_ge (he.trans ht)) (div_neg_of_neg_of_pos (by exact_mod_cast hn) scaleS_pos)
  have := budget_ok x (par x) m z e h ez a (hm z hz ha)
  omega
def iterateB (R: Rows) (N: ℕ → List ℕ) (x y: ℕ): ℕ → ℕ → ℕ
  | 0,m => m
  | k+1,m => iterateB R N x y k (pruneB x y (gather R N x m))
theorem it_ok {R: Rows} {N: ℕ → List ℕ} (hp: IsRimForest par) {x m: ℕ}
    (hx: tInterior x) (he: 0 ≤ edgeScore par x) (hm: Covers par x m)
    (hn: ∀ v,tInterior v → par v = x → v ∈ N x)
    (hs: ∀ v,tInterior v → par v = x → Bounds R par v) (k: ℕ) :
    Covers par x (iterateB R N x (par x) k m) := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih => exact ih (prune_ok hp hx he (gather_ok hp hx hm hn hs))
def initB (y b: ℕ) := delB (delB (tagMask vertB) y) b
def invariantB (R: Rows) (N: ℕ → List ℕ) (x y: ℕ) :=
  (R x y).all fun q => (List.range 4).any fun k =>
    let s := iterateB R N x y k (initB y q.1)
    Nat.beq (Nat.land s q.2) s
theorem invstep {R: Rows} {N: ℕ → List ℕ} (hp: IsRimForest par) {x: ℕ}
    (hx: tInterior x) (he: 0 ≤ edgeScore par x)
    (hn: ∀ v,tInterior v → par v = x → v ∈ N x)
    (hs: ∀ v,tInterior v → par v = x → Bounds R par v)
    (h: invariantB R N x (par x) = true): Bounds R par x := by
  intro b m hb hna z hz ha
  have hi: Covers par x (initB (par x) b) := by
    intro w hw haw
    refine del_ok (del_ok ((tagMask_mem _ _).2 ((memU _).2 hw)) ?_) ?_
    · intro e; exact not_anc_par hp hx (e.symm ▸ haw)
    · intro e; exact hna (e.symm ▸ And.intro hw haw)
  obtain ⟨k,_,hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 h (b,m) hb)
  let s := iterateB R N x (par x) k (initB (par x) b)
  have es: s &&& m = s := Nat.beq_eq.mp hk
  have hsz: isSet s z = true := it_ok hp hx he hi hn hs k z hz ha
  have ez := congrArg (fun i: ℕ => i.testBit z) es
  rw [isSet_iff] at *
  simpa [Nat.testBit_and,hsz] using ez
theorem invall {R: Rows} {N: ℕ → List ℕ} (hp: IsRimForest par)
    (he: ∀ x,tInterior x → 0 ≤ edgeScore par x)
    (hn: ∀ v,tInterior v → tInterior (par v) → v ∈ N (par v))
    (h: ∀ x,tInterior x → invariantB R N x (par x) = true) :
    ∀ x,tInterior x → Bounds R par x := by
  obtain ⟨ht,hht⟩ := hp.2
  let F := (Finset.range 71).sup ht
  have aux: ∀ k x,tInterior x → F - ht x = k → Bounds R par x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hk
      apply invstep hp hx (he x hx) _ _ (h x hx)
      · rintro v hv rfl; exact hn v hv hx
      · rintro v hv rfl
        have a: ht v ≤ F := Finset.le_sup (f:=ht) (Finset.mem_range.mpr hv.2)
        have b := hht v hv
        exact ih (F-ht v) (by omega) v hv rfl
  exact fun x hx => aux _ x hx rfl
end FlatDurer.Cert
namespace FlatDurer.Cert

-- 可复用的后代集合。下面的分块等式逐一验证归纳步骤。
def masks: List ℕ := [
 0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800040,0x1000000,0x1800070,0x2800040,0x3000000,0x3000070,0x3800000,0x3800020,0x3800040,0x3800050,0x3800060,0x3800070,
 0x4000000,0x8000000,0xc000040,0xc000050,0x14000040,0x18000000,0x18000050,0x1c000000,0x1c000040,0x1c000050,0x1c000070,0x1f800050,0x1f800060,0x1f800070,0x1f800078,0x20000000,0x40000000,0x60000200,0xa0000200,0xc0000000,0xe0000000,0xe0000200,0xe0000380,0x200000000,0x300000300,0x300000380,0x500000300,0x600000000,0x600000380,0x700000100,0x700000200,0x700000280,
 0x700000300,0x700000380,0x760000280,0x760000380,0x7a0000380,0x7c0000280,0x7e0000280,0x7e0000300,0x7e0000380,0x1000000000,0x1800000400,0x1800000580,0x2800000400,0x3000000000,0x3000000580,0x3800000000,0x3800000100,0x3800000400,0x3800000480,0x3800000500,0x3800000580,0x3f00000700,0x4000000000,0x8000000000,0xc000000400,0xf800000480,0xf800000580,0xffe0000790,0xffff8007f8,0x14000000400,0x17800000580,0x17fe0000790,
 0x17fff8007f8,0x18000000000,0x1b800000480,0x1bfe0000790,0x1bfff8007f8,0x1c000000000,0x1c000000400,0x1c000000580,0x1dfe0000790,0x1dfff8007f8,0x1efe0000790,0x1efff8007f8,0x1f7e0000790,0x1f7ff8007f8,0x1f800000480,0x1f800000500,0x1f800000580,0x1fbe0000790,0x1fbff8007f8,0x1fde0000790,0x1fdff8007f8,0x1fee0000790,0x1feff8007f8,0x1ff60000790,0x1ff7f8007f8,0x1ffa0000790,0x1ffbf8007f8,0x1ffc0000790,0x1ffdf8007f8,0x1ffe0000390,0x1ffe0000590,0x1ffe0000690,
 0x1ffe0000780,0x1ffe0000790,0x1ffef8007f8,0x1fff78007f8,0x1fffb8007f8,0x1fffd8007f8,0x1fffe8007f8,0x1ffff0007f8,0x1ffff8003f8,0x1ffff8005f8,0x1ffff8006f8,0x1ffff8007b8,0x1ffff8007d8,0x1ffff8007f0,0x1ffff8007f8,0x40000000000,0x60000002000,0x60000003800,0xa0000002000,0xc0000000000,0xc0000003800,0xe0000000000,0xe0000001000,0xe0000002000,0xe0000002800,0xe0000003000,0xe0000003800,0x100000000000,0x200000000000,0x300000002000,0x300000002800,0x500000002000,
 0x600000000000,0x600000002800,0x700000000000,0x700000002000,0x700000002800,0x700000003800,0x7e0000002800,0x7e0000003000,0x7e0000003800,0x1000000000000,0x1800000010000,0x1800000018008,0x2800000010000,0x3000000000000,0x3000000018008,0x3800000000000,0x3800000008000,0x3800000010000,0x3800000010008,0x3800000018000,0x3800000018008,0x380000001c000,0x4000000000000,0x8000000000000,0xc000000010000,0xc000000010008,0xf81ffff8387f8,0x14000000010000,0x1781ffff8387f8,0x18000000000000,0x18000000010008,0x1b81ffff8387f8,
 0x1c000000000000,0x1c000000010000,0x1c000000010008,0x1c000000018008,0x1d81ffff8387f8,0x1e81ffff8387f8,0x1f01ffff8387f8,0x1f800000010008,0x1f800000018000,0x1f800000018008,0x1f800000038028,0x1f81ffff8187f8,0x1f81ffff8287f8,0x1f81ffff8307f8,0x1f81ffff8387f8,0x20000000040000,0x60000000060800,0x60000000064000,0x7f81ffff878ff8,0xa0000000040000,0xa0000000060800,0xbf81ffff878ff8,0xc0000000064000,0xdf81ffff878ff8,0xe0000000020000,0xe0000000040000,0xe0000000044000,0xe0000000060000,0xe0000000060800,0xe0000000064000,0xe0000000068808,0xff81ffff838ff8,
 0xff81ffff8587f8,0xff81ffff8787f8,0xff81ffff878ff8,0x100000000000000,0x200000000000000,0x300000000040000,0x300000000044000,0x3ff81ffff87c7f8,0x3ff81ffff87cff8,0x500000000040000,0x5ff81ffff87c7f8,0x5ff81ffff87cff8,0x600000000000000,0x600000000044000,0x6ff81ffff87c7f8,0x700000000000000,0x700000000000800,0x700000000004800,0x700000000040000,0x700000000040800,0x700000000044000,0x700000000064000,0x760000000064800,0x77f81ffff87c7f8,0x77f81ffff87cff8,0x7a0000000064800,0x7bf81ffff87c7f8,0x7bf81ffff87cff8,0x7c0000000064800,0x7df81ffff87c7f8,0x7df81ffff87cff8,0x7e0000000024800,
 0x7e0000000044000,0x7e0000000060000,0x7e0000000060800,0x7e0000000064000,0x7e0000000064800,0x7e0000000068808,0x7e000000006c008,0x7e000000006c800,0x7ef81ffff87c7f8,0x7f781ffff87c7f8,0x7fb81ffff87c7f8,0x7fd81ffff87c7f8,0x7fe81ffff87c7f8,0x7ff01ffff87c7f8,0x7ff80001f87c078,0x7ff81ffff83c7f8,0x7ff81ffff83cff8,0x7ff81ffff85c7f8,0x7ff81ffff86c7f8,0x7ff81ffff8747f8,0x7ff81ffff878ff8,0x7ff81ffff87c7f8,0x7ff81ffff87cff8,0x800000000000000,0x1000000000000000,0x3000000000000000,0x3800000000000000,0x3800000000280000,0x7f800000000700000,0x7f800000000700800,0x93800000000000000,0xbf800000000700800,
 0xcf800000000200000,0xd7800000000200000,0xdf800000000200000,0xdf800000000280000,0xdf800000000300000,0xdf800000000700000,0xdf800000000700800,0xef800000000700800,0xf7800000000700800,0xfb800000000700800,0xfd800000000600000,0xfd800000000680000,0xfe800000000600000,0xff000000000600000,0xff000000000680000,0xff800000000300800,0xff800000000400000,0xff800000000500800,0xff800000000600000,0xff800000000680000,0xff800000000700000,0xff800000000700800,0x100000000000000000,0x200000000000000000,0x3ff800000000600000,0x3ff800000000680000,0x3ff800000000784000,0x3ff800000000784800,0x3fffe00000007ec008,0x3fffe00000007ec808,0x3fffff81ffffffc7f8,0x3fffff81ffffffcff8,
 0x5ff800000000600000,0x5ff800000000784000,0x5fffe00000007ec008,0x5fffff81ffffffc7f8,0x600000000000000000,0x6ff800000000680000,0x6ff800000000784000,0x6ff800000000784800,0x6fffe00000007ec008,0x6fffe00000007ec808,0x6fffff81ffffffc7f8,0x6fffff81ffffffcff8,0x700000000000000000,0x700000000000000800,0x700000000000480000,0x77f800000000780000,0x77f800000000780800,0x77f800000000784000,0x77f800000000784800,0x77ffe00000007ec008,0x77ffe00000007ec808,0x77ffff81ffffffc7f8,0x77ffff81ffffffcff8,0x793000000000000000,0x7bf800000000780800,0x7bf800000000784000,0x7bf800000000784800,0x7bffe00000007ec008,0x7bffe00000007ec808,0x7bffff81ffffffc7f8,0x7bffff81ffffffcff8,0x7df800000000780000,
 0x7df800000000784000,0x7df800000000784800,0x7dffe00000007ec008,0x7dffe00000007ec808,0x7dffff81ffffffc7f8,0x7dffff81ffffffcff8,0x7ef800000000780800,0x7ef800000000784000,0x7ef800000000784800,0x7effe00000007ec808,0x7effff81ffffffcff8,0x7f7800000000784000,0x7f7800000000784800,0x7f7fe00000007ec808,0x7f7fff81ffffffcff8,0x7fb800000000780800,0x7fb800000000784000,0x7fb800000000784800,0x7fbfe00000007ec808,0x7fbfff81ffffffcff8,0x7fd800000000784000,0x7fdfe00000007ec008,0x7fdfe00000007ec808,0x7fdfff81ffffffc7f8,0x7fdfff81ffffffcff8,0x7fe800000000784000,0x7fefe00000007ec808,0x7fefff81ffffffcff8,0x7ff000000000680000,0x7ff000000000784000,0x7ff7e00000007ec008,0x7ff7e00000007ec808,
 0x7ff7ff81ffffffc7f8,0x7ff7ff81ffffffcff8,0x7ff800000000280800,0x7ff800000000380000,0x7ff800000000384000,0x7ff800000000384800,0x7ff800000000580000,0x7ff800000000584000,0x7ff800000000584800,0x7ff800000000600000,0x7ff800000000600800,0x7ff800000000680000,0x7ff800000000684000,0x7ff800000000700800,0x7ff800000000780000,0x7ff800000000780800,0x7ff800000000784000,0x7ffbe00000007ec008,0x7ffbe00000007ec808,0x7ffbff81ffffffc7f8,0x7ffbff81ffffffcff8,0x7ffde00000007ec008,0x7ffde00000007ec808,0x7ffdff81ffffffc7f8,0x7ffdff81ffffffcff8,0x7ffee00000007ec008,0x7ffeff81ffffffc7f8,0x7fff600000007ec008,0x7fff600000007ec808,0x7fff7f81ffffffc7f8,0x7fff7f81ffffffcff8,0x7fffa00000007ec008,
 0x7fffa00000007ec808,0x7fffbf81ffffffc7f8,0x7fffbf81ffffffcff8,0x7fffc00000007ec008,0x7fffc00000007ec808,0x7fffdf81ffffffc7f8,0x7fffdf81ffffffcff8,0x7fffe00000003ec008,0x7fffe00000003ec808,0x7fffe00000005ec808,0x7fffe00000006ec808,0x7fffe00000007ac008,0x7fffe00000007ac808,0x7fffe00000007cc008,0x7fffe00000007e4008,0x7fffe00000007ec008,0x7fffe00000007ec800,0x7fffe00000007ec808,0x7fffe07e00007e7800,0x7fffe07e00007ef808,0x7fffef81ffffffc7f8,0x7ffff781ffffffc7f8,0x7ffffb81ffffffc7f8,0x7ffffd81ffffffc7f8,0x7ffffe81ffffffc7f8,0x7fffff01ffffffc7f8,0x7fffff8000007fc008,0x7fffff8000007fc028,0x7fffff8000007fc828,0x7fffff800003ffc068,0x7fffff80000fffc078,0x7fffff800017ffc078,
 0x7fffff80001bffc078,0x7fffff80001dffc078,0x7fffff80001effc078,0x7fffff80001f7fc078,0x7fffff80001fffc038,0x7fffff80001fffc058,0x7fffff80001fffc078,0x7fffff80001fffc878,0x7fffff80ffffffc7f8,0x7fffff817fffffc7f8,0x7fffff81bfffffc7f8,0x7fffff81dfffffc7f8,0x7fffff81efffffc7f8,0x7fffff81f7ffffc7f8,0x7fffff81fbffffc7f8,0x7fffff81fdffffc7f8,0x7fffff81feffffc7f8,0x7fffff81ff7fffc7f8,0x7fffff81ffbfffc7f8,0x7fffff81ffdfffc7f8,0x7fffff81ffefffc7f8,0x7fffff81fff7ffc7f8,0x7fffff81fffbffc7f8,0x7fffff81fffdffc7f8,0x7fffff81fffeffc7f8,0x7fffff81ffff7fc7f8,0x7fffff81ffffbfc7f8,0x7fffff81ffffbfcff8,0x7fffff81ffffdfcff8,0x7fffff81ffffefcff8,0x7fffff81fffffbc7f8,0x7fffff81fffffbcff8,
 0x7fffff81fffffdc7f8,0x7fffff81fffffec7f8,0x7fffff81ffffff47f8,0x7fffff81ffffffc3f8,0x7fffff81ffffffc5f8,0x7fffff81ffffffc6f8,0x7fffff81ffffffc7b8,0x7fffff81ffffffc7d8,0x7fffff81ffffffc7f8,0x7fffff81ffffffcff8,0x7ffffffffffffffff8]
def stateRows: List ℕ := [
 0x852f40001008036d095d8000201006d616c0000040200dbc4d9a000080401e28731c000100803750c628000201006e21ac6000040200dcc519c000080401e3000000001008019f12660000201007862ccf000040200f48040200e3ef001e90080401c6dd803d001008000000006f22ee3e3f237a00f50019e0087b2c0116,0x47a3c01c70000bd200000005c00002391a8d007180002f421d0e00e180005d94321801c20000bb08844003880001769188c007140002f3a150a00e080005d741a0c01bf0000baa84420038000017591e8f0071c0002f48bc5e000000005c7,0x180000000000000030000000000000006000000000000000c000000000000001a3d1e00e3ef85de9,0x2150a00e081041d7000000000000005a8844003880415f691a8d00718082cf423d1e00e38105de9,0xc261000000a60e5174ba0000014b9c93299400000299396894480000053f790dc6e000000a6de71a8d40000014d3cc361b00000029af9a8b45800000540798ea75000000a74e81cce60000014e5cf3b9dc0000029dba28a4500000053ff94fa7d000000a7cea1e4f20000014f1d23d9ec0000029eba68f478000005417a4000000000000040a3d1e000001505e9,0x6000000000000000c00000000000000180000000000000030000000000000006000000000000000c00000000000000191e8f001590282f4a3d1e002b20505e9,0x1f4fa0003908f9d40000000000000090773b8000e373b745168b0001c8e80f323d1e000392505e9,0x1b8dc00041a0dbce00000000000000e0653280010553272d1e8f00020e282f4a2d1600041bd01e6,0x9000000000000001200000000000000240000000000000048000000000000009000000000000001200000000000000240000000000000048000000000000009000000000000001200000000000000240000000000000048000000000000009000000000000001200000000000000240000000000000048000000000000009000000000000001200000000000000240000006d369b3f58000000000000009,0x5000000000000000a000000000000001400002680000002a4000000000000005000000000000000a,0xb0000000a60000000000000150000002c00000026c000005800000054800000b0000000a7,0x3ac0000cb6581998740000192c903328ef00003359a0666e2000006b3580cefbf80000d269019a67c000019cce0333cfb0000341a00668a2400006bb5c0cf0c2000000000001b18a00001afd7833c7160000361b0067a400000041e0e0c8b4580000d86c019e9,0x6800000000000000d000000000000001b166780377bb5b7a4000000000000006800000000000000d,0x4398e00623101dba00000000000001930b600016ab5076de2ccf00329940ef4c519c00643201de3,0x7b7dbedd71bf1ac0fd0e85f5a37fb601fa5d2bf74f117003f5bad807822ce2006c36104f4801ba0f000000105,0x3f82000d2691eda60000205068340e2aef08003359a6f66e2c10006c36104f4c482000d76ba03e1,0x11006cb6591f50002200bddeef57c000440177bbdd6f200088030180bf6080011006ab5588ee8002200b9dcee37400044016ab55a2d60008802dd6eb65bc0011006af578def0002200ae572b55e000440154aa54aac0008802c763b0d940011006a35185ed8002200a4d268f4b00044013d9ecee7e00088028743a15100011006c36191f48000000000000190,0x4c0001200000018693800240000002c5200004800000056c00000900000009b4a4001200000016d95000240000002e532000480000006266b8f006cb6591f54d71e00d86c323e9,0x4e3800b9dcee374000000000000026d2ebe8030180bf60a678c006cb6591f54cf1800d5eaf1bde,0x4ce8c00a4d268f4b000000000000031c14a7802c964b0d98298c006af578def62b1800d86c323e9,0x1500000000000000308d468038c1d167a000000000000000e000000000000001f,0x4422001c40b06bb4864300384160bf6000000000000000fa351a00e30743de8,0x61108800710321aed000000000000001b,0x2110800e00944bd641a0c01bf1188faa000000000000008400000000000001423d1e00e38a45de9,0x1100048000000000220009d1e8f0071c522af48000000000000028,0x8442003802512f580000000000000140000000000980027,0x198000045000000032000008800000000000000c000000000000001aa3d1e001b12505e9,0x3c9e40031219e3a47d3e80062463e7511e8f000d89282f48000000000000035,0x66000011400000000000001a9f4fa001a118f9d4,0x3900000000000000768b458007e474079800000000000001f0000000000000041,0x3b9dc00381e9dba27339800703a3973c000000000000020a2d16001f90101e6,0xecee77000f07a76e88000000000000041,
 0x1b0d80026934d7cd351a8004b259a7980000000000000150000000000000028a2d1600291bd01e6,0x4a0000098000000094000013d168b00148a680f30000000000000054,0x6c360009a4d35f34000000000000028000000027000004f,0x2c800005b00000005e00000be8f47800ce71417a40000000000000330000000000000057,0x32994005831993965d2e800b05a2e72400000000000003323d1e00339c505e9,0xbc000017cca6500188c664e58000000000000066,0x930000000000000122000000000000026800000000000004b80000980000000a7,0x120000000124000024000000025400000000000004c800000000000009a,0x24c00000000000004b0000094000000095,0x9e000000000000014000002900000002a4000000000000051800000000000009c,0x13a000000144000027400000027c00000000000005180000000000000a5,0x28000005080000005100000000000000a3,0x4519c006432165e3000000000000015a00000000000002ac00000000000005a00000000000000b1,0x8631400ac562ab710e638015eaf556ea28ce002cd66b2f180000000000000b4,0x2b40000000000000584398e0057abd5dba,0xb7000000000000017200000000000002f22ccf0032994c2f480000000000000c1,0x85b0000bf5fae36f095d80174ba5c6d4000000000000060c599e0061b0d85e9,0x2f216c0002fd7ebedb80000000000000c1,0x449c200d76ba03e100355a80000001f40068b400000003dc00006e37dbedd71c45c0d9d6eb601e0,0x7cb4c019dceb4b3eff6c0034ba56be9e24da006bb5cdbf080000dc6fb7dbae3,0x6ab500000003e800006e37dbedd71bfdb000d2e95afa7,0xe40000000f474b980193c9b9b2aec750032f97756662cf3006c36104f4c45e2f0d6eb5e5e0,0x394000000001dc007280000000039c00007800000007a459e600d86c1ebe9,0xec750032f977566400ed0000000007700000000000000f0,0x11895cae5777bbcaef32d96cb6f77b96df2678c006cb6591f5000000000000011b,0x8ccbc017fbfdfb031996002ed76bade000000000000008fcce6800d96cb23ea,0x12d96cb6f77b96df2352f005feff7ec0800000000000011f,0x4cf1800d5eaf1bde0000000000000244000000000000048400000000000009b4c80187000000189,0x9459c016ab55a6d72ab8002e773b95d24724006af578def0000125000000136,0x48800000000000009b4aae000b9dcee574,0x1368f5440155aad4eaf20ac802bb5dadd7e638c006af578def4c00184000000186,0x93000000000002c11d0000000000054000000000000009b4c71800d5eaf1bde,
 0x120ac802bb5dadd7e4c00000000000b00000000000000136,0x62b1800d86c323e9000000000000028200000000000004e400009b8000000c5d3b074dd4ea70ddc,0x9c4e8013e9f4f28138a3002954aa4533158c006c36191f4800015800000018b,0x5040000000000000ac5168c00a552a914c]
def adjRows: List ℕ := [
 0x68d599160c98901e486020c14083,0x210319346039b3a70108,0x3983214202,0x1b0a60302,0x14294e2d2264a251234228f203e04282,0xa4288425482c101,0x1e1084481,0x24109c109,0x1226e5d0f291a2972a0d72f5a3952c5634104,0x15aa1c0c10c,0x2a18b418d,0x3a76e49b670dc904200ca0c,0x18b0220c784,0x3008cc190,0x7b76c4c604,0x361ee4612,0x1bd7cf0b3f8300ac38908bc58f1860f,0x17850ca407e5818c,0x3f28f0195,0x452908a8c,0x1a3218385,0x3068286,0x64c05,0x1c3a14382,0x3a6c105,0x7029b,0x1f4020501,0x4078088,0x7c41e,0x234424508,0x428c409,0x89088,
 0x254c20589,0x4c90488,0x94424,0x295008588,0x4ea4402,0xa1388,0x2b583070d,0x58a868c,0xac62a,0x2f5c0c70c,0x5abc603,0xb968c,0x1062c8211,0x64c0804,0xc4230,0x46ad0191,0x66d4203,0xd1984,0x126ee0793,0x70d890f,0xdc7b6,0xf76e8613,0x72ec78c,0xe9c8f,0x147cf4196,0x78f8a03,0xf5e14,0x158104a16,0x82fca94,0x100a3f,0x14890ca97,0x8510a15,
 0x10e114,0xc8d1ca17,0x8f14614,0x118a45]
end FlatDurer.Cert
namespace FlatDurer.Cert
def readField (a o: ℕ) := Nat.land (Nat.shiftRight a o) 127
def fields71 (a o: ℕ) := vertB.filter (isSet (Nat.shiftRight a o))
def nsAt (x: ℕ): List ℕ :=
  let e := adjRows[x-3]?.getD 0
  ((List.range 32).map (fun i => readField e (7*i))).filterMap fun z =>
    if z = 0 then none else some (z-1)
def boundsAt (x y: ℕ): List (ℕ × ℕ) :=
  let n := (nsAt x).idxOf y
  let r := Nat.shiftRight (stateRows[x-3]?.getD 0) (63*n)
  ([0,3,4,7,11,14,19]: List ℕ).zipIdx.filterMap fun p =>
    let f := Nat.land 511 (Nat.shiftRight r (9*p.2))
    if f = 0 then none else some (p.1,masks[f-1]?.getD 0)

-- 除基本子句外，还可以限定经过的父边或子边，并在排除若干顶点后再剪枝。
inductive Label where
  | plain (t: Tag)
  | via (up: Bool) (x z w: ℕ)
  | excl (x y z: ℕ) (l: List ℕ)
def decodeLabel (n: ℕ): Label :=
  let x := readField n 4
  let y := readField n 11
  let z := readField n 18
  let b := readField n 25 == 1
  match Nat.land n 15 with
  | 0 => .plain (.acyc x y)
  | 1 => .plain (.alo x (nsAt x))
  | 2 => .plain (.amo x y z)
  | 3 => .plain (.ancI x y z b)
  | 4 => .plain (.ancR x y z)
  | 5 => .plain (.ancS x y)
  | 6 => .plain (.arcH x y)
  | 7 => .plain (.arcI x y z b)
  | 8 => .plain (.arcR x y z)
  | 9 => .plain (.edge x y (fields71 n 18) (fields71 n 89))
  | 10 => .plain (.hubP x)
  | 11 => .plain (.hubW x (fields71 n 11) (fields71 n 82))
  | 12 => .via false x y z
  | 13 => .via true x y z
  | _ => .excl x y z (fields71 n 25)
def Label.lits: Label → List ℕ
  | .plain t => gen t
  | .excl x y z ws => gen (.edge x y [z] ws)
  | .via up x z w =>
    let u := delB (tagMask vertB) w
    let sel := if up then (nsAt x).filter fun y => isSet (clip (boundsAt x y) u) z
      else (nsAt x).filter fun y => isSet u y && isSet (clip (boundsAt y x) u) z
    ln (vD z x) :: ((if w = 0 then [] else [lp (vD w x)]) ++
      sel.map fun v => lp (if up then vP x v else vP v x))
end FlatDurer.Cert
namespace FlatDurer.Cert
def makeP: ℕ → ℕ → List ℕ → Prog
  | 0,_,l => .one (l.headD 0)
  | n+1,i,l => let a := 2^n; Prog.pair (i+a) (makeP n i (l.take a)) (makeP n (i+a) (l.drop a))
def readP (p: Prog) (i: ℕ): ℕ :=
  Prog.rec (motive := fun _ => ℕ) id (fun m _ _ l r => cond (Nat.blt i m) l r) p
set_option maxHeartbeats 10000000 in
def seeds: Prog :=
 (.pair 2048 (.pair 1024 (.pair 512 (.pair 256 (.pair 128 (.pair 64 (.pair 32 (makeP 5 0 [0x148d0,0x90e0,0x18e0,0x1b0e0,0x1c0e0,0x1c8e0,0x1d0e0,0x1a910,0x1b110,0x7120,0x1a920,0x7130,0xa930,0xb130,0x1d930,0x1e930,0x1f930,0x20130,0x20930,0x21130,0x21930,0x22930,0x9950,0x1d950,0x9960,0x20960,0xc970,0xd9a0,0xe1a0,0xf1d0,0x39d0,0x7030])
 (makeP 5 32 [0x18030,0xf9e0,0x11200,0x4200,0x11210,0x12230,0x3a30,0x13a60,0x14270,0x3a70,0xc040,0xc840,0xe040,0x1840,0x15aa0,0x18af0,0x1b30,0x1bb50,0x1bb60,0x1cb80,0x2060,0x9bc0,0x1ebc0,0xa3e0,0xabe0,0x1fbe0,0x203e0,0xa3f0,0x21410,0xa420,0xb440,0x23440]))
 (.pair 96 (makeP 5 64 [0x5070,0xf070,0xf870,0x10870,0x12070,0x12870,0x2070,0x14070,0x4870,0xa1,0xb1,0xc1,0xd1,0xe1,0x101,0x111,0x121,0x131,0x141,0x151,0x161,0x171,0x191,0x1c1,0x1d1,0x31,0x1e1,0x1f1,0x201,0x211,0x221,0x231])
 (makeP 5 96 [0x241,0x251,0x261,0x271,0x41,0x281,0x291,0x2a1,0x2b1,0x2c1,0x2e1,0x2f1,0x311,0x341,0x351,0x361,0x371,0x381,0x391,0x3a1,0x3b1,0x61,0x3c1,0x3d1,0x3e1,0x3f1,0x401,0x411,0x421,0x431,0x441,0x451])))
 (.pair 192 (.pair 160 (makeP 5 128 [0x71,0x461,0x81,0x91,0x8d30a2,0xa560d2,0x4898e2,0xc98e2,0xd898e2,0x4818e2,0x587132,0xeca932,0xf0a932,0x54b132,0x562932,0xf22932,0xfe2932,0x20d18a3,0x29d18a3,0x2bd18a3,0x2c918a3,0x20d30a3,0x29130a3,0x2bd30a3,0x2c930a3,0x20c40a3,0x29040a3,0x2bc40a3,0x2c840a3,0x2f860b3,0x31060b3,0xb068b3])
 (makeP 5 160 [0x2f868b3,0x31068b3,0x2a470b3,0x2b070b3,0x3888b3,0x4888b3,0xc88b3,0x2a488b3,0x2b088b3,0x2a490b3,0x2b090b3,0x2a498b3,0x2b098b3,0x234a0b3,0x2a4a0b3,0x2a8a0b3,0x2b0a0b3,0x2b4a0b3,0x2a4b0b3,0x2b0b0b3,0x2a418b3,0x2b018b3,0x2f948b3,0x31148b3,0xa550b3,0x2f950b3,0x31150b3,0x2f958b3,0x31158b3,0x2f960b3,0x31160b3,0xb168b3]))
 (.pair 224 (makeP 5 192 [0x2f968b3,0x31168b3,0xb170b3,0x2f970b3,0x31170b3,0x2a5c0b3,0x2b1c0b3,0x2a5c8b3,0x2b1c8b3,0x2a620b3,0x2b220b3,0x2a628b3,0x2b228b3,0x2a860d3,0x2b148d3,0x2b548d3,0x2a960d3,0x2bc58e3,0x2c858e3,0x2bc78e3,0x2c878e3,0x2bc88e3,0x2c888e3,0x2bc90e3,0x2c890e3,0x5898e3,0x2bc98e3,0x2c898e3,0x2d498e3,0x2e098e3,0x2e498e3,0xf898e3])
 (makeP 5 224 [0xbc18e3,0xc818e3,0x49a8e3,0x2bda8e3,0x2c9a8e3,0x2bdb0e3,0x2c9b0e3,0xd5b0e3,0x2bdb8e3,0x2c9b8e3,0xd5b8e3,0x24dc0e3,0x2bdc0e3,0x2c9c0e3,0x2bdc8e3,0x2c9c8e3,0x2bdd0e3,0x2c9d0e3,0x2807903,0x2c07903,0x2d47903,0x2e47903,0x21c7903,0x2c97903,0x2cd7903,0x2d57903,0x2e57903,0x2c19103,0x2d59103,0x2e59103,0x2bc5913,0x2c85913]))))
 (.pair 384 (.pair 320 (.pair 288 (makeP 5 256 [0x389113,0x39a913,0x49a913,0x39b113,0x2bc5923,0x2c85923,0x2d45923,0x2d85923,0x2bc8923,0x2c88923,0x2d48923,0x2d88923,0x39a923,0x2bda923,0x2c9a923,0x2e1a923,0x2e5a923,0x39c123,0x2bdc123,0x2c9c123,0x2d5c123,0x2d9c123,0x2545933,0x2585933,0x2bc5933,0x2c85933,0x3045933,0x3085933,0x3105933,0xc7133,0xd47133,0xdc7133])
 (makeP 5 288 [0x254a133,0x258a133,0x2bca133,0x2c8a133,0x2eca133,0x2f8a133,0x258a933,0x2bca933,0x2c8a933,0xeca933,0xf0a933,0xf8a933,0x2f8a933,0x304a933,0x308a933,0x310a933,0x254b133,0x2bcb133,0x2c8b133,0x2ecb133,0x2f0b133,0x2f8b133,0x110b133,0x255d933,0x259d933,0x2bdd933,0x2c9d933,0x2f9d933,0x305d933,0x309d933,0x311d933,0x255e133]))
 (.pair 352 (makeP 5 320 [0x259e133,0x2bde133,0x2c9e133,0xede133,0x305e133,0x309e133,0x311e133,0x255e933,0x259e933,0x2bde933,0x2c9e933,0xede933,0xf1e933,0x305e933,0x309e933,0x311e933,0x259f133,0x2bdf133,0x2c9f133,0x305f133,0x309f133,0x311f133,0x255f933,0x259f933,0x2bdf933,0x2c9f933,0xf9f933,0x2f9f933,0x305f933,0x309f933,0x311f933,0x25a0133])
 (makeP 5 352 [0x2be0133,0x2ca0133,0xfa0133,0xfe0133,0x3060133,0x30a0133,0x3120133,0x2560933,0x5a0933,0x25a0933,0x2be0933,0x2ca0933,0x2ee0933,0x2fa0933,0x2561133,0x25a1133,0x2be1133,0x2ca1133,0x2ee1133,0x2fa1133,0x1061133,0x1121133,0x2561933,0x5a1933,0x25a1933,0x2be1933,0x2ca1933,0x2ee1933,0x2fa1933,0x1061933,0x2562133,0x2be2133])))
 (.pair 448 (.pair 416 (makeP 5 384 [0x2ca2133,0x2ee2133,0x2fa2133,0x2562933,0x2be2933,0x2ca2933,0x2ee2933,0x2fa2933,0x1122933,0x2563133,0x2be3133,0x2ca3133,0x2ee3133,0x2fa3133,0x1123133,0x2545943,0x2585943,0x2bc5943,0x2c85943,0x2ec5943,0x2f85943,0x3045943,0x3105943,0x55f143,0x55f943,0xf9f943,0x5a0943,0x5a1143,0x258a153,0x2bca153,0x2c8a153,0x2f8a153])
 (makeP 5 416 [0x2fca153,0x304a153,0x308a153,0x310a153,0x314a153,0x4dd953,0x259d953,0x2bdd953,0x2c9d953,0xf1d953,0x2f9d953,0x2fdd953,0x305d953,0x309d953,0x311d953,0x315d953,0x259f153,0x2bdf153,0x2c9f153,0x2f1f153,0x305f153,0x309f153,0x311f153,0x315f153,0x2545963,0x2bc5963,0x2c85963,0x2ec5963,0x2f05963,0x2f85963,0x3145963,0x254a163]))
 (.pair 480 (makeP 5 448 [0x2bca163,0x2c8a163,0x2eca163,0x2f0a163,0x2f8a163,0x314a163,0x4e0963,0x2560963,0x2be0963,0x2ca0963,0x2ee0963,0x2f20963,0x2fa0963,0x3160963,0x2562163,0x2be2163,0x2ca2163,0x2ee2163,0x2f22163,0x2fa2163,0x3062163,0x30a2163,0x2bc2973,0x2c82973,0x2bcb983,0x2c8b983,0x5cc983,0x2bcc983,0x2c8c983,0x2bc2983,0x2c82983,0x60b993])
 (makeP 5 480 [0x2bcb993,0x2c8b993,0x5cc193,0x10c193,0x2bcc193,0x2c8c193,0x602193,0x2bcd9a3,0x2c8d9a3,0x2bce1a3,0x2c8e1a3,0x6821b3,0x6cd1c3,0x2bcd1c3,0x2c8d1c3,0x68d9c3,0x2bcd9c3,0x2c8d9c3,0x6821c3,0x20cf1d3,0x2bcf1d3,0x2c8f1d3,0x20cf9d3,0x2bcf9d3,0x2c8f9d3,0x2bc5833,0x2c85833,0x2bc7033,0x2c87033,0x2807833,0x2d47833,0x2e47833])))))
 (.pair 768 (.pair 640 (.pair 576 (.pair 544 (makeP 5 512 [0x21c7833,0x2808033,0xbc8033,0xc88033,0x2d48033,0x2e48033,0x21c8033,0x388833,0x2bc8833,0x2c88833,0x2bc2033,0x142033,0x2c82033,0x2d57833,0x2e57833,0x2818033,0xbd8033,0x2d58033,0x2e58033,0x21d8033,0xbd8833,0x2d58833,0x2e58833,0x2bc2833,0x2c82833,0x2d59033,0x2e59033,0x2819833,0xc99833,0x2d59833,0x2e59833,0x21d9833])
 (makeP 5 544 [0xc9a033,0x2d5a033,0x2e5a033,0x20ce9e3,0x2bce9e3,0x2c8e9e3,0x74f9e3,0x20cf9e3,0x2bcf9e3,0x2c8f9e3,0x7439e3,0x20ce9f3,0x2bce9f3,0x2c8e9f3,0x74f1f3,0x20cf1f3,0x2bcf1f3,0x2c8f1f3,0x1cf1f3,0x7439f3,0x7839f3,0x20c4203,0x2bc4203,0x2c84203,0x20d0213,0x2bd0213,0x2c90213,0x20d1213,0x811213,0x2bd1213,0x2c91213,0x1d1213]))
 (.pair 608 (makeP 5 576 [0x20c4213,0x2bc4213,0x2c84213,0x20d0223,0x2bd0223,0x2c90223,0x20d2233,0x2bd2233,0x2c92233,0x20d2a33,0x2bd2a33,0x2c92a33,0x2744233,0x20c4233,0x2bc4233,0x2c84233,0x2751a43,0x2bd1a43,0x2c91a43,0x2752a43,0x8d2a43,0x2bd2a43,0x2c92a43,0x1d2a43,0x8c3a43,0x2744243,0x20c4243,0x2bc4243,0x2c84243,0x2751a53,0x20d1a53,0x911a53])
 (makeP 5 608 [0x2bd1a53,0x2c91a53,0x20d2253,0x8d2253,0x2bd2253,0x2c92253,0x1d2253,0x8c3a53,0x2753a63,0x20d3a63,0x2bd3a63,0x2c93a63,0x2754263,0x20d4263,0x2bd4263,0x2c94263,0x2753273,0x2bd3273,0x2c93273,0x2754273,0x994273,0x2bd4273,0x2c94273,0x983a73,0x228b843,0x274b843,0x278b843,0x280b843,0x284b843,0x28cb843,0x290b843,0x298b843])))
 (.pair 704 (.pair 672 (makeP 5 640 [0x29cb843,0x2bcb843,0x2c8b843,0x228c043,0x5cc043,0x274c043,0x278c043,0x280c043,0x284c043,0x28cc043,0x290c043,0x298c043,0x29cc043,0x2bcc043,0x2c8c043,0x228c843,0x5cc843,0x274c843,0x278c843,0x280c843,0x284c843,0x28cc843,0x290c843,0x298c843,0x29cc843,0x2bcc843,0x2c8c843,0x228d043,0x274d043,0x278d043,0x280d043,0x284d043])
 (makeP 5 672 [0x28cd043,0x290d043,0x298d043,0x29cd043,0x2bcd043,0x2c8d043,0x228d843,0x274d843,0x278d843,0x280d843,0x284d843,0x28cd843,0x290d843,0x298d843,0x29cd843,0x2bcd843,0x2c8d843,0x228e043,0x68e043,0x6ce043,0x274e043,0x278e043,0x280e043,0x284e043,0x28ce043,0x290e043,0x298e043,0x29ce043,0x2bce043,0x2c8e043,0x2281843,0x2741843]))
 (.pair 736 (makeP 5 704 [0x2781843,0x2801843,0x2841843,0x28c1843,0x2901843,0x2981843,0x29c1843,0x21c1843,0x2282843,0x2742843,0x2782843,0x2802843,0x2842843,0x28c2843,0x2902843,0x2982843,0x29c2843,0x2bc2843,0x2c82843,0x2283043,0x5c3043,0x683043,0x2743043,0x2783043,0x2803043,0x2843043,0x28c3043,0x2903043,0x2983043,0x29c3043,0x2bc3043,0x2c83043])
 (makeP 5 736 [0x25c3843,0x2603843,0x2683843,0x26c3843,0x2183843,0x2753283,0x9d3283,0x2bd3283,0x2c93283,0x2753a83,0x20d3a83,0x993a83,0x2bd3a83,0x2c93a83,0x1d3a83,0x983a83,0x9c3a83,0xa55aa3,0xa94ab3,0xb562e3,0x2d47af3,0x2e47af3,0x2807b03,0x2d47b03,0x2e47b03,0x21c7b03,0x2d57b03,0x2e57b03,0xbd8b03,0x2d58b03,0x2e58b03,0xc01b13]))))
 (.pair 896 (.pair 832 (.pair 800 (makeP 5 768 [0xc17b13,0x2d57b13,0x2e57b13,0x2d59333,0x2e59333,0xc9a333,0x2d5a333,0x2e5a333,0xcc1b43,0xcd9343,0x2d59343,0x2e59343,0x2bc8b53,0x2c88b53,0x389353,0x449353,0x39b353,0x2bdb353,0x2c9b353,0x39bb53,0x2bdbb53,0x2c9bb53,0x2bc8b63,0x2c88b63,0xd48b63,0x39ab63,0x45ab63,0x2bdab63,0x2c9ab63,0x39bb63,0x45bb63,0x2bdbb63])
 (makeP 5 800 [0x2c9bb63,0xd5bb63,0x39ab73,0x45ab73,0x2bdab73,0x2c9ab73,0xd9ab73,0x39b373,0x2bdb373,0x2c9b373,0xd5b373,0x24c5b83,0x2bc5b83,0x2c85b83,0x389383,0x39cb83,0x2bdcb83,0x2c9cb83,0x39d383,0x2bdd383,0x2c9d383,0x2bc5b93,0x2c85b93,0x39c393,0x2bdc393,0x2c9c393,0x39d393,0x2bdd393,0x2c9d393,0x39c3a3,0x2bdc3a3,0x2c9c3a3]))
 (.pair 864 (makeP 5 832 [0xe5c3a3,0x39cba3,0x2bdcba3,0x2c9cba3,0xe1cba3,0x258abb3,0x314abb3,0x4de3b3,0x259e3b3,0x2bde3b3,0x2c9e3b3,0x2f9e3b3,0x2fde3b3,0x315e3b3,0x4debb3,0x259ebb3,0x2bdebb3,0x2c9ebb3,0xf1ebb3,0x2f9ebb3,0x2fdebb3,0x315ebb3,0x268b863,0x26cb863,0x2bcb863,0x2c8b863,0x260d063,0x2bcd063,0x2c8d063,0x2602863,0x2bc2863,0x2c82863])
 (makeP 5 864 [0x255dbc3,0x259dbc3,0x2bddbc3,0x2c9dbc3,0x305dbc3,0x309dbc3,0x311dbc3,0x315dbc3,0x255ebc3,0x259ebc3,0x2bdebc3,0x2c9ebc3,0xedebc3,0x305ebc3,0x309ebc3,0x311ebc3,0x315ebc3,0xf09bd3,0x255dbd3,0x259dbd3,0x2bddbd3,0x2c9dbd3,0xf1dbd3,0x305dbd3,0x309dbd3,0x311dbd3,0x315dbd3,0x4de3d3,0x259e3d3,0x2bde3d3,0x2c9e3d3,0x2f9e3d3])))
 (.pair 960 (.pair 928 (makeP 5 896 [0x2fde3d3,0x315e3d3,0x258a3e3,0x2bca3e3,0x2c8a3e3,0x2f0a3e3,0x304a3e3,0x308a3e3,0x310a3e3,0x314a3e3,0x258abe3,0x314abe3,0x259fbe3,0x2f1fbe3,0x315fbe3,0x25a03e3,0x2f203e3,0x31603e3,0x254a3f3,0x258a3f3,0x2bca3f3,0x2c8a3f3,0x2f0a3f3,0x2f8a3f3,0x304a3f3,0x308a3f3,0x310a3f3,0x314a3f3,0x55f3f3,0x259f3f3,0x2bdf3f3,0x2c9f3f3])
 (makeP 5 928 [0x2f1f3f3,0x305f3f3,0x309f3f3,0x311f3f3,0x315f3f3,0x4e03f3,0x5603f3,0x25a03f3,0x2be03f3,0x2ca03f3,0x2f203f3,0xfa03f3,0x30603f3,0x30a03f3,0x31203f3,0x31603f3,0x55f403,0x259f403,0x2bdf403,0x2c9f403,0x2f1f403,0xfdf403,0x305f403,0x309f403,0x311f403,0x315f403,0x4dfc03,0x259fc03,0x2f1fc03,0xf9fc03,0x315fc03,0x254a413]))
 (.pair 992 (makeP 5 960 [0x258a413,0x2bca413,0x2c8a413,0x2eca413,0x2f0a413,0x2f8a413,0x314a413,0x4cb413,0x254b413,0x2bcb413,0x2c8b413,0x2f0b413,0x2f8b413,0x110b413,0x4e1413,0x2561413,0x25a1413,0x2be1413,0x2ca1413,0x2ee1413,0x2f21413,0x2fa1413,0x3161413,0x4e1c13,0x2561c13,0x25a1c13,0x2be1c13,0x2ca1c13,0x2ee1c13,0x2f21c13,0x2fa1c13,0x3161c13])
 (makeP 5 992 [0x254a423,0x258a423,0x2bca423,0x2c8a423,0x2eca423,0x2f0a423,0x2f8a423,0x2fca423,0x314a423,0x4e0c23,0x2560c23,0x5a0c23,0x25a0c23,0x2be0c23,0x2ca0c23,0x2ee0c23,0x2f20c23,0x2fa0c23,0x2fe0c23,0x1120c23,0x3160c23,0x4e1c23,0x2561c23,0x5a1c23,0x25a1c23,0x2be1c23,0x2ca1c23,0x2ee1c23,0x2f21c23,0x2fa1c23,0x2fe1c23,0x1061c23]))))))
 (.pair 1536 (.pair 1280 (.pair 1152 (.pair 1088 (.pair 1056 (makeP 5 1024 [0x1121c23,0x3161c23,0x4e0c33,0x2560c33,0x5a0c33,0x25a0c33,0x2be0c33,0x2ca0c33,0x2ee0c33,0x2f20c33,0x2fa0c33,0x2fe0c33,0x10a0c33,0x1120c33,0x3160c33,0x4e1433,0x2561433,0x5a1433,0x25a1433,0x2be1433,0x2ca1433,0x2ee1433,0x2f21433,0x2fa1433,0x2fe1433,0x1061433,0x3161433,0x2545c43,0x2bc5c43,0x2c85c43,0x2ec5c43,0x2f85c43])
 (makeP 5 1056 [0x2545c53,0x2bc5c53,0x2c85c53,0x2ec5c53,0x2f85c53,0x2562453,0x2be2453,0x2ca2453,0x2ee2453,0x2fa2453,0x4e3453,0x2563453,0x2be3453,0x2ca3453,0x2ee3453,0x2fa3453,0x1123453,0x2745073,0x20c5073,0x2785073,0x2805073,0x2845073,0x8c5073,0x985073,0x2bc5073,0x2c85073,0x20ce873,0x28ce873,0x298e873,0x29ce873,0x2bce873,0x2c8e873]))
 (.pair 1120 (makeP 5 1088 [0x74f073,0x20cf073,0x28cf073,0x298f073,0x29cf073,0x2bcf073,0x2c8f073,0x74f873,0x20cf873,0x28cf873,0x298f873,0x29cf873,0x2bcf873,0x2c8f873,0x20d0073,0x28d0073,0x2990073,0x29d0073,0x2bd0073,0x2c90073,0x20d0873,0x810873,0x28d0873,0x2910873,0x2990873,0x29d0873,0x2bd0873,0x2c90873,0x20d1073,0x811073,0x28d1073,0x2991073])
 (makeP 5 1120 [0x29d1073,0x2bd1073,0x2c91073,0x2751873,0x20d1873,0x2791873,0x2811873,0x2bd1873,0x2c91873,0x2752073,0x2792073,0x2812073,0x8d2073,0x2bd2073,0x2c92073,0x2752873,0x20d2873,0x2792873,0x2812873,0x8d2873,0x2bd2873,0x2c92873,0x2753073,0x2793073,0x2813073,0x2bd3073,0x2c93073,0x2753873,0x2793873,0x2813873,0x993873,0x2bd3873])))
 (.pair 1216 (.pair 1184 (makeP 5 1152 [0x2c93873,0x682073,0x6c2073,0x2754073,0x2794073,0x2814073,0x994073,0x2bd4073,0x2c94073,0x2744073,0x20c4073,0x2784073,0x2804073,0x2bc4073,0x2c84073,0x2284873,0x744873,0x20c4873,0x804873,0x28c4873,0x2904873,0x2984873,0x29c4873,0x2bc4873,0x2c84873,0x2562463,0x2be2463,0x2ca2463,0x2ee2463,0x2fa2463,0x1162463,0x20ce893])
 (makeP 5 1184 [0x280e893,0x284e893,0x2bce893,0x2c8e893,0x20d0093,0x2790093,0x2bd0093,0x2c90093,0x20c4093,0x2844093,0x2bc4093,0x2c84093,0xc08a4,0x9008a4,0xbc08a4,0xc808a4,0x3408b4,0x4408b4,0x4c08b4,0x5008b4,0x5408b4,0x5808b4,0xa808b4,0xb408b4,0xd408b4,0xd808b4,0xec08b4,0xf008b4,0xf808b4,0xfc08b4,0x10408b4,0x10808b4]))
 (.pair 1248 (makeP 5 1216 [0x11008b4,0x11408b4,0xf810b4,0x11010b4,0xa810d4,0xbc10e4,0xc810e4,0x8010f4,0xc810f4,0xd410f4,0xe410f4,0x1c10f4,0x801104,0xc01104,0xd41104,0xe41104,0x1c1104,0x541134,0x581134,0xbc1134,0xc81134,0xec1134,0xf81134,0x541144,0x581144,0xbc1144,0xc81144,0xec1144,0xf01144,0xf81144,0xfc1144,0x1041144])
 (makeP 5 1248 [0x1101144,0x581154,0xbc1154,0xc81154,0xf81154,0xfc1154,0x1041154,0x1081154,0x1101154,0x1141154,0xbc09a4,0xc809a4,0xbc09b4,0xc809b4,0xc01d4,0xbc01d4,0xc801d4,0x280034,0x380034,0x5c0034,0x600034,0x680034,0x6c0034,0x740034,0x780034,0x800034,0x840034,0x8c0034,0x900034,0x980034,0x9c0034,0xbc0034]))))
 (.pair 1408 (.pair 1344 (.pair 1312 (makeP 5 1280 [0xc80034,0xd40034,0xe40034,0x180034,0x1c0034,0xbc0834,0xc80834,0x801034,0xbc1034,0xc81034,0xd41034,0xe41034,0x1c1034,0xc01e4,0xbc01e4,0xc801e4,0x740a64,0xc0a64,0xbc0a64,0xc80a64,0x740a74,0xc0a74,0xbc0a74,0xc80a74,0x280044,0x740044,0x780044,0x800044,0x840044,0x8c0044,0x900044,0x980044])
 (makeP 5 1312 [0x9c0044,0xbc0044,0xc80044,0x280844,0x740844,0x780844,0x800844,0x840844,0x8c0844,0x900844,0x980844,0x9c0844,0xbc0844,0xc80844,0xbc0854,0xc80854,0xd41324,0xe41324,0x801334,0xd41334,0xe41334,0x1c1334,0x5413b4,0x5813b4,0xbc13b4,0xc813b4,0xf813b4,0xfc13b4,0x10413b4,0x10813b4,0x11013b4,0x11413b4]))
 (.pair 1376 (makeP 5 1344 [0x600864,0xbc0864,0xc80864,0x5413c4,0x5813c4,0xbc13c4,0xc813c4,0xf813c4,0xfc13c4,0x10413c4,0x10813c4,0x11013c4,0x11413c4,0x740074,0xc0074,0x780074,0x800074,0xbc0074,0xc80074,0x740874,0xc0874,0x780874,0x800874,0xbc0874,0xc80874,0x740084,0xc0084,0x780084,0xbc0084,0xc80084,0x740884,0xc0884])
 (makeP 5 1376 [0x780884,0xbc0884,0xc80884,0xc0094,0x840094,0xbc0094,0xc80094,0x118a5,0x130a5,0x38a5,0x40a5,0x160b5,0x168b5,0x170b5,0x68c5,0x148c5,0x150c5,0x58d5,0x60d5,0x160d5,0x58e5,0x78e5,0x88e5,0x90e5,0x98e5,0x18e5,0x1a8e5,0x1b8e5,0x7905,0x17905,0x19105,0x5915])))
 (.pair 1472 (.pair 1440 (makeP 5 1408 [0x7115,0x9115,0x1915,0x1a915,0x5925,0x7125,0x8925,0x5935,0x7135,0xa135,0xa935,0xb135,0x1d935,0x1e135,0x1f135,0x20935,0x21135,0x22135,0x23135,0x5945,0x9945,0xa945,0xb145,0x1f945,0x9955,0xa155,0x1d955,0x1f155,0x5965,0x9965,0xa165,0x22165])
 (makeP 5 1440 [0xc175,0x2175,0x2975,0x3175,0xb985,0x2185,0x2985,0xb995,0xc195,0x2195,0xd9a5,0x31a5,0x21b5,0xd1c5,0xd9c5,0x21c5,0x49d5,0x7835,0x8035,0x8835,0x2035,0x17835,0x18035,0x18835,0x2835,0x19035,0x19835,0x1a035,0xe9e5,0x39e5,0xe9f5,0xf1f5]))
 (.pair 1504 (makeP 5 1472 [0x39f5,0x3a05,0x4205,0x4a05,0x10215,0x3a15,0x4215,0x10225,0x10a25,0x3a25,0x5235,0x12235,0x3a35,0x4235,0x11a45,0x3a45,0x4245,0x11a55,0x12255,0x3a55,0x5265,0x13a65,0x13275,0x3a75,0xb845,0xc045,0xd045,0xd845,0x2845,0x3045,0x3845,0x13285])
 (makeP 5 1504 [0x13a85,0x3a85,0x5a95,0x6295,0x6a95,0x15295,0x5aa5,0x62a5,0x14aa5,0x5ab5,0x14ab5,0x152b5,0x6ac5,0x16ac5,0x5ad5,0x162d5,0x5ae5,0x162e5,0x16ae5,0x7af5,0x82f5,0x182f5,0x7b05,0x1b05,0x17b05,0x17b15,0x18315,0x8325,0x19b25,0x19335,0x19345,0x19b45])))))
 (.pair 1792 (.pair 1664 (.pair 1600 (.pair 1568 (makeP 5 1536 [0x7355,0x8b55,0x9355,0x1b355,0x7365,0x8b65,0x1ab65,0x7375,0x1ab75,0x1b375,0x5b85,0x7385,0x9385,0x1cb85,0x5b95,0x7395,0x1c395,0x73a5,0x1c3a5,0x1cba5,0x9bb5,0xabb5,0x1e3b5,0x1ebb5,0xb865,0xd065,0x2065,0x2865,0x9bc5,0x1dbc5,0x9bd5,0x1dbd5])
 (makeP 5 1568 [0x1e3d5,0x9be5,0xa3e5,0xabe5,0x1fbe5,0x9bf5,0xa3f5,0x1f3f5,0x9c05,0x1f405,0x1fc05,0x9c15,0xa415,0xb415,0x21415,0x9c25,0xa425,0x20c25,0x9c35,0x20c35,0x21435,0x5c45,0x9c45,0xb445,0x22c45,0x5c55,0x9c55,0x22455,0xe875,0xf075,0x10075,0x11075]))
 (.pair 1632 (makeP 5 1600 [0x11875,0x12075,0x13075,0x13875,0x2075,0x4075,0x9c65,0x22465,0x22c65,0xe895,0x10095,0x3895,0x4095,0x7016,0x2016,0x7026,0x8026,0x2026,0x17826,0x18026,0x18826,0x19826,0x1a026,0x2305817,0x2345817,0x2a45817,0x2a85817,0x2ac5817,0x2b05817,0x2b45817,0x2b85817,0x22c6017])
 (makeP 5 1632 [0x2346017,0x2a46017,0x2a86017,0x22c6817,0x2306817,0x2a46817,0x2b06817,0x389817,0x22d4817,0x2314817,0x2354817,0x2a94817,0x2ad4817,0x22d5017,0x2315017,0x2a55017,0x2ad5017,0x22d5817,0x2a55817,0x2a95817,0x22d6017,0x2b56017,0x2b96017,0x22d6817,0x2b16817,0x2b96817,0x22d7017,0x2b17017,0x2b57017,0x103817,0x28c5027,0x2985027])))
 (.pair 1728 (.pair 1696 (makeP 5 1664 [0x21c5027,0x2205027,0x22c7027,0x23c7027,0x2447027,0x2487027,0x2d47027,0x2d87027,0x2dc7027,0x2e07027,0x2e47027,0x2e87027,0x22c8827,0x22c9027,0x2449027,0x2d49027,0x2e09027,0x22c9827,0x2389827,0x2509827,0x2549827,0x2589827,0x2ec9827,0x2f09827,0x2f49827,0x2f89827,0x2fc9827,0x3009827,0x3049827,0x3089827,0x30c9827,0x3109827])
 (makeP 5 1696 [0x3149827,0x3189827,0x22ca027,0x24ca027,0x254a027,0x258a027,0x2f8a027,0x2fca027,0x304a027,0x308a027,0x24ca827,0x250a827,0x2eca827,0x2f8a827,0x22cb027,0x24cb027,0x250b027,0x304b027,0x310b027,0x214b827,0x25cc027,0x264c027,0x214c027,0x25cc827,0x260c827,0x26cd027,0x270d027,0x268e027,0x26ce027,0x278e827,0x27ce827,0x21ce827]))
 (.pair 1760 (makeP 5 1728 [0x224e827,0x274f027,0x27cf027,0x21cf027,0x274f827,0x278f827,0x21cf827,0x2850027,0x2890027,0x21d0027,0x2210027,0x2250027,0x2810827,0x2890827,0x21d0827,0x2210827,0x2811027,0x2851027,0x21d1027,0x2291827,0x2911827,0x2951827,0x21d1827,0x2211827,0x28d2027,0x2952027,0x21d2027,0x2212027,0x28d2827,0x2912827,0x21d2827,0x2293027])
 (makeP 5 1760 [0x29d3027,0x2a13027,0x21d3027,0x2993827,0x2a13827,0x21d3827,0x25c2027,0x2602027,0x2642027,0x2682027,0x26c2027,0x2702027,0x2142027,0x2182027,0x2994027,0x29d4027,0x21d4027,0xcd9027,0xc9a027,0xcda027,0x245a827,0x2d9a827,0x2dda827,0x245b027,0x2d5b027,0x2ddb027,0x2d5b827,0x2d9b827,0x22dc027,0x2e5c027,0x2e9c027,0x22dc827]))))
 (.pair 1920 (.pair 1856 (.pair 1824 (makeP 5 1792 [0x2e1c827,0x2e9c827,0x2e1d027,0x2e5d027,0x24dd827,0x255d827,0x2f1d827,0x2f5d827,0x25c3027,0x2683027,0x2143027,0x24de027,0x2ede027,0x2f5e027,0x24de827,0x2ede827,0x2f1e827,0x24df027,0x251f027,0x255f027,0x2fdf027,0x301f027,0x24df827,0x251f827,0x2f9f827,0x301f827,0x24e0027,0x2fa0027,0x2fe0027,0x24e0827,0x2520827,0x25a0827])
 (makeP 5 1824 [0x30a0827,0x30e0827,0x24e1027,0x2521027,0x3061027,0x30e1027,0x24e1827,0x3061827,0x30a1827,0x22e2027,0x24e2027,0x25a2027,0x3162027,0x31a2027,0x22e2827,0x24e2827,0x3122827,0x31a2827,0x2283827,0x2743827,0x2783827,0x27c3827,0x2803827,0x2843827,0x2883827,0x28c3827,0x2903827,0x2943827,0x2983827,0x29c3827,0x2103827,0x2a03827]))
 (.pair 1888 (makeP 5 1856 [0x2203827,0x2243827,0x24e3027,0x3123027,0x3163027,0x2284027,0x2804027,0x2844027,0x28c4027,0x2904027,0x21c4027,0x2244027,0x2744827,0x2804827,0x21c4827,0x2204827,0x45818,0x85818,0x46018,0x86018,0x86818,0x96018,0x96818,0x45028,0x45828,0x87028,0x87828,0x89828,0x8a028,0x8a828,0x4d028,0x4d828])
 (makeP 5 1888 [0xe828,0xf028,0x53028,0x53828,0x2028,0x42028,0x42828,0x9d828,0x43028,0x9e028,0x3828,0x43828,0x4028,0x44028,0x4828,0x200098e9,0x10d498ee,0x10dc98ee,0x10e098ee,0x10e498ee,0x10e898ee,0x400000000009c8010ec115e,0x2400000000009c8010f8115e,0x400c00096439d8ff0002000000000000000a159,0x2400c00096439d8ff0010000000000000000a159,0x2400000000009c8010f9d95e,0x400000000009c8010edf15e,0x90c000b6435d8ff00800000000000000005969,0x90c00096435d8ff04000000000000000005969,0x1c801104a16e,0x90c000b6435d8ff00800000000000000022169,0xa064297e])))
 (.pair 1984 (.pair 1952 (makeP 5 1920 [0xa064298e,0xa07009ae,0xa07009be,0x5007c01de,0x3fe00001e007cf1de,0x20049d9,0x5007c01ee,0x1c00004000000000010000000010a09,0x50088420e,0x50088421e,0x10000000000000000002005239,0x90094423e,0x90094424e,0x900a00a6e,0x10001c526e,0x900a00a7e,0x5000ac629e,0x5000ac62ae,0x5000b812ce,0x5000b812de,0x20010c47afe,0x10000c82fe,0x20010c47b0e,0x20010d0132e,0x20010d0133e,0x3ffdf088ff00002000000000000008b59,0x88000dc8b6e,0x88000e85b8e,0x88000e85b9e,0x500000f413be,0x20abb9,0xff87df03ffdfdf8ff000800000000000000013c9])
 (makeP 5 1952 [0xfc07cf03ffdfdf8ff0040000000000000000a3e9,0x2010004cabee,0xfc07cf03ffdfdf8ff0040000000000000000a3f9,0x9000010ca41e,0x2010004cb41e,0x9000010ca42e,0x900001185c4e,0x1ff7df03ffdfdf8ff10000000000000000005c59,0x1a,0xba,0xea,0xfa,0x10a,0x11a,0x4a,0x2fa,0x30a,0x31a,0x5a,0x32a,0x33a,0x34a,0xe0000000000000004004001b,0xff6000037d81e01e000000000000000800002b,0xff600003fd81e01e000000040000000000002b,0xff600003fd81e01e000000080000000000002b,0x1ffe00007ff81e01e000000100000000000002b,0x1ffe00007ff81e01e000000800000000000002b,0x38ac,0x58dc,0x190c,0x591c]))
 (.pair 2016 (makeP 5 1984 [0x713c,0x995c,0x195c,0x196c,0x19ac,0x203c,0x131ec,0x21ec,0x3a1c,0x227c,0x184c,0x5aac,0x14acc,0x5adc,0x1b0c,0x1930c,0x1b3c,0x17b3c,0x9b8c,0x1ab8c,0x5bbc,0x5bfc,0x83fc,0x1bfc,0x223fc,0x5c1c,0x545c,0x745c,0x7c5c,0x845c,0x8c5c,0x945c])
 (makeP 5 2016 [0x9c5c,0xa45c,0xbc5c,0xc45c,0xcc5c,0xd45c,0xdc5c,0xec5c,0x1c5c,0xf45c,0xfc5c,0x1045c,0x10c5c,0x1145c,0x11c5c,0x1245c,0x12c5c,0x1345c,0x13c5c,0x245c,0x1445c,0x17c5c,0x1845c,0x18c5c,0x2c5c,0x1945c,0x19c5c,0x1ac5c,0x1b45c,0x1bc5c,0x1c45c,0x1cc5c])))))))
 (.pair 2560 (.pair 2304 (.pair 2176 (.pair 2112 (.pair 2080 (makeP 5 2048 [0x345c,0x3c5c,0x445c,0x4c5c,0x207c,0x389c,0x2c18ec,0x2c712c,0xc594c,0x2c715c,0x4cb15c,0x4e095c,0x2c716c,0x2c896c,0x2c916c,0x2c996c,0x2c196c,0x10317c,0x1c49dc,0x1c4a0c,0x1c523c,0x103a4c,0x1c526c,0x2c6a9c,0xc82fc,0x2c736c,0x2dc36c,0x4cabbc,0x2c73cc,0x2c9bcc,0x2ca3cc,0x2c1bcc])
 (makeP 5 2080 [0x2d93cc,0x2e23cc,0x2e2bcc,0x2e33cc,0x2c73fc,0x2c9bfc,0x4ca3fc,0x2cb3fc,0x2e0bfc,0x2e2bfc,0x2e33fc,0x4cb44c,0xcb8ad,0xcc0ad,0xcc8ad,0xcd0ad,0xcd8ad,0xce0ad,0xc28ad,0xc30ad,0x1048ad,0xc515d,0xc795d,0x4c895d,0x4c915d,0xcb95d,0xcc15d,0xce95d,0xd015d,0xd095d,0xd195d,0xd315d]))
 (.pair 2144 (makeP 5 2112 [0xc215d,0xc295d,0xda95d,0xdb15d,0xc315d,0x4e215d,0xc395d,0xc415d,0xc495d,0x4c516d,0x4c716d,0x4c796d,0x4cb96d,0x4cc16d,0x4ce96d,0x4d016d,0x4d096d,0x4d196d,0x39216d,0x4d316d,0x4c216d,0x4c296d,0x4da96d,0x4db16d,0x4c316d,0x4c396d,0x4c416d,0x4c496d,0xc397d,0xcd18d,0xc398d,0x10b9ad])
 (makeP 5 2144 [0xc39ad,0xcb9bd,0xc39bd,0x1051dd,0xcb9dd,0xcc1dd,0xcc9dd,0xcd1dd,0xcd9dd,0xce1dd,0x1d01dd,0x1d09dd,0x1d11dd,0x1119dd,0x1d21dd,0x1129dd,0x1d31dd,0x1139dd,0x1141dd,0xc29dd,0xc31dd,0x1c41dd,0x1051ed,0xcb9ed,0xcc1ed,0xcc9ed,0xcd1ed,0xcd9ed,0xce1ed,0x1d01ed,0x1119ed,0x1121ed])))
 (.pair 2240 (.pair 2208 (makeP 5 2176 [0x1129ed,0x1139ed,0x1141ed,0xc29ed,0xc31ed,0x10520d,0xcba0d,0xcc20d,0xcca0d,0xcd20d,0xcda0d,0xce20d,0x1cea0d,0x1cf20d,0x1cfa0d,0x111a0d,0x11220d,0x112a0d,0x11320d,0x113a0d,0x11420d,0xc2a0d,0xc320d,0x10521d,0xcba1d,0xcc21d,0xcca1d,0xcd21d,0xcda1d,0xce21d,0x10ea1d,0x1c221d])
 (makeP 5 2208 [0xc2a1d,0xc321d,0xcba3d,0xcc23d,0xcca3d,0xcd23d,0xcda3d,0xce23d,0x10ea3d,0x10f23d,0x10fa3d,0x11023d,0x110a3d,0x11123d,0xc2a3d,0xc323d,0x104a3d,0xcba4d,0xcc24d,0xcca4d,0xcd24d,0xcda4d,0xce24d,0x110a4d,0x11324d,0xc2a4d,0xc324d,0x104a4d,0xcba6d,0xcc26d,0xcca6d,0xcd26d]))
 (.pair 2272 (makeP 5 2240 [0xcda6d,0xce26d,0x10ea6d,0x10f26d,0x10fa6d,0x11026d,0x110a6d,0x11126d,0xc2a6d,0xc326d,0x104a6d,0xcba7d,0xcc27d,0xcca7d,0xcd27d,0xcda7d,0xce27d,0x10ea7d,0x10f27d,0x10fa7d,0x11027d,0x110a7d,0x11127d,0x1d1a7d,0xc2a7d,0xc327d,0x104a7d,0x1c72fd,0x1c22fd,0x1c732d,0x1c232d,0xd7b2d])
 (makeP 5 2272 [0xc535d,0xc9b5d,0xcbb5d,0xcc35d,0xccb5d,0xcd35d,0xcdb5d,0xceb5d,0xcf35d,0xcfb5d,0xd035d,0xd0b5d,0xd135d,0xd1b5d,0xd235d,0xd2b5d,0xd335d,0xd3b5d,0xc235d,0xd435d,0xc2b5d,0x39c35d,0xc335d,0xc3b5d,0xc435d,0xc4b5d,0xc9b9d,0x39ab9d,0x4c5bbd,0xc386d,0x4c53cd,0x4c5bcd]))))
 (.pair 2432 (.pair 2368 (.pair 2336 (makeP 5 2304 [0x4c7bcd,0x4c83cd,0x4c8bcd,0x4c93cd,0x4cbbcd,0x4cc3cd,0x4ccbcd,0x4cd3cd,0x4cdbcd,0x4cebcd,0x4cf3cd,0x4cfbcd,0x4d03cd,0x4d0bcd,0x4d13cd,0x4d1bcd,0x4d23cd,0x4d2bcd,0x4d33cd,0x4d3bcd,0x4c23cd,0x4d43cd,0x4d7bcd,0x4d83cd,0x4d8bcd,0x4c2bcd,0x4d9bcd,0x4dabcd,0x4db3cd,0x4dbbcd,0x4dc3cd,0x4dcbcd])
 (makeP 5 2336 [0x4c33cd,0x4c3bcd,0x4c43cd,0x4c4bcd,0x4c53ed,0x4c73ed,0x4c7bed,0x4c83ed,0x4c8bed,0x4c93ed,0x4cbbed,0x4cc3ed,0x4ccbed,0x4cd3ed,0x4cdbed,0x4cebed,0x4c1bed,0x4cf3ed,0x4cfbed,0x4d03ed,0x4d0bed,0x4d13ed,0x4d1bed,0x4d23ed,0x4d2bed,0x4d33ed,0x4d3bed,0x4c23ed,0x4d43ed,0x4d7bed,0x4d83ed,0x4d8bed]))
 (.pair 2400 (makeP 5 2368 [0x4c2bed,0x4d93ed,0x4dabed,0x4db3ed,0x4dbbed,0x4dc3ed,0x4dcbed,0x4c33ed,0x4e23ed,0x4e2bed,0x4c3bed,0x4e33ed,0x4c43ed,0x4c4bed,0x3853fd,0x387bfd,0x388bfd,0x3893fd,0x38bbfd,0x38c3fd,0x38cbfd,0x38d3fd,0x38dbfd,0x38ebfd,0x38f3fd,0x38fbfd,0x3903fd,0x390bfd,0x3913fd,0x391bfd,0x3923fd,0x392bfd])
 (makeP 5 2400 [0x3933fd,0x393bfd,0x3823fd,0x3943fd,0x397bfd,0x3983fd,0x398bfd,0x382bfd,0x3993fd,0x39abfd,0x39b3fd,0x39bbfd,0x39c3fd,0x39cbfd,0x3833fd,0x383bfd,0x3843fd,0x384bfd,0x4e241d,0x4e242d,0x68bd,0x70bd,0x88bd,0x90bd,0x98bd,0xa0bd,0xb0bd,0x148bd,0x150bd,0x158bd,0x168bd,0x170bd])))
 (.pair 2496 (.pair 2464 (makeP 5 2432 [0x1c0bd,0x1c8bd,0x220bd,0x228bd,0x68cd,0x148cd,0x150cd,0xa0dd,0x58ed,0x1b8ed,0x70fd,0x80fd,0x18fd,0x178fd,0x180fd,0x190d,0x592d,0x1c12d,0x194d,0x1d95d,0x1f15d,0x996d,0x2096d,0x217d,0xc98d,0x218d,0xe1ad,0x21ad,0x39bd,0x59dd,0xf9dd,0x21dd])
 (makeP 5 2464 [0x583d,0x10a0d,0x3a0d,0x3a2d,0x5a3d,0x12a3d,0x12a4d,0x224d,0x5a6d,0x1426d,0x3a6d,0x1427d,0x5a9d,0x629d,0x729d,0x8a9d,0x929d,0x9a9d,0xa29d,0xb29d,0x1a9d,0x15a9d,0x1c29d,0x1ca9d,0x2229d,0x22a9d,0xa2ad,0x162ad,0x5acd,0x72cd,0x8acd,0x92cd]))
 (.pair 2528 (makeP 5 2496 [0x9acd,0xa2cd,0xb2cd,0x1acd,0x172cd,0x1c2cd,0x1cacd,0x222cd,0x22acd,0x5add,0xa2dd,0x14add,0x172dd,0x5aed,0x5afd,0x7afd,0x1afd,0x1b0d,0x18b0d,0x1b1d,0xb85d,0xc05d,0x185d,0x305d,0x5b2d,0x1b2d,0x1a32d,0x1b3d,0x1a33d,0x1b4d,0x9b5d,0x1b35d])
 (makeP 5 2528 [0x8b6d,0x1bb6d,0x9b7d,0x1d38d,0x1d39d,0x9bbd,0x1ebbd,0x5bcd,0x1dbcd,0x1dbdd,0x63ed,0x6bed,0x9bed,0x14bed,0x153ed,0x15bed,0x163ed,0x16bed,0x173ed,0x203fd,0x21c1d,0x21c2d,0x644d,0x6c4d,0x14c4d,0x1544d,0x15c4d,0x1644d,0x16c4d,0x1744d,0x2345d,0x9c6d])))))
 (.pair 2624 (.pair 2592 (makeP 5 2560 [0x508d,0x1008d,0x1088d,0x1188d,0x1208d,0x388d,0x488d,0xe89d,0x1d18ad,0x1d30ad,0x2c60dd,0x2d48dd,0x2d60dd,0xc90ed,0xc98ed,0xdb0ed,0xd790d,0xd910d,0x2c711d,0x2c911d,0x2c191d,0x2da91d,0x2db11d,0x39a92d,0x39c12d,0x38a13d,0x38a93d,0x38b13d,0x39d93d,0x39e13d,0x39e93d,0x39f13d])
 (makeP 5 2592 [0x39f93d,0x3a013d,0x3a093d,0x3a113d,0x3a193d,0x3a213d,0x3a293d,0x3a313d,0x2c994d,0x2ca94d,0x2cb14d,0x2df14d,0x2df94d,0x2e094d,0x2e114d,0xc595d,0x38a15d,0xc596d,0x38a16d,0x4e216d,0x10c98d,0x10298d,0x10d1bd,0x10e1bd,0x10703d,0x1c983d,0x1d121d,0x1c421d,0x1d1a4d,0x1d2a4d,0x1c424d,0xcb84d]))
 (.pair 2656 (makeP 5 2624 [0xcc04d,0xcc84d,0xcd84d,0xce04d,0xc304d,0xc384d,0x2c62ad,0x2d4aad,0x2d5aad,0x2d62dd,0x2d72dd,0xc7b0d,0xd8b0d,0xda33d,0x2c735d,0x2c8b5d,0x2c9bbd,0xc9bbd,0x10b86d,0x10d06d,0x4cabcd,0x4ddbcd,0x4debcd,0x2c73ed,0x2c9c4d,0x4e245d,0x4e345d,0x10507d,0x10f07d,0x10f87d,0x11007d,0x11087d])
 (.pair 2664 (makeP 3 2656 [0x11107d,0x11187d,0x11207d,0x11287d,0x11387d,0x11407d,0x10487d,0x1ce89d])
 (makeP 0 2664 [0x1d009d]))))))
def source (i: ℕ) := (decodeLabel (readP seeds i)).lits
def basis (i: ℕ) := bitsOf (source i)
def adjOK (x: ℕ) := nbrsIn x (nsAt x)
def testB (x: ℕ) := (nsAt x).all (invariantB boundsAt nsAt x)
def nons (y: ℕ) (ws: List ℕ) := delB (let a := tagMask vertB; a ^^^ (a &&& tagMask ws)) y
def good: Label → Bool
  | .plain t => valid t
  | .via _ x z w => isInt x && isInt z && (w < 71) && !(w == x)
  | .excl x y z ws => isInt x && isInt z && (y < 71) && !(ws.contains x) && allLt ws &&
      !(isSet (pruneB x y (gather boundsAt nsAt x (nons y ws))) z)
def allGood: Prog → Bool
  | .one n => good (decodeLabel n)
  | .pair _ l r => allGood l && allGood r
theorem read_good (p: Prog) (i: ℕ) (h: allGood p = true): good (decodeLabel (readP p i)) = true := by
  induction p with
  | one => exact h
  | pair m l r hl hr =>
    rw [allGood,Bool.and_eq_true] at h
    change good (decodeLabel (cond (Nat.blt i m) (readP l i) (readP r i))) = true
    cases Nat.blt i m
    · exact hr h.2
    · exact hl h.1
theorem adj_pass: vertB.all adjOK = true := by decide +kernel
theorem adj_both {x v: ℕ} (hx: tInterior x) (hne: v ≠ x)
    {f: ℕ × ℕ × ℕ} (hf: f ∈ templateFaces) (a: tmem x f) (b: tmem v f): v ∈ nsAt x := by
  have hn := List.all_eq_true.mp adj_pass x ((memU _).mpr hx)
  have q := List.all_eq_true.mp (show nbrsIn x (nsAt x) = true from hn) f hf
  rw [(tmemB_iff x f).mpr a] at q
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.contains_iff_mem] at q
  rcases b with rfl|rfl|rfl
  · exact q.1.1.resolve_left hne
  · exact q.1.2.resolve_left hne
  · exact q.2.resolve_left hne
variable {par: ℕ → ℕ}
theorem parent_mem (hp: IsRimForest par) {x: ℕ} (hx: tInterior x): par x ∈ nsAt x := by
  obtain ⟨_,hf,a,b⟩ := tEdgeB_mem (hp.1 x hx).1
  exact adj_both hx (par_ne hp hx) hf a b
theorem child_mem (hp: IsRimForest par) (v: ℕ) (hv: tInterior v)
    (hx: tInterior (par v)): v ∈ nsAt (par v) := by
  obtain ⟨_,hf,a,b⟩ := tEdgeB_mem (hp.1 v hv).1
  exact adj_both hx (par_ne hp hv).symm hf b a

-- 从森林假设和已验证的子树界推出每一类输入子句。
theorem good_true (hp: IsRimForest par)
    (he: ∀ x,tInterior x → 0 ≤ edgeScore par x)
    (hh: ¬ hubWitness par) (hb: ∀ x,tInterior x → Bounds boundsAt par x) :
    ∀ l,good l = true → ClauseTrue (nu par) l.lits := by
  intro l h
  cases l with
  | plain t => exact gen_true hp he hh t h
  | via up x z w =>
    simp only [good,isInt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨hx,hz⟩,hw⟩,ne⟩ := h
    have hx' : tInterior x := hx
    have hz' : tInterior z := hz
    simp only [Label.lits,clauseTrue_cons,clauseTrue_append,litTrue_ln,clauseTrue_map,litTrue_lp]
    by_cases a: nu par (vD z x) = true
    case neg => exact Or.inl (Bool.eq_false_iff.mpr a)
    right
    obtain ⟨nz,az⟩ := (nu_D_iff hp hz.2 hx.2).mp a
    by_cases b: w ≠ 0 ∧ nu par (vD w x) = true
    · left
      rw [if_neg b.1]
      exact ⟨_,List.mem_cons_self ..,(litTrue_lp _ _).mpr b.2⟩
    right
    let u := delB (tagMask vertB) w
    have cu: Covers par x u := by
      intro i hi ha
      apply del_ok ((tagMask_mem ..).mpr ((memU i).mpr hi))
      intro e
      subst i
      exact b ⟨by have := hi.1; omega,(nu_D_iff hp hw hx.2).mpr ⟨ne,ha⟩⟩
    cases up with
    | true =>
      have t := clip_ok cu (hb x hx') z hz' az
      refine ⟨par x,List.mem_filter.mpr ⟨parent_mem hp hx',t⟩,?_⟩
      change nu par (vP x (par x)) = true
      rw [nu_P hx.2 (par_lt hp hx'),beq_self_eq_true]
    | false =>
      obtain ⟨v,hv,e,ha⟩ := via_child hp hx' hz' az nz
      have cv: Covers par v u := fun i hi ai => cu i hi (up_child hv e ai)
      have d := clip_ok cv (hb v hv) z hz' ha
      rw [e] at d
      have m := child_mem hp v hv (e.symm ▸ hx')
      rw [e] at m
      refine ⟨v,List.mem_filter.mpr ⟨m,by rw [Bool.and_eq_true];exact ⟨cv v hv (anc_self ..),d⟩⟩,?_⟩
      change nu par (vP v x) = true
      rw [nu_P hv.2 hx.2,e,beq_self_eq_true]
  | excl x y z ws =>
    simp only [good,isInt,allLt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hx,hz⟩,hy⟩,nw⟩,ltw⟩,fail⟩ := h
    have hx' : tInterior x := hx
    by_contra bad
    simp only [Label.lits,gen,clauseTrue_cons,clauseTrue_append,clauseTrue_map,litTrue_ln,litTrue_lp,
      not_or,not_exists,not_and,Bool.not_eq_false] at bad
    obtain ⟨a,d,b⟩ := bad
    rw [nu_P hx.2 hy] at a
    have e: par x = y := beq_iff_eq.mp a
    have az := ((nu_D_iff hp hz.2 hx.2).mp (d z (List.mem_cons_self ..))).2
    have cv: Covers par x (nons y ws) := by
      intro i hi ha
      apply del_ok
      · have hn: i ∉ ws := by
          intro hw
          by_cases ne: i = x
          · subst i
            rw [List.contains_iff_mem.mpr hw] at nw
            contradiction
          exact b i hw ((nu_D_iff hp (ltw i hw) hx.2).mpr ⟨ne,ha⟩)
        have hu := (tagMask_mem i vertB).mpr ((memU i).mpr hi)
        have hw: isSet (tagMask ws) i = false := Bool.eq_false_iff.mpr (mt (tagMask_mem i ws).mp hn)
        rw [isSet_iff] at hu ⊢
        have no: (tagMask ws).testBit i = false := Bool.eq_false_iff.mpr (fun h => by rw [(isSet_iff _ _).mpr h] at hw; contradiction)
        simp [Nat.testBit_xor,Nat.testBit_and,hu,no]
      · intro eq
        exact not_anc_par hp hx' (by rw [e,eq];exact ha)
    have ga := gather_ok (R:=boundsAt) (N:=nsAt) hp hx' cv
      (fun v hv eq => by rw [← eq]; exact child_mem hp v hv (eq.symm ▸ hx'))
      (fun v hv _ => hb v hv)
    have q := prune_ok hp hx' (he x hx') ga z hz az
    rw [e] at q
    rw [q] at fail
    contradiction
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem good_pass: allGood seeds = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv0: ((vertB.drop (0 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv1: ((vertB.drop (1 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv2: ((vertB.drop (2 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv3: ((vertB.drop (3 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv4: ((vertB.drop (4 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv5: ((vertB.drop (5 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv6: ((vertB.drop (6 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv7: ((vertB.drop (7 * 8)).take 8).all testB = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem inv8: ((vertB.drop (8 * 8)).take 8).all testB = true := by decide +kernel
theorem bounds_pass: vertB.all testB = true := by
  apply all_of_blocks testB 8 9 vertB (by decide)
  intro i hi
  match i,hi with
  | 0,_ => exact inv0
  | 1,_ => exact inv1
  | 2,_ => exact inv2
  | 3,_ => exact inv3
  | 4,_ => exact inv4
  | 5,_ => exact inv5
  | 6,_ => exact inv6
  | 7,_ => exact inv7
  | 8,_ => exact inv8
  | _+9,h => omega
set_option maxHeartbeats 10000000 in
def planP: Prog :=
 (.pair 3689 (.pair 3177 (.pair 2921 (.pair 2793 (.pair 2729 (.pair 2697 (makeP 5 2665 [0x162f41f07ea,0x162b4f5c0f6,0x162541e474a,0x1257573c0c0,0x57f80da,0x19db677130557fd4da,0x56e921d54cd90e243aadd2bfaa99a9b99d954c1303676d9dc57fd06d4c2860c,0x15b567415f366354c94bd041a,0x56dd9d34c0442a,0x57d998e53245ee,0x56dd9d357e4428,0x48655b954c13b2,0x18df5e5c1ee,0x163441f4818,0x11bd47111d347300a8,0x5e75036,0x19fe696963b5f80310,0x162941e877a,0x505c0fa,0x50294f6,0x58c53ea,0x193c64cd934650d925650593e652194b64f594564ad92c64c592964e592e652994764bd92a651993a64c194465359356531932650193664b593f64e1937649d92664ed92865099245e813f14ff40f8,0x6c5c81e34eca7d67d163341f563450654fa,0x4f559f441ed6334f794f6,0x13c54f31a7f4f99500,0x41f4820,0x69fd3e04f3d9f441ed6334f61504,0x47391bf665905458b51c74efd506,0x5dd97785de40a6,0x162041dc6ec,0x13b44ef00f4,0x16206a19077585961f67994f0])
 (makeP 5 2697 [0x5881a8641dd616587d3cc,0x4d2d0744d4d6174dfd3d2,0x50240fa,0x5059516,0x4f113d467d107b58cd3dd41f482c,0x4f2d51a,0x74f8e11583860dd93c64cd934650d925650593e652194b64f594564ad92c64c592964e592e652994764bd92a651993a64c194465359356531932650193664b593f64e1937649d92664ed9286509924589da7740e5a7a40e9c1c306eb13a072d3d2074d66d03a64f193364d1943649594164f9948652d93d651592b64b193164a593964b994a651d92f64a994664e9930651194d64d594c64c994064d992d64fd93864dd927649993b64a1942649183f610183d60f183a6121839610d84260d584660f983b611d8366111841611583860dd7a041e1623542a070a72233e83c20a69c2a366bbd2740b0ab50ee95991b642d91364759196459906643991e648190c648591c641d917646190a6415910648d90263f9922647d912643591a640190164119116455909640d90f64219143cfaa210175de5615588d0785e811aa54e9a8969595475452a3151c,0x4f3d3e8,0x13f141f19f558d107d50287fa,0x4fc107c67d53fc58d1516,0x6a447cc,0x13e56a493cb4f114fe,0x13bf677e9e7a0f63d8504107d58cd520,0x4621a7958ed64841fd081591c860,0x1605581131a41bd9e14c75609581d0704c8c63c,0x420507e591c07e,0x1a79696564858e1530,0x1648420564740fd07e58e093c,0x14df465545c,0x45f517658cd504,0x56499ff591c31c,0x58a40f4,0x58a953c,0x162741e59f34ead53e,0x455915a4e49540,0x58a80f4,0x1162458d53e,0x1620587c0ee,0x58800ee,0x158d5345ac62b1aa68a0a28a62296aa4694153644dd051451d14c4dc954a,0x550d36041d903658810774dc86d0,0x161d41d90364db1548]))
 (.pair 2761 (makeP 5 2729 [0x113f6a9d54354d9a50450d550,0x6025a3056553e06a5562d4f217a446e1a8446fd58f611541b66597c145b91164481a9c696159f5e855916a7513640f958e6a85a9a6095a796a8d420460daa66075552,0x4f8152a,0x14d7463d45c,0x589d3ab4e4c0f2,0x4e09b14b4f49c120f4b13ac54cf9a7269c620f09dd8e3d03a41e10394e3155a,0x4e2955c,0x5df955e,0x6aa91266149a32613184d61518506145858613d859612d856615d8496139855616d85a614d560,0x538519c405d993665159b46c16234e097c167b0256,0x15374d21074585d9e94df069e,0x15376acda8955114ac,0x105366511b0588d55c,0x16306ab1a9b5655aab58b53c846e1a8446fd845506d996696159f40f91365f0d80d603980c68c9a6ea328a2e6a6cc293464d593554846224cc0eb098c26b0a8c2830a2c2c309ec2cb096c2b30aec24b09cc2ab0b6c2d30a6cd15562d44b4acaa23566ab05855aa744fd81d6ad1ab153851a6467156a,0x1aae46714e1414c360,0x159946714d84641452,0x53851a6756ed193018846b012d182b2abe0a02d6236651570,0x13eb67d507c58d107d50107ee,0x141141f4808,0x4d310744d516174e013d2,0x6a25a565521578,0x4ff80f8,0x17a24fc957c,0x6148efc,0x1a2c465d5955899052466139c41e59f358a907a4e98760,0x184c61358546141851616184f616584b6159857612584e615585b61698536129580,0x13f341f0800,0x16204dcc0ee,0x136141d90364da5588,0x4145546,0x17a45e8558f45f5aa1609558c,0x114c4521588])
 (makeP 5 2761 [0x138a58b53c846e1a6ba31ed183454c04ab3c846a24cccb3020c06b01cc063098c26b0a8c2830a2c2c309ec2cb096c2b30aec24b09cc2ab0b6c2d30a6ac046fda846659845506d59f696103e44d97c36a6980c603580e69e5a326b0942044991384541183627e8a02a86ac560758dc2c5ab11ab22d4eb5088dfab2c8cd3574c22b32c8cda9a288b2240acfa26c9e6b63346e11bf58b562340e1a846ae981d5645a9d565919a665959b611519b567d4d1445912044d93cd5035ac345d5b14b4f48dc20f4b13ac54cf9ac4cea1103b61155974e49a72a340cc9a0a6b0ab54e8d5a27ea9db03aabd45597d75f5982960a9824609d82860957d8654d95e658195d65c596e656196b6589957659595465b1969657d968655996a659995c65c195b6539951659195a653d950659d96d6549959658596f6555963502d57ea6ba31ea2c69baa6fa240bd0af48d50a2c4ac7a2faaa66b0519546517a45e8558f45f5aa145880a283eac68cfaa7e6b18a2eaa0cb19546514d1448158ed60a9baa6fab1d590,0x162c4efd4d7463d45a,0x6ad068a,0x450d03658740ec,0x69aed18356cd6534fec04ac5a9e4211a8462370c06303ad19231ed15b452b112b32d88d08d4231aca69fd80c6075a3269c28ce3328acd234c894aa6ea506b25596cf6355c895ab36d35da30463d80968a908d449959e604180d60399966b09596a70b572cc9b56861556553bf6ad9a7f58b53c846e11bf6a11996611541b567da5840f91365f0d80c603580e68c9d5cb564b0ab54ed5a227e81d611889fb594be0b54eaa1b4fed64aa6c9a2b4a0d44ab3181d6b2dac95f05aae4499584,0x183860dd83f610183d60f183a6121839610d84260d584660f983b611d83661118415de9775664ceee,0x163167d507c58d107d58cc7fe,0x163341f4832,0x54ed578,0x15916a740a2,0x1ad2696141f460905156499ff527431a,0x54e9514,0x461d4246a59a58507d42967f907f5921081527485e,0x455d15b4e5d39d67cd07958a907a4ec474e,0x14d84641458,0x11bd471132c,0x162a41e962940e90784ed4c48,0x1ad967cd62740e5a7a41e0074,0x53750374651a3068b1a2a68b9a29589959e58c15996b699966ae962346e1acb23348cdab05a326031130611583860dd7795dd9328,0x1a2e565919a58c1ac16ae8336,0x184560e183760fd84060f583c60e984860e58436109835611983e60ed84760d9844610550a,0x117e6b24cffa9321894145183508142567f907f592108150ac932,0x1a96460c840,0x1ade506da586b495be,0x11b846fd32c,0x45b916f4fa93e167d507c58d13f641f4806,0x5e914df46555b8,0x6b7584560e1837566d4e45de583f610183d60f183a6121839610d84260d584660f983b611d83661118416650ef0,0x1a2b68b162258995b4,0x14df46555ca,0x1a87646d90b644d91d6465916641990e647992064319216471907645d9186429905644192364098fe648991f644990d6469900640590464459156425903643d9086451a565e7c366,0x138d41e103a58a507a4ef0720])))
 (.pair 2857 (.pair 2825 (makeP 5 2793 [0x47480a8,0x19536579960657597165b995865ad962655d965655196c65a595f65a195665a99666571970656d94e6545964656994f654196765b5952656596165bd955658d57e,0x158b60398106035c262b16c26b0a8c2830a2c2c309ec2cb096c2b30aec24b09cc2ab0b6c2d30a6c25301cc06b020bbeb32cc291ded584,0x14e546800a6,0x46ad5d8,0x103b58995976bb5ad76ab93936bad1575f5d7d660a582a609182760a18255f61d7532a6caf32c0caeb2e2cb732b0cb5b2c4cabb2cacaa32d8cb4b2becb432accb532cccae32e0cadb29cca8b2c8cad329eca832cecb6b2a4cacb2c2cb7b2aacb1a0769f39e8940b41f541858d13e74fc93ea,0x1ada6b655dc,0x14e4467c0a6,0x46a95e0,0x162969e907a589d62a67cd5dc,0x13f24f9d57c,0x652162d40ddc9e3266c9a3286c92b282c9f3290ca5b27aca2b256c963262c94b272c973294ca3b25ec95328cc9d3260ca2329aca4b26aca63264ca0326cc96b27ec9c326ec93b24cc9db250ca1324881ba798d49af40a7c6b603a6,0x116358a907a457c762,0x44d94b0,0x159f507d5ec,0x44d5ad8474d5ee,0x45e117d58cdad041f5acf50487c2,0x53751946b6da306b7159f68c980c44d9a58506d1ce6b74260,0x159f4739136506d4b0,0x1a306260ae46b855f6,0x14d14459167563980c602538a68c9a304485aa16095af569a288b22ce8982c5ac04b018d183464acaa240acb2334d712f82b11a070bd0ab36d50b04ad51b6306ab13e06a6d7a4563d7c26025a306b751306a858256a8da9c5703574d67a336d68362d56551205f056236b22d4eac5aacaa240828af828beac46ae3696141b6b7917d571b5bed2c2836d6f22fabd229be8caab051b86a1141b6961adf6b89ad245e1176500d07d58d141250413e14fa93ea,0x1ae446e1508,0x1afd61155fc,0x1a87695914c646d90b644d91d6465916641990e563591e648190c648591c641d917646190a6415910648d90263f9922647d912643591a640190164119116455909640d90f642191458b5547552181e6085822607181f608182363868de2032ae94f2da946796d4a3518ae76a3179f44a97c26025a3075ccd182c5abe12f48acaab1ebe0b014d672c2ad68b5a8d77b5e481bb5e2d7a29acd7c35aa89da24ac063464d5735d68a835ac88bb04ad7ab17345d13e6567b5a6af96f42b11b460a6ea328d6db5b8acfb464c06226c89ab4b08e9907d6234e29afc6be9aeb44e15fe,0x1af158b5af26bbd5e8,0x115a455d55a,0x6a58846,0x508d42867f907f5921081527085c,0x564918c67fc938,0x414560a,0x4605b04461960c,0x75a48c32c0da58507960e])
 (makeP 5 2825 [0x45bd1744f8559e,0x68b0c4c,0x14dd40dd1946b69614,0x14db464d5ca,0x159f474513650794b0,0x58b5c063845562980c58b558d58817c26025a3241dda30587d373639cae16b91ace588d6156b99aae6a257a46bad150563daf96c254d244e11214521ac72a76a9d2c5ac063464d5735d688ba270d35512162c4d8129aa890ac2162969e907a589d62a67cd03b4e4d597455d7d5609516358434f08d52b36d80ac2d9ec6b550376b598256bd5ad308bac5ad19312644e162d56357c26025a3056557c140e1623566dafa5e85afd56435d6aaf42358096c46846af84c04abf1b16b5f0846ac5ad183618b102f8480cab2a83baf82b0fb014d672c2ad44aa76a9d3602acda354d3c22668e1237682a2c35616,0x4e593a041e59f34ea962a4ed00f4,0x140341f563450413ea4f813ea,0x4fa93f641f07c0,0x184568c15fc,0x14dd4651a2d68b962c58c14fe,0x58d107d58cd9f469d8c5c,0x19735e943aa,0x6940252,0x1af16bc153a566962c,0x46e11c7415037e,0x4d9d54c41d86e0,0x6961a995e9d534,0x14e046595ca,0x13b941e962a4ef939b4e913e6,0x4e6d3af41e4748,0x47151be415039a,0x13d641ed9f458cd07d50687be,0x140e41f4834,0x6c61130603d80c604180d603984c61358546141851616184f616584b6159857612584e615585b616985368cda325df155e,0x40ed8264665540,0x46bd59a54fd62c,0x108e5f853896b690384e2d59b53a51a4414d646,0x10744d556174e053d2,0x54fd08e69417e144a559a69d28dba348053668ca9faa25a56553134d4d1964a,0x13814de80ee,0x5e9964742056485e9d4f2]))
 (.pair 2889 (makeP 5 2857 [0x182b6c69650,0x6c79652,0x6c55654,0x112e44bd656,0x13874e211b546d9658,0x414d03d423959b5f997ea5f917e35fd17e95f717fa5fbd7ec5fad80060057f15f7d7f85f817ee5ff980360097ed5f757e75ff57f75fd97f55ffd7e15f897fc5f797e55fe57f25fc17db5fa17fb5fcd7da40e13e86c71b1d6b6965a,0x159a46b912954f94a0,0x6c9db2442397e65fa97e45f8d7f45fa57dc5fe97ef5fb17eb60018015fc57df5fe17e05fb97fe600d8025fb57dd5f9d7fd5fdd7f65fd57ff5f857e25ff17de5f957f95fc97f05f6d7e85fed7f35f693e86c71b1d69ce81eb6488d1365cacd235a894aa7aa5044b9b156c79b1a6346a743648d972cbd12f60ad650,0x154c6c65a564de954a,0x14e946dd1a446bc0a6,0x53a508e5f851a46c8d053566d1b740e112b4e253d8,0x4e390784e4503a4ef953c,0x13894e2d668,0x140b41f4830,0x468d03d423912f5f997ea5f917e35fd17e95f717fa5fbd7ec5fad80060057f15f7d7f85f817ee5ff980360097ed5f757e75ff57f75fd97f55ffd7e15f897fc5f797e55fe57f25fc17db5fa17fb5fcd7da4fa11a244b9656,0x423903d5f997ea5f917e35fd17e95f717fa5fbd7ec5fad80060057f15f7d7f85f817ee5ff980360097ed5f757e75ff57f75fd97f55ffd7e15f897fc5f797e55fe57f25fc17db5fa17fb5fcd7da4fa139b6cd5b1c6cdda73a9d0847225c897afccbf52fc8bf1afe8bf4afb8bfd2fdebf62fd6c003002bf8afbebfc2fc0bf72ffcc01b004bf6afbabf3affabfbafecbfaaffebf0afc4bfe2fbcbf2aff2bf92fe0bedafd0bfdafe6bed362a9f4363ab2a414d59b40e112b67b165a,0x17a16b1aac729a2d631a5054d826ec53162041dd61f452da5054d91471b93542c12b54688b22408b3a2dc8bb2b811306c615f6,0x19725e8c3a8,0x40e159b611cacfa070d99afc281f2b369e327d0d902716d933638d98b63ad93b4e644b597247517a358cd07d58d1b1544b89ce829a342896b2e48ea2f46b19a0fab1a2cddacf6b41b3a44b54e646840a6,0x53991a1414d59b44ad9ec4e18368,0x17e05f85b356c717e65fa97e45f8d7f45fa57dc5fe97ef5fb17eb60018015fc57df5fe17ee5ff980360097ed5f757e75ff57f75fd97f55ffd7e25ff17de5f957f95fc97f05f6d7e85fed7f35f69652,0x1a33613184d61518506145858613d859612d856615d8496139855616d85a614cef8,0x6cf53f441f0802,0x67d4c68,0x41f5680,0x6c8140e4fd1682,0x54ed57a,0x153f4d3564a,0x17d75f59829609582a609182760a103b565d7d86ba940b6cd907d4fc9680,0x562d84a6039810603567c,0x6b5968c,0x14d8464145a])
 (makeP 5 2889 [0x13a367cd07958a907a4ee075c,0x5f85b1e5f85b276c71b1d6cfd664,0x58a93ac41e876c,0x6b690904e213865f85b494f193894579b4a6ce915c4e859f341e5696,0x115a455db02589d39367cd53e,0x4241aaf6b3d7e16b413c66d09da621209cd2730bf0a2bc8ae278c9cdb674da52712b3458ddb476d1969a,0x652194969f94ee,0x47111cc415037a,0x1ada6b6568a,0x111c45554d6449516d6a4da7c45cd17c6b4c2cc,0x44d5b5069dd5ee,0x1acf69fdb1b6c4dae66b4162c4f15af16d21a9369f1b4e6abd8256c89aed6d453884e19b14a7709db278ad49b4f8da7a276d6aafc29c4b80f6b3d3c553591256b5516d6d19ad06a4da7c5f85b5258dd17345f13c66d09b4a6ce91534469164569ad4d07a58a91636d159f3589da7a6d3d4d6449517345f116d6b5513b5f853894f19b426b3ed9d278aa6b224ad6aa2da8a9a234d49b4f88b9a2f8d69a26c89ab4b0d3b907db5044d580f6d196376d2911c45555a6,0x447115560954d6449516d6b55ad36d491634ee1544,0x4e69692,0x4f15500,0x58a9ad964f193364d1943649594164f994b64f594564ad92c64c592964e592e652994764bd92a651993a64c1944653594964d594c64c994064d992d64fd93864dd927649993b64a1942649107a5e80c52,0x19486525b5864f193364d1943649594164f994b64f594564ad92c64c592964e592e652994764bd92a651993a64c194465359356531932650193664b593f64e1937649d92664ed9286509924654d95e658195d65c596e656196b6589957659595465b1969657d968655996a659995c65c195b6539951659195a653d950659d96d6549959658596f65559635e89ada67cd62769e8f40,0x1a586a4da7c6bc541f69dddab27ccd78b4f88af2faebeb304ac153048c13b050c14b644acba7ced76afb0d9b36b28b9a2f889da26ab554e21ada67b103b4e695974f9daed45797d85f5d7d6609582a609182760a18296d6566c,0x5f85b1e6c8167a,0x4f1963e,0x1b3a6c55628,0x182560a1b226cd87ce,0x40f581eb3996b699f341e538758a907a4edc75a8aeb62ab1a20fab19b6ba8ae2730d6d33e683ca70cb4b589d15a67b13864e1d3a24575b1558d107d58cdb5d4570742,0x10906d7da815f853e86d71b206c7984827ccbf0b4f89f42712d993638d8eb6b6b1bb1356031a326d1c704ca422b4dac2c4ecf9ac4cd6bb55e9c9b68c1576b696264e6dad76abd393455db4658ddb3d6cc9668,0x44954d66a4d16d69f117345f15a6,0x1b1558d107d58cd6ba,0x13b64edd3e644954d66d5da7c45cd16d45f18b222a688d2d85b62446d15445955a6,0x111b45516c2,0x6d8911a454d5a6,0x1ae66c4d03d4f99af16a05b6069f17d75f5982560a9824609d82860a5b5e6c89af3565d7d86d6512553599ec6b5513b45b517c44d53864e1d7e1603d80c4fa138968c9b5c6c71b326abdb1d6d1963745cdb5b6d8d07a58a91636d916ca,0x11ab6bb56304f99b225379b5769f182568b9b5f564d19065e5aaf52f1b506bc103b6b690905f853e84e25b5c6c81b1c6cc9b1e6c75b3d58ddb466b599484569b58589d3e6,0x1b626b3da7f6b41674]))))
 (.pair 3049 (.pair 2985 (.pair 2953 (makeP 5 2921 [0x5f5d7d6609582a609182760a18296d793e66c89af369f15976d64fb0,0x6d09694,0x16206a2507754e961f69e0354,0x1d6d272cd73aba13856b9d61e,0x113347291c2562d1bb665561a,0x111c696114f457913e5355825563941e6a8d60e,0x1d82283cd2c2c0c30c,0x4570730,0x141541f563350213c34f4d3e8,0x4f0d3d341ec7b8,0x17e16c79b206cc9b1c6cf563a,0x4e25ada4e6d668,0x1bf0b6e6b5c4fa1a7f4f196d4,0x6c9d6ea,0x15444d840ec,0x16154699ab354dd5446a259e7695903a,0x14e146718ce3038538559b664d0535bc356e80bade108f5f81a5958e1a5a5921081591d03f41f963768cd140551180bac2a8d32a6ed44a06ccf42c2c9a901d156a,0x68c1a2f6115b124efda844f21506,0x679da8940d9a5667a107660756164d4961d450d3ca,0x4c756045801313677d6064c600de,0x16084ca80e0,0x19df40c56fa,0x581960441bd9e14c75609581d0705820642,0x58440e6,0x160d4cbd60f40cd61041c99e44ce96134d01700,0x583d3c8,0x6e059e341c56124cc961141cd6134d113415841704,0x582d706,0x1991414160c4445708,0x561970a,0x1602561500a4c3d70c,0x4c75b7f581106f4c656004c4d3be])
 (makeP 5 2953 [0x1b88581db7e58013194c899e141c0c12,0x5615980660597665dd604664160a583957f5611804342cb022f7e852a1488532b02ac02b04827a00eac1a202b00ac008812c04dbe2c0edbf2c0c98c20decf0a642b04ac100705815a976dfd6016e1d712,0x6889a236871a1e6895a276899a246869a216881a1d687da1b58ad62f585161e58d964658e96325661628589561c588559d6865a59a974a5f2976a5aa97aa5e2980a60a97ea5a359af59ae3fd58d6b3581f608d82060858226071b16ab1ac0f361c8a63b0e563581e6c0161e9c2bada6c3958d60793966ba160081c2c46acda714d75a24c89c2f84c04b5f8d1835f4bd0abfdb136079d89ba7f6c4d6306ab15956c41b1169c08cb28b9b1ba07cacfac858473666d8a2fccbf52fc8bf1afe8bf4afb8bfd2fdebf62fd6c003002bf8afbebfc2fc0bf72ffcc01b004bf6afbabf3affabfbafecbfaaffebf0afc4bfe2fbcbf2aff2bf92fe0bedafd0bfdafe6bed27d0d8fb640c239b245f85b266cc5b305992736d9ab64cd8e3662d93b670acd2252d282a7aa9f235a8d72cb17c159cac58d37d195516b08d449962c6039810603180d68c9aaf6cf963742397e14f198472fc29cdb648d8eac71b3369c08cb28b5b3574e8468d053566d03844ad9ec4e2036cb2f6b3ed99a11c81f2fc29e3359a44a5a5054f153d46b112d6ce96336b4107d6b3d6346c551ad0973676eced08e567db336cf17e140f912d4f1939b6ce9b3558cdad06c9907d6b3db3158d13e86c9db2059c3648d933662d9e225ad9d2c66d6820fad67ac689f43640b306c79b2644bdb316c9db182fc29f43640d9eac6ed562c85b3f5a13012d182b2ad882f82d88ace558a5f098096c49a30588d5956029ace5855b1b7686d8db5ccd89ab1ae95914c5635b436b99b1b6c4d5475531ad46d11b546c9d03d4f99b5769f1b5a6d9db666d41a77567db5f6521136609512553599ec6b5513b45b517c4e193876d8d07a58a91636d915905b2ac40d44a0eea9e2a7ea9eaa7ca9d2c3e9b9a6ee9bd26f09bcb632ec4dae66bc5dafb4fed8dac58da72d217d75f5982560a9824609d82860a5b22565daed5f61acfb04ad89b5ccd8db644d76bb686095b136c6db274535b226d51aed4f99b576d69b6669dd948564111a4535825567d9ec44edae66c6db136d5138640f53e6454d3876d5da7c6d6916d45f11366d8d07a58a91634495ad326b227a8a736a881ea7ccdabb6b489b36ccd3bb290cf6270c9c3b6c683d2c548b1ad91ad565211d36a05a9369f1b5876a2ca4b4fcd3d2c4ecf9ad15b5e6bcd6b2ec4db1b6b99af14f99b576d418a7ad69b676d81b6967b1ad544d57e1603d80c4fa138968c9b5c6c81b1c6cc9aaf6c79b1d6d19b3d31bb4feb163690d57b6a88a4229e8a5b68cb1bb69cc12b644d76b6a2df853c64e256d48c3352cb1ca846cc192e959b6b99b0c759ed3fab36d8635ccd8db626ac6b5a0b16278a9e1b03cc0fb046c103042c1130389e23524d463690d57b40841f541558d13ef4fab3ef41f07f6c70d1cb46f15d2db62c40d44b6d683baa78a9faa7c8b629aadb6a2f68b936de89226ee9bd26f2c07afc2d8cb68c9e32c6eda12a74cf157e16b3d3c66b41b4262c4bf0b59eb14b4f49e335a083d2c4eda12c54cf9a2c69cc27349cdb04a9df22bc8ae3674da527129c7272207867b13884e193896d5913b629e8af2d55b4a6ce91644ed907a58a91636095b4c5b8313c453511a5355b6f62a6ac7270c9ec75aad69a2b69cbad319cd29aadb7b6dcd692dc1ada4e21b566db9ad24569540d9d3ada67b1b6f4e697e14e6db6e6d296689c42712dab369488e34b08a7a2bc89f36aaa0f2b1c8c0ac193e56c40d44b6d69f227ccac6a0eea9e2a7ea9eb6e2daba6ee9bd26f0db9363281eb39a6b69b561c422d8a6ab6dac063464d57a2f68b936debf0b6e89f42248c57958d5881a896dad07754f937974b0d2822d8a6aa2f68b936de892304aa9f223889f283ce7b13885aaab1c8c0b60aac60a7b01eda32c6edae36e6dafb04ace1d3866b22d4ea2a689e229a88d20a28b1ac5483d22c83b66da113d4539154446dad2458d62a41e91651dba9aadb7b04acf62b1cd6ca2c6c4f514e446d5a4db422788a6a234ad2751cd462db11c347491bc41511cb546b03a8462f84c04b08c423da305f095955f0580a6b396155f85b74606cdbba280ac5b80c423d03668c97e16abdaa5206c83b33d09b2ac2c9a92a7a0744515aa22a92847b4648a02288bf0b55eda335d6b1bac5adb42a98da22dd907667a1361585935245010746d19aeb54f153f58dd62d4d911446da13675bb228caa5a0eccf426ccb0b26a4a9f01d16206a250774dcd53c54fd53d54f93774de93784de5b1966ccaa5a0ec36f45199b4a11e8a02fc2c253464d57b68cd75ac6eb16a6dc8a2a6da8a236d0b756ddd1406129a326abd9b220ec5496d196376bad62d4511bf0add5b68451554a41d86cab11b624aa953851a66ae1053566d0386add4d846415caa9bb4a0d361a32603108d5f098094641a2c68b5a2e68ad62658b16305889a7f6b6962d588d5f8cd15ab354ddab45511a896075598a70a338c23114354dd7c2602561d68c1595602c84629c28ce2f8281c2b36cc9a27eaa76c496236add0175855ab36a2554440d80ecc0eb568b0aa02ecc9b56eacd80e0b28,0x5849073584d9e44d10c20,0x6e0579c584d0735834680,0x678d32b43ad7d25f4d0dd443cf36,0x16126e310735e70c26,0x582d8fb441910a44510504441b8d6f80cc8220c8852228843300e8283430b062e3971e,0x10ce4214f98,0x66eda46605daf5a0d0af525e4af2b36a790692179143350d04130988,0x15f241a95f14bcd5ed6710f24,0x5e4d494,0x1b92433db916e4d728,0x1a0b68315e457b172a,0x19926021a2a68b5a2e567962c58c199669fcc5a,0x14d244e1ad2452137341dc6f8,0x6bc55a8,0x1d493522da1b518d9b34f8ec89a926a31a9169f1a8873e6d6d3278c99b268ca1b24aca0b27cca43296c9eb28ac95b258c98b252c9cb25cca5328ec97b254ca33274c983288ca6b292c9ab298c993280c9b325ac9fb270c9bb24ec933276c943284c922c549c2a0f4d87ac52d73af40af04e599c2a72cca9b2bccb032bacb8b2dccac32d6cb132aecb2b2a8cb632d2cafb2d0cab32d4cb332b8cb832b6ca732a2cb232b4ca7b2a0cb3b2daca932b2cb0b2decaab2c6ca4b5e6d73b5e0d3f2c5283d2c54bd12bb1ad96ba1aea6b9d5d88d5b6b2db5b4acdb62a8eb996bcd3f267d563441f4816,0x40e1a8e6dada56551da8c6db1732,0x11c34150396,0x6b2ebe1345ec04a280eb5969abeab04abec2faebeb3054c123052c14304edf5514060951216b1e8b4a33480ca780becaf48d3fa7c29e820f6cfa2c6683ea8243d94541af562428a022f0dcc22ded5da7d89fc20f83e170194f0119a5f657a469fd3e1504907d58cd9f41e8280a83eac68a0927d89f0a7d5af96c25730ebe19965f5d7d668bd595565d949470d1c25f617d544d1133609582a609182760a182963fd81c608981f6085820608dae144c1b7a588d80b6b396156b61a946e6d59b6d0daed6a05b696a45a8e6e6951eb16b3e6562da2f6d5db5044d5aab6c611306b39b7a58556234f953e46a76dbdb5a25486b36acbafaadb4abb5a8d6e71b716268c7fb038c11303ec10b040c11ae6d133470999547296e4d3fb59e9e2b5a0d48b6a089aa7869dfa788ca4b1ca4150384d8c3620d88b738d4922668982268c7fb59cb0ab6f4b11b038c11303ec10b040c11b734d1833c54f553e8d47a77ea90551158a,0x1d59aa88dbd94dc68a,0x163740f9a33567db9753614dc535d4dd536d4de537db796abd1266e7573c,0x17cb5ef572c,0x19af66f99ee672d9eb42a10a77364cc3b396ce53374857a162856a15cb9673f8cf8a18286034b0d4b2fc0d4cae7d7cd73eece5b3f285d2142ba06961a965f81a9958dd03e68cd59f6e5d4d853714d753754db53794df6de51266e79aaf6e750b94281740,0x6dfd712,0x66bd9be672d0a8429d72a,0x69cd9d057cd98d53292f5485930256dd3a6,0x56e59d954c4434,0x57d998e53285f0,0x4f1562b6d5d3e669fd62f4f39a6a67d140f58cc0fa,0x4f15ba758c9a6a40f13ce4f556314f994d2]))
 (.pair 3017 (makeP 5 2985 [0x4fa53ea,0x101445f140258c907d505d40f58d13e658bd752,0x562d0186be162d6ea16a6,0x6761ad2696141d460105156499ff526c316,0x6761589448d1925369450,0x107d67d0c66,0x1a7f58bd40f4f3975c,0x6c64b15aebda6a40f13ce58c54d2,0x1010589515a589d9f369ad62a58a107a58a562741e4756,0x56311396940a70,0x1011458916358a153e,0x1bb1589915e4e694e068b032c,0x161d6aa10764dc406c,0x114b453100f587d62058780ee,0x4dd00ee,0x54e136241d90364da96204dc576e,0x563514140d55456b1a8a0a28681aaa8abb56941770,0x68b5a2e58b163045a101258b5760,0x158e437da574e102a4,0x6739118534d8256b4d011458d16058a162a4ec80f4,0x58bdd348fa5632500907d58d1752,0x4561bb14e516265365458,0x163258ada022c6483ea81eb17b574abb58b575e,0x69a4c64,0x6b3d780,0x101358bd17458c5782,0x13d241ed9f458cd07d50507b6,0x115940413955895bb1437da574e1139f69ad07967cd6284ea562a4ecc0f4,0x1baa405117758c917c6808b192804b16b74e40a41f540f58bd41750453e66ae962d6ea1522,0x67dc83e33eab1a20faa038fe8c5e,0x501d63241f5414503d78c,0x180c5f0d462])
 (makeP 5 3017 [0x14d8537d62d5e9119a4064fb2,0x19b866bd9b366c99b066c59b966b99b766d99b4432d0a942890c9429d0c742ad0b242d10c542b8094,0x10ac43210cc43190b5428c094,0x67159f867f19fd67e99f767199c066f59cb67059c366fd9fb67219c767e59f667090ba5f2d0a15ef50b743057cd43114c065f997f65f197b65d197d57b95f057995e255c55e9682da0c57915ec6e8d0be42f14c34279bca6e490cf6e45b946e4d0b343290aa42c1796,0x5811744,0x106f678531d58256074c880e0,0x4c6579c,0x4c3979e,0x1990601d42e,0x132e582d980660560a5839706,0x16114cf40e6,0x4d057a6,0x5d896e15b880c4,0x1763418cdc8,0x5af80b0,0x16bd5d817ae,0x5afd7b0,0x156a5a0576c5db5400,0x1437410143655a1569559c092,0x410944757015be416d5bf48c922e40855bd56f00b4,0x41115cf51b15ce6699a6c41815d2574d06157444a8,0x574d061574926668f4b9e,0x58fd9a3571c8ba,0x66acec6,0x5d89352,0x16ee577d7c2,0x15d5409d5d66bc0b77af810655bb92e65b817c0,0x5bbd5e05d8d9ab57596e34bad7625b7d352,0x176c5db5404,0x15c65b3d7ca,0x15c54175024572105e572447e,0x66919a7409978a7348ae9204cbc53263409534aae724b09a641855d3499d9a5572d025573925869b1a3c411102a])))
 (.pair 3113 (.pair 3081 (makeP 5 3049 [0x102a57656e756956b45ad999866655a847990565adcd6a,0x15db520999c5d7cdd4,0x15af5aec0ae,0x102c56bd05756b8566,0x56a9a3647ac036,0x47c905756b91ef68dc3d6,0x666d7da,0x17655d91bb2aec8b74a0c8959a058b75ab5cbeb5d79df620c8aed37daccda038bee56b501c6fbd5da4ac80c8,0x56b57dc,0x41d56195c252d55d79bef40717e2,0x16ec6dccb7637e0b76abbab852ed0b842068bf25acd9975761bf05bb55dd4b5170a5da103458617e4,0x11e341595a75add2905acd32e,0x40ad5a96b4e82b2b508f12d70ad22d6c9984a419975acd6b741595a85ae16b66660d68,0x16b35ad99974a115a44769998569d5a847980ac,0x5b9d7ec,0x15d96fa56e75acd6b6665d9994a10b48,0x5ba102b6fd55a956957e8,0x199c4119bea52095de76e86fcd02a5765be95b9d5a55fb302a6fcd02b56a57e8ad2b7eadf9abb2df4afddbf86fcd7f2,0x58640ea,0x103458617f6,0x5da17f8,0x14814119bea5d9576461815de6ebcb5cb33680e2b5a8f920aeb5e1ae96e95f117095bb50645bad02c5af17d6,0x12b240b16eb56b55af5af00ae,0x182337d4bb2aec8aef35d86fe96ec6fe57655d910466fa975f5779bfe5769b76abba96a25aab852ff50645ffb32eb59b7f4bafadd8dfcadccdff2bb4dffa0c8b76abba96aaed081a2c32b8520ea70840a95d95695be96fe17ee,0x40a95d95695284569199866655a84799056569c3b4,0x40ad290569d05656a11e356959984788b48,0x1c0240acb52,0x56f80b6,0x163c5da976b6082b1ea880b9a2b7aade2ec282d20429132b7e91a30110804109bdc5cd544757017615b15808,0x15be416c466,0x48a80b4,0x199e40755bc489980e])
 (makeP 5 3081 [0x499d6d54184dba,0x1b222e7cd2299457ca40b573e700176667559d667515a6482d5a25771997608ce002bbcbb333aacea2b4cad1332eaec3802d7690467001bea5779766675d9d5675161b56995a2665d5d87005b76abba96a25aabfd5d9576441912b256b5bec520999c5d7d7fea40b0c0df537fcbafb338a4137e280e37dedf82ebcb76add2be21c25806,0x19a85e3976266a99a9577d2ef41955e04bad0285759277418d7635bbcdc2,0x5d8dbd66f8d0634bbc4e8,0x702d0275b815d649dd818,0x5d81785702199e5d84d7a,0x7029c055e15734701554d554db9ab80a80f2a9aaa9a100b99af616c57019b5eaec099e5ccd6c4420105b4108b80,0x416d5bf48c902156f40b4,0x70195bf48b902156f180e,0x5b100b6,0x7029c0f5d85c057045c0e5b05e05381ee02aec2b60aa9aaa9ae668402084ae02e6ab62304104158f55bd41690215b095bf48d1824,0x524174c40797855d81c0e7045c065d856c55af57ae,0x101e5e140b0,0x164340a5813ac86b9eabac814aec6deb3356df18bc173d5d8daeb2dc6a3f302dbd6418d9ab57812f041956ee577dc0b49d08fc,0x573934c,0x19a44111bdd573d0265e29be857459a5572d025497d82e,0x19a470610265e299a760559a5572da3c40944b0,0x420d64a5d354925b29344,0x5b700c2,0x1be85745832,0x5909b212e78c0b409d5d649dd73c5b81818,0x14736f78ba2,0x411583c,0x106357596e34bad7c2,0x104959fd81a,0x66a1047578573f608eb9fabc2c11d73f409d5e16f8d5d749dd2ee52190652efb7c4832abc0b77a5dc8142ec6aebb08178e52195df41955e05bbd2eb4bb90285d8d5d6575c0c6,0x410d45557155c44175be748f0b8e,0x7348ae8204cbc5376d5db1408b6dadaeb6a334a82faba2c0970716d7573576d5db1406,0x1e088ae7ae74b6db830b6badb0cd320c0d362ba4b6caba6c1b6086ae2ae6eb67b455410d7375711a2aa086b9bab8891e2b8a82eaf995c76f9d7cccd12d94b6620badf3ad9a6d05d01b1f3344b651cd98242e82b25aedcba7b6495d05828c1a77becd12d94b1fb346b681ce1cd22c808132f14e69173959016d7409978a6fa16db5b519a5417d812ae8ae72b6bb34ae0cada86db7059c1d7089c1341155d35cedcd2208ab9daba6c11573b51cd5d357450615b755d249992635b6d5cf60ba04cbc53838b6dadba830adb8ae8ada89a55b5d6dc41856dd57492665b6d6d8573d34cbb6aed8d023406ae82b9ae0e37babb6b7cabb63844ae33408d01b402ae82b9aae1334ee0e3344c0aac80e0fb76c5db5c167075a046815a06680da01574164559315cd5709c1c6f759a258f9bdf704d048524964b59297415db90835925828c236080b992ad2babb7b4b3f2092ab42cfea1bb0357326f698202e64a1b2ad2babaacededb085848,0x70956f06f8d6e55bbd6e04194ddc,0x1c255b096c35d8576041695bc40756be4160d7e,0x15be416d5bf408505a56f045c]))
 (.pair 3145 (makeP 5 3113 [0x407533c,0x70956c35d85e12ad86bb0b6c156f17605b0185282d2042b61244cadfad8c80ea0b6b622ec0b602679c285b196c241696c15b0184e,0x1c255d856c35b0905a5b0584e,0x7095c2a5d8574e699d5b070ad6c65b0dc28784aade2ec2b61b85680ead8ce14333cbb01b0505a408522656fd01d416d99e5b10ec0,0x1c2570b17605af599e56c16c0699ce9c,0x70956c55b19824,0x1a3a572105e571d02266855c448f00ba,0x1e12ada4b64b85eb672d8eb68a0b882f20445c75b219a141715c45b1d6ce5b340ba,0x70956c95b2d860,0x5b480bc,0x5b41864,0x709576d6f9576c5719a015709c315d297455d2174b5d190825d1d6ce5b31a3a41755c85b35866,0x70956c6416cd8a,0x1c256f65856,0x7095866,0x5b79836,0x1c255b696d866995d2784ab6d2db08301b65870,0x1c25709902757596e05b957ac,0x1c2570996f0784aaf02ddeb72b7c8b403412aea2050bb1b0810655bb9be257516df6824d00,0x70956d45b5905f5b556dd5b780c2,0x10615b54dbc,0x70956d35b599a77071bdd6055e12adacb69b838cd3b34adeeada8ae5b02ab6d28f15d170f16da68f1a3d572d5d2417d87a,0x70959a770716d66f7581568f55d268f15cb669505f574587a,0x1c25668976e5d39c23420d7c8592974d52496c96015a68570d860,0x5d8586a,0x709576d6f955c66edadf2aed8ae33408d01b402ae82b9aae13838cd13846be43c255db576c6811a0357415cd784abb6b7cabb62b8cd023400d00aba0ab52b84e1cb344ba4b846be43868b402eaeb3f3412824aba8b3fb874bb137aacd4ade0df120caaf02dde975a050bb1adcaaeb018d6d670f968068215ca70fd6da5b51c3c6694ba2bde3c2550d96805d5d5676f69bdb412567f702d0275b815d649ddbd65bc17c6e1f3872e1a1d2576e5d3976c6819a0159315c26689c4062316495d314a05929a0756c1c367858e16b86a5be60154907039c1156f9882,0x7095c425d3d74e5db9834,0x41710225b215c75b45864,0x420d74d5b256ca71016cf5b1d888,0x1e12b884adf2e9eba72edcf10d5be592574c52417857045c36620b00ad33b4d0ad82b86e16386adecae98c45784ae213886c02ae9cd342b86bb72e9ec45592574c70b5805524181c,0x7095c425b3d6ce5b3105d40915c870dcd9a,0x1c4770dcda2])
 (makeP 5 3145 [0x17225c8d7255c900f8,0x564d9795d60d44,0x42bd0b042c50ad42b997e65fd97c65ed97465f55ee57c15e6578957157a572c,0x19b2661d9cb67059ca66e9896,0x5c7571e5c8571f41ed72040f17225c8d72558c40f8,0x5c3c0ee,0x5c4189c,0x5c3989e,0x5c597195c5d0795c616275c457155c4971340e40f0,0x58d57296608eb0,0x5cb572a5cad72c41f98a4,0x5c413d2,0x5c110745c1d6175c398a8,0x5d9d7065c158aa,0x171f5c793e8,0x5ca172641f56335c9d71d5c818ae,0x5c980fa,0x5c8972441f19f55c956345c9d8b2,0x14b37131010,0x5c457155c4d0785c510395c59719589c0f2,0x55d598a5a0ceb4,0x160f4cdd9e441c96134ce97a6,0x4011c5d5d6564f5a098032d16b08a67adea20e6b07a66eb09ae06cf21bfd04d5a290055bfd8bc,0x583132e5615990686100e,0x7175759593d682717d60b7181b4538babacac9eb4138be826ac16e302d12b7e2dfa0714cc96115a2904d5a256fc5bf56fe678d70358480e6,0x5845b092e04cf19bf1073584d3415c0d60f5bfdb8c67919e35bf0e00,0x1c5f582dc6078babacac9ef185c5f5bfd60b7181706b7e38c2b7fae00b412d12826a00ab07a0e4cf22674b09ac22839ae0470140196115a2dc626e056ff5bf570241cce06,0x1b815bf4dfe,0x16fc41c53325bf98c4,0x169071918ca,0x16004c4106e40c5313582160741c064e,0x110c40296f45801602719dbcd5bdd6f541b90314c4d608581d0705becdec])))))
 (.pair 3433 (.pair 3305 (.pair 3241 (.pair 3209 (makeP 5 3177 [0x157b447d9e258201d4,0x1003439d6fe,0x110c4029602719d79a,0x100b5a495786aecd092d186846016abc357a69396f4343300b55e1800ad0aac2ad1cb46b0015a15585444568e5a3568f0282c16b47b3228282c18c666af688fb3c4b7d1a21c63400d68758116f75be106f678531d582560741c16f937d2de8d2738d2c00d0e76dfd6f7343b8c6800ad0aac2ad1ac0056855615c685a3968d664505058311115a4160b632b8d0b4720a0888ad20c645a31a15684da1658055865815a4e55e9c6971a9c634005800ab0ab42ad1a8283322888ac18b05b1998d6,0x1a156859601581579a,0x403d698587989e,0x10516b4969f6960e52,0x1bcc5a5d75b52c575852e14ba52ed81d5a45c6c7798b4b38dcb48aeb6b4bb1bd767694158c6ed98de,0x16325009bbd41f481e,0x10184365790,0x19ef67159ed67a99f167b99c667019bd672d9c366fd9c8671d9f267ad9f067090b95f2d0b643017cd42ed0a05ef50bd52f197e65fd97c713197b65d197d57b95f057995e255c55e9682da0c57915ec6e8d0c3530909d6f29b92433db916e51b9342cd0ca42a9796,0x1c67443170a,0x10056f510044019312,0x15856e2997642910a6664110355fd58056090a5413cb02,0x1600719dbcd6df1318581d6fc,0x5a49c5d5d6564f7300cc0b2eccbbab10cc4341cb052c1cabfab08a793340d621980660597665dd988683960a583957f56114f26849a15684da16668157658055865815b023714de6af41801b302b00ac1cd5e911e67796026f450e2004b585660198165dd6016f4560a583958458098e8de92008cbab8bc802aae8e3ab7a8803209ae34aaf688f223ecef33c49870c890015615b8763a2f7e852214cac130a44299976560158255fd803ab06880ac02c7771d9100413d10340216056a5dbcd300b60465d958055fdb8a440130e4405319413d008581579c881b1004c39580413c202e3b370e00752c575852e18d8,0x567d7e040f9532,0x6e2da25689da26686da22660998365e9636591963a5675bb058d5639567162d69619966a598f2,0x5f09a2f68c1012,0x105266496a74661c5b5c5939c68b1ac1589971a41e4e32,0x5655197712975c5a8d6a55aa58f8,0x5c6c0f4,0x5c698fc,0x5c6107967cd71958a98fe,0x5c59900,0x5a990525a9d902,0x1c7b5aa96a45c4d904,0x71696a971f5906,0x5a9571f712975c5a8d6235aa1992716da2e68b16305899908,0x466d6a94fad7225c940f8,0x466d6a9712975c5c89992716da2e58c1574,0x5aa5c4a5d717226649c5b68b9630466dc875c9972541f07d6])
 (makeP 5 3209 [0x5c75b90ae3a83dae40b912e4a83e20786315c99a7f5c897285c8175c,0x567d32a,0x1c4a5d716235a8d992716da2e68b1a2d58c162658b1b16b90ab11b894bae2d4680cad5ecc938b6d152b3c82a2b3e81f3790d192b2c8cd3910dc59623712975c5a8d5964669992716da2c5899b11b894bae2d46acb2334b8b3324e2db45cd163456b182c4cb11371a712975c5a8d623565919a5c59992716da2e68b16305899b8dae30cf9aa897135aa9c7b6b0590cb8ca0f2b8c2738e2e2d54e3dab2a8cba3308293219726721dacaa32eb8b332482938b6d162c4cd60ae34b8ca0f28cc0e71c7b5aa97136402d4eda91713712975c4148d4cb5538f6acaa32e05272256a871696a96b2cb52b894bae2d62b57b324d1938b6c253790d15207cacf3229e252eb8b543324e2db454d172b3cb1838b4b54b8fab58ad5e82a2b3e81f3790d192b2cacab894bae2d468cbb1f1906,0x1c73712975c6649c5b68a9a2e68b1a2b68b559e58c1626588962c695d9ec437d0385f0112c7798c7a71e16a3588d08a722d59c65e97585ab96a57215c895aa1908,0x58a4074,0x17115c4d992716da2c68ad6265889c5c5c69ada5c5971c5c5107a41e191a,0x5c718fe,0x1bcc5ca9a586a657425cb507e6964c70,0x172c5d11530,0x17065d9d8aa,0x5c1d9e841d0c2c,0x17675c11c925da570b6ded70e5c35926,0x16ac5855928,0x712975c6649c5b68a55997894bae391ccc938b6d162c4cb522d46c825d756aa5ab5053664d92a,0x664d59b44ad0385f09c7b68bd59560257c25f0583860dd80b6028ef4,0x5c4571441e17155c7171a41e991a,0x17166b6971a5c6571541e5078589c072,0x17116649c5b68b1a2b58996227261932,0x712975c7231992716da2e68a56305665c5a5aa16a97259c9a72390385d756aa566dc97414d92a,0x10745855705664ceba,0x722192c,0x1596712975c726d992716da2e68b563058b1c8958b519a723993a,0x567197a5d60d5c,0x113640f9790,0x1c9f5abd996415162d5ac5912,0x1996415162d4719760,0x5cc40fe,0x40556a058e97305cb9946,0x4204c8c,0x40556a058e97305cb99fe41fd64850a994a,0x588189c,0x181d5a5975b414500f4531698587994e]))
 (.pair 3273 (makeP 5 3241 [0x41d90365c356204dc589c,0x5635035450d76a,0x175b5da5b863950bb4ab1a81ab2a5767694158c72a9051607576c,0x52c575852e14ba52edc6c6eb0da85c705d61948ba1b3feac938e0ca65a7dcffad3eac93956ca65d0d6a172ad948,0x58bd72467d5a6941f163458c907d5c9ce4a,0x101956740a8,0x10135a75bbd72b5bb05c7d62d4f1dc9f5ac995c,0x1cac405117771c577e,0x603101952d597a5671054567d940,0x1a26689da2558e964658d9a965f81532,0x4d1d61658714aa,0x40d5a515e799b8aa2503667a16164d493ca,0x403d14c587962067a5077585d61f452d9e5585950c,0x134e585d70758798a8,0x1706679596c,0x158d5d6d8ff72a176772d5051563100e73ce828b03aac6201cd28b966bcf33ca9a72c2eb0f33d2dbda6f661c5da596e,0x5c31952,0x6794296,0x5645a9d6b22d4eaeb6dd6d5916a75cb840d56966b496975da5972bb3b75b72e1cb45da5697414500e5a5996eac635a4b4bb954769403d61e6b1a81aad2ebb4b954e5a2ececb972e181d679d76971b97675c196985c419e941dd617587d974,0x1767585170641d196c,0x58793d2,0x1352585d34e588197a,0x679597c,0x562900c5a5112b405975d566dc97414d6155ab159a469576772f11295da5cb444a9cb346a597e,0x405563a4621a96591942a41fcc76,0x4365962,0x6ec162d4f1d1685675984,0x4049986,0x101158a116258a507a58a93ba58959f3589d4f4,0x100b55e18f0,0x561d9785d60d22,0x7305639660d7585cb8d40])
 (makeP 5 3273 [0x727d914,0x1ac367d5a69503563458c80fa,0x4fcd994,0x159f4f35996,0x6ec162d4f1d95c,0x567c07c,0x712975c6649c5b68a5a2c5665626723158e7315bb17798e252eb8cc938b6d173454d16ac60acf2c58ef31c4a5d71c8c6649c5b68b9a2968a9a2d58c1599567962c6b148463894bae3918e4da02ccc92256e2dab36d15345cd14b45aacf2c60accac58e44ac5ab8fad5e846b75d712975c726dc8e6649c5b68b9a2d58c162c722562d5c7d6af53851266129a32466993ae4ba0a6b0ab7695c2d9e76075a555859a565881b86aed2b85a0ecb862eceb822e0ec9c5c3907767a570f585d7675c11938e492d58e4f3464de4301881f296aacfb2f4ccb1671c9b722562d5c7dc9f5abd996567d6b240f9c5269611366f21a32722dc9e5d756aa725d61572696ad414d6ac64a2b2cb52b942b57ab3eb593464e293940a587319cc07798d2c3324e63ab1cb1ab8a4e2db304d17345ad14b454d143458dda2c60b162b32acf2b12b133980e62bbcc696199256396357149c5b6609a2d68b9a2868a9a296ed14b15d614b852d54bd58b1630562559e56656916095caf6ecd806ad2ae4fad64ca26031c6c6e2d7c04365bba7798ac52d28895b4b080b2ebaacdac6a829b304b562b34a5d2eceb166582030ac5b95eddd32c1cc9398ce63b990e2db450d15345ad172b12acf2c58b1830126ef5c717319cc773210134051cbb562d00d5a551364719992dd82c5a9e3ab3ad62d69544d9019664b988c051992716da2d68b9a2a58b16305679c716ec1bbf58b51774065cb143657c071e1b8b6899a276895982660d97a58e964658d963558e559c6a5905463cb976809ad3a8baac5ee56ae3ee4fb32cccc5f01b8b6891a23686da226609983713197a58c962f567562b58d56395671b9772c999c,0x7319cc75a4dcc85a75cbb5a797285c9c0fa,0x733d69c72b59a0,0x1cb1567d6b2436503e71497c06e2dcb2660cc72,0x41ed9f45c856335ca00fa,0x733d7237319cc75a4d62b73216325a75e67ad38cd05c79720799eb4f398cb15ac64b9420fab19ae4ecfa2c5a9e3ae3e80ca808acead60e4fa0a88bbb349cbb799eb16a78eb8fa0328b42b3ab58393eccab3499a6,0x171e5c7d760,0x733dcd458c9e67b9a2b8f3760b8fad60e67ac5a9e3b98cb49a032acea0a8e58ab3e81f34649e0303e44d9cc6731dcc871c9cc46c64e38b77ee63398eac5b990dd822ee9e6b976809a2eab17a7e6d61b3eaa06ac6807d4051cbb404d1756ef5a696ec13f31e6af80dc5b304cc1ac6ab1cb2c9c9f73459aa,0x6ec17235c819a6,0x1ccf562d69544d962b40616b0727d59f41519965ac562d5c799ae,0x733d71e58ad9ae,0x199268b98b6,0x71cd4dd46519b4,0x1c73733d58e5e859ec5c48d32,0x162a58a18fc,0x71cdccf40416255a697176ec57a167b17125c6107967cda6b5c659ba,0x1cb3679534e6c2ed2a33d2b1026a481b2352cf42fa8b0e201c9a70decc3c,0x72d19be,0x71cdccf562900c44b16945e850165d756ab67b17125ab5b17414d99363f16ac46956155d9dcbc5da59c0,0x404569b58a171b41e962a4ee971c58957175c613e6,0x5c499c4,0x1cc55899bb360957d552f559765e54de564d99268b18b6,0x16947300d56,0x1ccf58c16327361cdb7371cde78e6e67ac60b1939b6e6c39b8e6f2f42e70b3d8e6a338dce473519ca,0x733d9ca,0x1ccf5a717277319cc75a4dcc872ecd3c])))
 (.pair 3369 (.pair 3337 (makeP 5 3305 [0x45a1976,0x1ccf739dce458c9cc6731d6937399cc87361cd6503d013688d07d5f01ce85c79cd95c7dbbf58b53c75ac159d72c50d945dd9d2,0x6f310df5f018f4,0x404569b458d9ba,0x72b19d8,0x68ac32a,0x736562d4f1d71f406559d5ac1c9f5ac80a8,0x1bcc733d632731d69378e6e6339ccf1cdcc67399e39b99ee6e39d4e70af42f1cdccf58c9cc6731d69373a9cc87361cd6404da23503d7c041f50df695d03773a1cd95c7d62d4f1d6b05675cb14365bc5674b3d8ce353750374651a576649c5b68b5a2a58b159e73ad58e67539bca6ea06e8ca34aecc938b6d16b458d152c58b132b3ce75aec5a5858d5c5266094b3799ecef5a71de638e6e67b98ce63ad26d2c2c6ae293304a59a97ca5aa97adc5af8086fb4ae81bac44b8939c2e6f39b8dd5b04ac0621b2de2bbcc733dcd9731d69340dd712696169c7379cdc58d5c5266094bd6095de6399ee63ad2681bae24d2c2d38e6f39b8b1ab8a4cc1297ac12b0135a7595aced5c8d69d676ac5a8b439d8e562d3ab91b784de4af48cee5639bb4739dce47798e67a026b4eb4b0b91b95ae2933bde67ac64b93a0fab94281eb91b2b569e72b158b5a556b0727d6b25ac532a,0x16e55b8d7ac,0x1c3a6f54dbe,0x7095c3b5ef1c265bc1e12b84cb77adcabe441955df5bb9c0b5b7d43766a4f1a,0x1c425b6d872,0x73d1e12b0e0dba,0x7095c427091e12b884f095c425b5d6d470f15d16694dacb6badb4b6db0fd5ca5b4d6815d5d68068217bc6f6d436559d842,0x7095c4273d96815d5d68059f904955a167f70e9c0b50dd7bc68255d46f55876,0x1b8b5f010875dbd806683da0d581158552e1b8b66417c04219772601da1758090de52c98e15dd16115dcd60f5dc16005dc5607693dbe03320c70a10c86e300ec7ab42ed0c2c04b062064e601981582d60a5839b816e313c6a5ca970a59349edc83b7e63c98e863958ef63818f763858ed63a58e363ad8f063918ea639d8f363898f963d18ee63998f863c58f663b10dc5e656fab0320debe033208192c16843300ed0c2c18cf031f68443034c0caf3488aa20e885a0a0888371edc6ae390dc6c128382c10818a64cc7931d0c72b1dec7031eec76b1d2c71b1d6c7831c8c7531cec79b1c4c7cb1e8c7731ccc7c31e2c7b31d8bcca0dc60363d5720,0x5dbd806741ed06b2fccc03304cbfb2f2cc0b306cbe32f4cbb32f6cba32eecbc32faaf72c14b1aabe0ac9ac1cb1cabccace2afeaf12ae2ac22b0eaf4ba1568596045805b875815744bdfb5856641a18601d0865f01a22688da1c6879a25689da266891a1a6885a206875a1f686d62b58bd6145879636591963a58c959858a162558716215675ba15efda15684da165805b8756196056645b7f6e2110c581d6005bf2c18e889a236871a1e6895a276899a246869a216881a1d687da1b58ad62f585161e58d964658e96325661628589561c588559d5d0af80bb92e1010e,0x56ed9dd57f8440,0x55f931e,0x56c9205480d4cf43d59f6,0x56e921e40c153456e99822a68cedb3b8affa0da9858c1d531676521c57f54dc,0x1cfd56e921e487130840c153457f53b8,0x7119c2a5d816bd5b0199e56f9b6030d986a,0x1c427884e233344f095c465b1d6c95b2d888b67b846be430c4d94,0x5cc1946,0x1ccf5c5d902,0x1c985c5d932,0x1ccf5c497115c4da06,0x5da570b6ed2b85b70c5da507640d970d653ae0abb3aded70e6e1abb4ae1683b2e18bb3ae08c935c350765c14e18,0x6f31ccf404de67a026b4eae46e56b77acd55ac1c9f5a757236ef5cf069a5cad5c79bb0733559f5ac93cd71493f369602ea,0x6ec5614,0x71cdcde53750374651a5766490df716da0e])
 (makeP 5 3337 [0x1bcc733de67b98ce63ad26e833990cbb69616357149982731d6937419958,0x162d4f1d71f406516856756b0727dc72415199c,0x159f5ac913671494b0,0x4151a16,0x16b0727da18,0x1d09562d00d5a550184719a1a,0x6f31c73733d0df7421a5740dd7127371ce1799ece27798e39b99ee78398ce70b448be03756e84ad388b6b750d0a4049a1c,0x1bcc733d019562d6954061a1a,0x6f31ccf5ac56b0727d58b6655a16,0x1bcc733d58b403569574410185ac1c9f744562d5c79bb04719a18,0x1ccf731980938e2e89398c80a3448be03a10e87b9c8ac739ced0958adcf04051a245f01d12743d58e739d81e2c629e72c5ebc14f5dd087391d095a7171e41eda14,0x71cdccf744d630736dcde73910df695d9c6,0x1d1358c1cdb739d9c2,0x733d014744d63273c1723500907d5ca0d3c,0x1bcc733d0127319d137455d1668896305f01cdb7451cdc7379a1c,0x1cc6744d6307455d16745de67ba26e8bae46e782d2ae882c5ae88ae3cb9029a9cdb73c1a245f01e67a024e633a26e782e46d122f80b4e2e3cb9034d4d0a7371cde7451a12,0x58e59835cb8eb0,0x567d6b240f9c527a30e292e54dca972c714907e396ae84c91696172f7465cc17240fc0,0x1d18746572f7798e8c34b0b97ba32e60afc0d3cac90f46172f7465d015d09743040ae56c907149d015d09743420564867f8e60,0x56e19d654b842e,0x1649525d49052894ef6679c0847d0a1c,0x54b152157612d1651aa962a42aec20c894ca05694823c8ad4ab4e0564775c014191806,0x12b26fb0b5a,0x55057f8,0x14ea479d336,0x415c3e0,0x15da4a9101c47c91e956b5a44,0x41195de73388232904aef2bb6d20504666718605779482576dbf14071bef53a92a45f1135b4b79d1e6fb12bc0f6abb4e8fba3c96f2bba96a25aa9af34814ec655ecabd96f2bba96a26bcaa0a068b0c20eab0ca6b696ab485d1e57692a4690a038e91ab5ae8f25bcaeea5a89af2a8281a2c3083aac329ada5aa8f4a3e4d224af102c47c15af415d5ad47b501c4ac9a42,0x14ea666d1e753b199c6fbc904,0x667105753b03e0,0x4af1df62058a412b5ed2656b501c74943da,0x40ad5a94a651e041595a8478d5a547911d84775330]))
 (.pair 3401 (makeP 5 3369 [0x102a57655a54a351d8477599966615a84799056476c3c0,0x15db520999c53b055e,0x4b786b6,0x1d27520552c5485d2a41198605779d254a910645f11a56,0x40d17f6,0x41912de57752d54d795414d61a5a,0x199c52097e2,0x53b1057748d1f041917c447a5a56,0x18232a58a90ba54aef25a2e92332ec07104674912d154b152174a95de665d1d64a05d2974a1d2c57692b26972b5a8eb2502e94ba50d76928174a5d2854b15214b45a5ca40ba58e97a3e4c3034c12bc40b1d2756bd2b2747d5ad5209a4c,0x70719a76f758156f795d166955cb497d47a,0x5909476544126866a84d8,0x123048b00b6,0x577d06557812eb66acbac,0x15d6409d9a954404e0,0x49d00c6,0x5759a6e,0x54499a949a90275459a70,0x58f99a248d88a4,0x1043571545a7846a2d09059a248d924148e5be74911239417447a,0x151649c5356,0x12e741955e04bb1a78,0x49c5516418c4ea,0x1bdf668923658fd9a349108c2,0x47d14ef47dc0b0,0x1d3d74e55df74d506554585d8,0x1d415459d3e74d5a72,0x56f122453bd852,0x4109bdc5131447570150e48c1808,0x148666a4f1c,0x66a104757852ec41952e7577d51249a9a8a,0x74d5065575c5dc,0x66a1047578548775195167a8c823abc2ea12bae97720caaefa90c93ba04ecd4aa242e75e39486577da8e])
 (makeP 5 3401 [0x163c5e15b1e287c80f2f0aa77a3e8ea0333c918301950e7045c0853bc87c,0x410563d56f505a40855bf48d00b6,0x41195b4577902d54b152174a9d3154b99d567599d4569920b56895dc665d5d87005aed208ca962a42e953a62aef2a5ccebb3aacea2c36ad32b44ccbabb0e00b806c0b12b2747d5af56b5482415d99c53b11f015e20c896f2bba96a25aad205205860700dd2774b101c56b51f274bda60,0x104050e143755a54ae426d09355a0092,0x4121497747564b55954aa420d64a529949248d9344,0x57599ab418d2f049d1a6a,0x1080590d47f51f90295459a9c,0x126a49b9354,0x4bac0ca,0x66a55df4bbdaa2,0x66a178e5545d4975215577350bc72aa2ea4ba90aabbd4275055517525d48555d47f420164251e55126a825dee9ca8f28402c86a3fa5e0d3c49dd029409d64342014795449aa4,0x66a10275e39aa4,0x5449d5449ddd394bbdd427505aa0,0x425daaa,0x14ae426d0934125aac,0x15615571a04680d5d05735838,0x41055bd51015bc4169d4a56f844c,0x146d411125b734882224b6ae7b7ba8132f1492daba6e99249c928b34c8302ba4830a4c025569b04a2,0x4109d4451315c05e15c1170214ef74d122c750d820,0x19a76f7902a,0x104551d1d5a574d2604185264496dab8,0x7569d5d66a17855235d3b74fdd3a519dd4d6c84ea62aa2ea4ba90aaba91ae9d3a7ee9da8ced4f5e39d53410143855a5aae,0x1d535909a9e,0x155175255577521c1c669d6406f75815707dabe,0x10495e39aac,0x15676f6dac2,0x19a8410143850d956952b9ac4,0x5928106,0x104551cd5d3574506151d04c8,0x19a4409978a756124e491d9a5499d927248e82f892926441855d1498124e491d34a,0x1438758d56a426d5615571400,0x19a8590978e51e5aaa]))))
 (.pair 3561 (.pair 3497 (.pair 3465 (makeP 5 3433 [0x1042570144c7511785756d50e48c1c0674d14ef66783e8,0x104551cd5d357450615749d6549995cf498d5ce66995d0496d5615571408,0x511550e7565c11756d78570214ef688ad11550e4105d4a56f522c4168450d436ac2aae3ab0bc2b408d02b40cd013400d01b402ae82c8ab262b8cab52b9aae13ac6cd12c7cdefb846eb02090a4ba924e8eac96ab2b591d3a74fd48d74edcd424b6eaf3a74a46ba76e9faf0a9273a9ae0e3ac08202870a1b2ad2a572136d627535d5e7599aa8ba92aabba90a36ac80eb2b57d438758c136,0x51f9aa8,0x590d02951fd5166a2c938a052cd5ba7c97834f551275b1a9c,0x15d674d5a6e,0x420d4a2592549040797857475c06704550e48c1a80,0x1d58759925b707049c,0x680d5d05735830,0x1ead3ae0deea8da25b558555c6811ae2,0x1d697525d48555d55175a1d6d75c9d6b558555c6811a056819a02680da01574164559315c657355c270719a25901d6775a963e6f7dc234201048524964b59294975595ade,0x4201048525d64b5595a492090a4bac94b25aacaa5535bd9a252a92365299ade,0x5901d6b75a5d4975215575545d6875cdd6d75c948d74e9d3f74edd6775a9ae8,0x1d7575cdd7075add697525d48555d55175a1d6d75c9467757548d74e9d3f74edae8,0x56e19d654bc430,0x15cd493d5625575406,0x75e102649219a5417d5d1499d0614994496,0x15625575408,0x577d2ef544d065755127775b95174bb526b66a84de,0x544dd7b75519a9575927749d126b418ca2e,0x104055a54397350ab4286ebc72130d7c7348ab3a86cbc52128ebc3af2e0e2ba092e35e94af412556a42715625575400,0x17857045810,0x14f075f950f47d5918a9e08fab82a1f8667980c,0x58f178550fdafe,0x10485261492592d566528dac8,0x15db520999c53b4560,0x56891d76750a5e,0x5761997760c504,0x1a04680d5d05735a64,0x496525041804a6,0x15625575b0a,0x410de11a8b6242668945b48dd5c548e92424175be7491447c])
 (makeP 5 3465 [0x4085225543c0b4,0x5e15afe,0x156652ad4a7420c946,0x1d595118a1e,0x1d7970704b8,0x12e84bb40ca,0x58f99a248dc8a6,0x14754995061574526151cdaf2,0x49c9517418d9ab57810654ba04ec,0x1552760155875f5a26aaa4ec02ab0ebea100ec6288cec5244aa87a0b4229645a82dab7e918b625d8a7631080511dbdc56f950f416c462,0x76290835240c92,0x41214985249d81592d5665929b26,0x58fd9a3518848a,0x6f7d9a248ddb2a,0x52015177645d6e544dad8,0x577daa2,0x51b925c6f75c1c75e125266995d2418526141804ac,0x5221a473b10ec7b63e6f7d48e7621d926ca334491bbb2aec92930ab3294eec5b64dd9252ac930,0x409d352,0x19a77071045605583c,0x10457348a3aa08aae9bb20bc528e6ae8a0c226549719a7767181575e1bde51d44c2,0x5261a482930b24aacca55a106b252924cd1246e4a776294ab76059a2762c46e,0x199c5209bef4071a5e,0x53ad1e869d68f433361ea666d1f140715ad47c80ae,0x75504ee,0x1da17551a70,0x14685901d785e29b1a,0x1552760155875f5aa93b00aac3afac1095c076495bd48c9042570105b513445a8402082adebb24b1ea88c91a3625d8a7631080410944757015be416d23256f5b24,0x19a8590978e51e9af8,0x16455239562557540a,0x1d88558955d6805a0257095c66689846,0x129a40ad5a96056ad4b29a40ad1e156a505647955a847651de66615a50f1aa5eceab3a8ad32b44e01265dd83665dc0256999d554bd1de4a415a741583ca]))
 (.pair 3529 (makeP 5 3497 [0x590d029765d2f0520151766ad5d651f9d54544c4e4,0x15625575d7a680d5d05735c1c5901bdd7670100,0x104451b95cf4971d996f755d37071a6c75e04a4,0x558955d75e9ae2,0x733dcf673d1cf573ddcf373fdd007461d047415d02723de12bc25784ae21388ce15399ebd62f68bd8388ee2438acf145c56714de26b8a0e6c9987672d9c167299ba5c457155c5171341e16225c49c4a5d7199268ad80852cd896e12b884e233854e17388ee242f76c4971617265c897236b3d03c6b41b8eb15d7275c91682e1738a0e28b892bdc2ca4bdf2fa0be8af9cbe7af74bdcaf6eb2a2ca6b283496d08b420afdabe8c3e16566bfe836abfcd3ab3b498497f1bcc29356555bcd06d57f96f269d56f14ed3030d7e906c57e5afd20d8afca600817abea06b3ca3498bcb21e687da99a04e678b3c9c585c8d8b4,0x733dd185c7971f7135c585c8d912,0x6f31ccf74617237169dae5c796b07285a34,0x1ccf7461daf5ac1de63a30d1a5abdde6399ee8c2d60e4fad5eb58a0a8d1a727d99658b571e5c7572067d1633799eb902e3cb8ea0f67215ca18b2,0x7461db0746dc535d0972b5ca9e29b2458a4,0x7461db0746ddb15d0d7424204e88,0x15f86bf0ce88bf19d257e55fa4bfc0d8,0x57ddb66,0x48455b6408121069c9b68,0x198f55f10f4662c992,0x48115b24809203533957d55f9b6c,0x48495b640812106e99b68,0x56c51ff6630994,0x5409ba4542dba573f9db873e95b56b649012406902aafaabf299ecc7b9f8abe299498b4165b72,0x56c598c53243fc,0x15ba487521c40c153357f5a6f6770610,0x15b2481120343e54ce43d19f6,0x48455b64081a724be95f76749ce8b3a4afd20d89808bf45fe,0x56d902057dd212642497c33a4afc25f690825ea9d057e92ff41b1ba64bed30267445fc,0x416520573f01f4,0x67395b973e9578421976f402ded83b5ce8dbb62ed92b6ad39bb5aabc2b72e7d2f54bd6af5cbd92f50bd4a016e7cbb74c7d39f0a853b76a80bb6eedaa0b2dbc53fd50847e59d0747150543811fb48295f36019cf96635a0d683d4b153295854bd5bd15809c6d43f920874e0eddb4e8ede33a0e7d2be6cc6a99297a3b7ad38b9a867394ff54211f9747150547ed8066835a0f5615bd15809c6d43f9208416520a6371d4b75cdd7675d504050e1d7055a509b52b90937531ac2dbe73e18fa6e911ff76fdcfe4839b80,0x15026e91db9542dba56b7481839fa984243ca9a33b83046b64902a99e87eb5f3533d98d53290f54bd598f07d33a09012afacc7aaf8cc5a9940f56b76ceea44430b6b6ad39bb72dd2a0b2db867415f366354ca4bd5dbf48380b2,0x48855bb4c293ba,0x56c920443f14ce6be6a67331aa64a5e887a331e0f9674120255f5b6c,0x56e90304875a6f4c215336770606,0x4165b7c,0x770ddc57711adab4e6edabb76d3a01659d057cd98d53252f469c5b8c,0x1a0e662100c])
 (makeP 5 3529 [0x155a557d408,0x19a451c126241855d1497924651cd78a669404c,0x6971a5f6981a666979a5d56f55c5572564b57055c069a15c361f588c699dc09b476c4fb88c4089788623988d4170f0ec4f2b8e82f2b90de25474a50aac884192a564a52955b05281adf20b6adfb8507866049783733abc1b33eccf30dec36b0c6c3630e0c3530dcc35b0e478461c533e,0x66b4cd4,0x5d556746bdab3aaceebab2925069671167657c567a41a95f259f175659dd494,0x41a0ce2,0x1a48691d5eb57959b541995ea59b1b9c,0x40c15fd67719db57fd3084c154da,0x17ca60112c75f15a386909a4356bda405695a446905a3f53d586053d150353d94f356b161a56a55a14b8985e61758fd618986161712e14b912e34b81a356949a53568d5ab66aec2fa6acd6b578166695aa68d97820f620aead72f04a376045ad42c3082b35a841595a7477d01a56800aaad3b02277f6f00a344d7535a41d4a80,0x76b1b56,0x484102056d95f776cd5f666394cb484c5f2,0x15ba4871dd0487ca6a,0x15b973e95b569cddd4774d5045431adab4e6adcb9f4eea3ba6a822a1890020b2ad924069032404abf29a0abeb31e0f6532d98b55f198c56c505956c9203480957e55f598f48189a0,0x15f24bcc0d4,0x15e8419d02e4bc55eb57a80d0,0x166b41999b559b15ea59cc0d0,0x4131573599909f5d55378,0x5d51bb2,0x59c80d0,0x10b85f2da48691d5eb579506866d4bd4,0x66195e766155e366b1bb8,0x5f3565d5d5967859e5392,0x713197d57a56575d45cbe32faaf32bd2d96d75165f1c4c596504a579965a59bd0673382ce48342ce6af5acde817019d66e5969659412965b59cdbb6,0x19c566f99c667019bd672d9c366fd9c8671d9c2400166565f997f65f197b65d197d579165857b95f057995e255c55e95ef5a0c57b10cf6e45dc9b728be6acba85faeacaf7a7319bc5d5565c42cd0ca42a90a842b10c843310c642d50a37728be6acbabab2cf09cc57c906a59eddde597956c777d7536619ddd579dbae,0x1b9242e0f96,0x55b5ab6b39aaf883099bc5d5565e59ed39a,0x5961dda599175355c9308,0x55ad9bc5d54cb8,0x59a5dd866b166e775dbb8,0x175065f197b65d197d57995e255c55e972f8cbdb2e8cbeabccaf12ae2af4b7bd65f997f65f197b65d197d57b95f057995e255c55e96831a0b57b15e46cbaab62eace6f10bf57bd9cc57c906a77595f157b5388baaacf0eef3398b3dabe406a7370cd9b360cd8b372cd7336ecdb3368cbf32fecbe32f6cba32fabdeabdcaf82bccaf12ae2af4b416d062bc8af63de465f197b65d197d5ef55e6578957157a5a0b5791cdc335ecd9b360cd8b372cd7336ecdb3368ef02f7aef132f8cbdb2e8cbeabccaf12ae2af4b416af23bbaba9bbc2865a1528512192863a1568592168862bbbe0a759a59ac6f0bbaeb372f9aef13bc8b2d2f96dc93358b34b746865a1528512192863a1568592168862b77dde06f2bbc68002bc8b2c2ccade55d4d986579ddd777755e4682d0005ef5bc6,0x14417564a1a,0x1dcb51a987f5f1dbce])))
 (.pair 3625 (.pair 3593 (makeP 5 3561 [0x51a5bd0,0x15597614abc,0x66919a76f75a626985a6359058b762ed78a573d5cc574d4575251dea5f21805493192624a0de966995d2418525d7619bd2,0x5924106,0x1454708c480,0x51c95505559478668947d52154345229235513908058fd45c490d346,0x155a557d404,0x12386f9d05d490c476,0x155a557d406,0x1bdc543544848bd05b511cb7c,0x14a85291bd8,0x53b978575f950d47cdc1566791f648bd80c,0x156352a14a4527c106,0x12405715be0,0x144154352234169d4a48ac44e,0x48ad05b56fd22f408550d488c0b4,0x66895cd6971a5f6975a6677c55bd570164b49352355191df65151c3abbced332b9ad2eac96ef8ab80ef93a5f49355c55191be4300aaa72aa8b1e2f8ebe32914ef73102c413100c3b2c7cdefbb96a3ba8f8a4228e2a1982014544901c2366892356f82922a482ac6df377d143a77dddf55245dee5121bf0,0x5f1d881620187651f147150cd555553d7c662094774200908,0x7551d6e545526966a59aa577d26d41945d4,0x66a143252b10994245049425551155a14375e39bf6,0x574d25e41852624969ab8,0x12e941955df4b9551049a1352,0x5245492558d4a85929083592549f5241be8,0x151475b9d9874d9514418d9ab49d15e0409d06566a55104b944e6,0x148374cc100,0x51edc02,0x1560556db0a,0x58f9bdf77b563c61d5de7698da5b6989a6169758055f217c755a55cf57315c0772d87e61d9df2519543377e97bc522da08558155b5729b0a,0x6f6d0495e390955445bf6,0x19a850d9567410156952b1c0a,0x1246417d9a549255d149880c2,0x19a477f14324265e065e29c1c4969c0e])
 (makeP 5 3593 [0x619586961d18666191868619d8734afd52454652854ad12d64a452794a9d29c4190592,0x697143a56f5080512104277e0b80,0x19a879a87c00a3dbbfce015e3964268f6b212100a41a90caefa0ca2e95451d6e766148642008fcaeba052b21b47654416426d0a100823a90697720caaefa90caeba08eed0a5dca8820ca2e557850476c84af0a08e8402c86a3f28f6814a5e0aeb2a289ab5e392ef68f6a8a2c86e9b205297826ad08051d951066a5da249a0a28,0x19a8411d5e15221cd425da823abc2ec720caa89a4d6aefb5155176bbeaf0b51d486690cda25e395136a2eec8ba6aeb72a26d9b575d2e841945dc,0x15625575402,0x1d7375d5d7675c19a84101569753178e50e1aae,0x549951b621d88b6221896625588662298894b052874ad92934b612cb49ed2a9419053c,0x4b092944aa929f4b312d94a2127c4adc0c8,0x50d1875772d435625d51c549dc20,0x1e0850c955a557de066800ad4,0x6090b25bb3cab12abad032c98d9466895c27835048592db3c,0x1da97699da5769de0c784dd967749d9d7691b1e,0x4b012ca4b5d2b54a4927a4aa12864a740c8,0x151a5495883621187c61e587761ed87861e9c2a,0x18d742495df41955e05e3da6a,0x66a55d5409dd6e5e3d5e04b980ca,0x108460598d7785d78d4249c30,0x14435111c32,0x17bc6995a5b69918055f2163e5785569575da095751e0077f9dfa772d54d554dc04,0x547d52a62f18c963218bf62f98c163018bd4b1527f4b712cf4a892974ae92ad4190516,0x7869df7630da3978709fa,0x143d512dc16,0x1489772c916,0x18d76995a5b69917bc42495e155a55d76825e1757518422f78aef34cad2e34c8d2dabc2adeabaeab4b412aea3c00eff378d40b363c78118055ef17c85779a656991a5b68e5dcb57855d755a54fd53e148b6825e1c78595d463118c3620544a51f1e1b5f25e1a4692a9aaa9bbe8a44a8f6e99a906be4b1a4d77963e7829a3953f5e1c63118c2512943c0403875c30,0x4b1928c4ab92804a8d2dd4b412bb4a600c8,0x1e047881a65696da645ef17c85779805787da395785569575da0953f54f853f95d47871e1663318cf632d8ce63658d863418cd630d88174cad2db4c8b1f2f78c02af90af0aad2aebb412aea3c00d53555351ed7c963458d370f2c78ee5bc36a25b1a6be491f1e1a634952054adc42,0x54a151d62b98a362bd8a762958a262998a44b0d2cd4a252da4ae12a049f52ab419052a,0x6691805698da6169897c85e295de57315cf780ddea787daa6aaa6efa34cad2db4c8bde2bbcd2e2bc2ab4abaed04ab7aaea3c00a3dbbfce99a906e691805698da61698978a5f215de58f95cc573de0377a9e1f7829a3953ede2362a98a8512543b0402884efbb152d1cbc464fb58f1e0468e54fb788d8aa62a54495109c36,0x1465772c8c6,0x146951a9b96,0x547952962cd8b262d58b162d18ba62d98b94b112964a292ac49f92a14b6d2b9419059c,0x6051c0aaf18c5c347c84b2134a5681255d241855d15e2d25f6694b96]))
 (.pair 3657 (makeP 5 3625 [0x7461e67aebab55ad54829ab3681c2d5ab892e22d03405d92a,0x6f31c73689d6466895a2458c9a1d687da1c5851a1e5879a1a688d62f689963a686d59d68816256885628688962b6e2d98265e5635564da5858d961c5885598660dc4c65e997858e5cc1567158772c973e,0x1ef332fccbfb2f8cbdb2e8cbeabdcaf82bccaf12ae2af4b7b659917546f6cb322ea8b32a098ab9acccbaab37884faf7ad062bd8ee6af9a85fabdeb3a375567115f141a95f2673175641a567c33b2bdab3aaeacce63759b34b66e59a5dcf66b17cb42e1baedd85791a0b40017bd6ecaea6cc2b30caf1abcecd63bae85c2f96d24348eaf5abca8342bd4cdaabc8ba9b4168003308cc32f7aab92bceeed37b65d49753597d660412d56f5985b98b352cc4b37a0ce8172ce0af5b76d4b652c14b76ea6d98966d55c148cba92cbee82d7525d4d65f5791a0a55b904b55bd66166b4cd0b31acc0825aadeb30acd0dcc5ed966359917546831a0b57b15e47735666413166559a56686f6cb31acc8baa2cccd05a098af22ccab34acd6cdaa0ccaf52cd8b39b73966d59b9b9e,0x77997ae5f29b222cfad229939c56,0x48255b343fd428,0x6761c5a,0x40a95d9651ce008779997475d28e56951d9477999866655a847991dc41583c2,0x57692a576814eb53b5b3e,0x4d712df41912bd6fb03dc,0x104678c1da85489d8454b5d825779ad133388233c60ec13b50a913b08a96b3a8a412bbca97bc5e8ebbd1f76a1522761152d78bd5da41912df57752d555093594d7da5aecfa902a75b0c0be238c59976671f17b802a97ab4c9d55209a40b338ed42a44ec22a5a8233c60ec130c0a412bbcbe23b3ea75b8c5d1f41912df57752d44b5554240d161858650754d7d61b54bd3ae,0x76c1dae746ddb176c9e295eb95b4752d02d4829dad48319692a5eaee33ac20b7c64a76a08caef3c60ed42a44ec22a5aec13da85489d8454b59d767559d4586d5a6568999770050644b7d5dd4b5154240d161841d56194d712d56d02a5ef17a0c896fabba9afaa84f6814814d718603e2206896aac3283aac309aca5a88eba65de324af502c53b51f156bd05747b95ad7680564,0x600a802209a8032f518bc,0x676161143b50d25319e7610f143494c643b504d43bd33941c867899fa0e6b09a686cf20ce560f4015341413507343c467e,0x4cc80e2,0x19d843494c64019cec21a4a633c68dc2265a876bc6a803209a802a1deb07a6748390ce533643bd04d43b50044cb5331582dc6c,0x19d84cb5331678d07158490734d0c668,0x1050443900a443130d5809600719dbcd4c5d31241b90314c4d31558216074ca40e0,0x676100143615854425105444dc72,0x67611094415c72,0x133178e10715844664,0x6761585442510578ed9914445113583160b4cb5c78,0x55d50d46628990,0x452500f4531cb5587962054e176e,0x119253699b4,0x6761c80,0x474159f50755ec,0x6761bcc404d62f6ef5bb04f291ba73351d0567d41d4f35a5845d5996,0x19d87335bb046e8794,0x19d871cd1614045ce4458d628437d62a695d07a58893b34e111925369456,0x67611857304844,0x1c7355e1a2d68a9a2b402d62c5679622695d0df56390514051c717911bbf567d17740f98e4,0x54e54a0])
 (makeP 5 3657 [0x56691a844a5c90,0x56791c168a89b4,0x158a44a1016538de494679053566d8942b36895b3d89c206c8070,0x11716f087c6,0x41f4828,0x562912b44a1016566d4e379240a6,0x19d86f31c7358b53c74f294d44465bad406559d46e9e4a41511d0567d41d40f9a585645a9d791913671c916873b0de638e6a6c29b4de4a9a888cb75aabc2c5a9e5278ef252780dddbc96ac7bc98805a0328dd2b3a82a23a0acfa83a81f34b0f23226cd6938e48bd20288bbac64ddfa8089f1b935a2e68ada2d68a5630588962c5665a57790d0df791dc9c,0x44c91c16761bcc562d13246e91c96655c84,0x6761bcc4055e4658e9a585075185509d42241fd9fe50a9648591908150b4936,0x4d8d07640d936b58813714dd40ee,0x54e5ca4,0x158d45090355519caa6941ca6,0x113a5631c90,0x4f49bc369a8c64,0x101445dd77e,0x18b8a026bc64fb9780,0x1171404dcb0,0x101445e980a22f4b19378e9f1a82883e901de4158c178e,0x19d86f31c84,0x676158b4035132796d01846e9cec2b16806a264f2da0308dd39d846494da46e9a2d68a962c56799448e0bca082a27848e339116307905e5047053e34f0999641513d258b51c669a962b58c9786,0x19d858b53c74f2901956751ba47040a8,0x157b447d9e24c941d2,0x10e6400d3174c7160441bd9e14c7532058256074c940e0,0x71cdbc45369a2b5889a57437da0e,0x6ec1b15b9587c6,0x6761c73796916b53511197945e2a5f01bbb414517179647c6,0x105145c50134f8d77a,0x1baa4049cc6,0x19d871cde547955e2a79714d44465e515f01e60437da5740dd62268ad4da53791236eede4b565d7d56095e457989f302784f2abca8f27b985cc8,0x1cb46075954,0x100c44a11a5585101758551a854e5a9ca0188d2b34a54e5546679dcb373333cab0ba6a2cf4a6fcb102a8c9a939688d484a961e4d390744d2954672d1966,0x4f09cc2]))))))
 (.pair 3753 (.pair 3721 (makeP 5 3689 [0x158c403913a54e5a9ca694cf2a69cb0bac3ccf4a6fc35155199c0,0x100f587914a601e8a52c3c8a62c4083ba6eaa9cb2d5035601e8a52c3c9bf33d283bac2e9baac3ea9ca694cba55199e76075caa72d15394dd536341dd076588006c,0x101269b48093454d17345aacf2c60b16330d16b79a162d797516871c999c,0x1c7378a97c078e6f353c54808af80b143788e7221bed2ba2c2d645a9d79958fc79a5cec38e6f1529a888cbca2f2e2b22d4eaf80f32bcc086fb1f8bea34aef33a06eb113456a6d29bc891b776acbafaac12b9d871cd62d53511197945e2a79715916a757c07995e60437d8fc5f51a57799d0375889a2b53694de6f251236eed597563de4c5f558257915e626b493ca6f151c14061984f22bcc4f34399158d45090355519cb4729b8b6cc929bcacbafaac12a2c6b1520f49c20ecd4da6649c5b7981a2b7391622437d4ae,0x14b352e94be52d54bd79a99d860310d973b0de638e6abc29a888cbca2f2abca8805b01245ad16858ad62d73b08c929b4f20a2d0809345ab182c5ab162ec13c26ec13e372b375ae761bcc71cd123792dbc46eed57853511197945e557951825402de456eb1171404d3e36ef5cec3798e39a784dddb788891bc96abc29a888cbca2f2abca8dd82016f27a7948caa3748e0af48e66ab1ef2623a0acfa83a81f34b089b3758e39395dcb08c929b4f20b458d15b45ad153452b182c4cb112c58acf2b32d2ba1beac73762e723c9cdd63cb2e434051e5a45ddb1822ee80a3cb48bd3c82b1927c69e127a4a0a20faa012808b19ac56b16a7d1c716efd3c258b1192536945a,0x40351327971c5b52cd979564d99253691c173b0ac5a374ccab96d1c6406562d79a1ca0,0x108b792d8fc5f51cce,0x79a5caa,0x6761bcc71cde2a4465e6a79c14d479b97c079b598265e5635564da5879b15916a75e4679bd12373b0de638e6f152232f28bcdca6a3cd4f37a246be03cdade23776cc132f2b1aab26d2c3cd8ac8b53ac051e5a58c9e684f0962d797559f40f9c7245ddbbf4f8d17a5011c9af313cd09e12c5af2ea794acfa38281f38e48b435a48b8a7c6e434049bc46eedcec20288bd2c64a0120faa0a281eddea7c6b183901cc6,0x56351426b1a8a13ca8c7e39685466a8c81ab948a72,0x1c7378a97c0436dcec3798e39bcdcf152f80f36b304cbcac6aac9b4b0ac8b53af232232f393ce2a6d3324e2db45cd143456b182b12b1134ae86fab1cf3829a8f363cd4f35bcc0e761bcc4465e7279c1e6e5351e6a79b598265e5635564da5866495916a75e46716da2a68a1a2d7981e6b567958958b1e47404d17558bdbbd6ec1e446663cb2828b96958a423101644a1e7179b9e6d65e5593538d4da6649c5b68ada295889599695d0df44ad59b414d59a44a5cce,0x1103560809e,0x581179e,0x6f499886605976583957f7310e006800b310f1a2aecd092f7e852214cac02200880b9d1cea9873c6d6f357bf58050a442990076a5d5804401582402009ee33ac02803b42abdfa1488532b0088039d16054021a165efd0a442995804401582413d007560d1015805318580130e6df9c67581d6f8,0x1585660198165d9977582960e55fd5846e29803ab0ab00b70ee33a218880a148bdfb426b8671d97bf6855a135805b8756198e8,0x413d103402152e,0x6605988402d60e55e19766af4e34a016cc42af0f3bb9d9e77400557f4479bd27310cef2c02803b42abdfa1488532b008802b04e78580930e6f450094389e7655ed11f6789322614cac12148ac02202880209e881a010b02263298eac0a06f5efda1268595765815b02263298e81bd00371d58bc,0x676157a693960168550ff4c341c8,0x6761c6079cde3e6e1100b4cb557878ddc6a,0x676160179cda1543fd0d64c35e5f79798023ce6805aaf0d84533d41cd6134d0560f679066e803360f4ce9337039200ae7617c04349e3e53190d678a9e5e4135cbe800a1b0ac2a222e3b79ed0014361e3a5615109441510e4cb59915831708,0x581c0e0,0x106e40c53135821cfa,0x67611055615e3b4425991402910c44396025801c676f35317439981960691155e696094c49cfc,0x19d855d9a1243fc1ac,0x19d879cde3e53190d2402d57873b08023ce6f1f298c8692016abc3c6899b21de826a00c878ac2299ea686073582dc6079ed33678dd61178e10ef43b504d43c534341cc67e,0x1050402910c58098ce,0x1b844cd9c78,0x1e7371a5a4e4c35cbc,0x676101f47f157979cde3e53190d279e54b152e54b873b0d273ce6f3d3d00e34b9d8400de8079e9cec3426f403cf4d0abce6801ab0cb00b49ce34bd02800a1b0ac2a20af412222889ac16996b9d85831c6040050d8561510579fd0ff6859a13581558666458d6e8343fde847a050014361e3a5615e3b4cb5111600286c3c7a80522188872c04986b19d33679f1b8479fcc18e761001436158573b0800a1b0ac2bc74996bc76888ac16f3fac18e8343fdc6d684d602561900a44150506645111583160b444d32d741bd0287338d4b02b42c87f8c5d60168550ff7a01e7a4c35e8479f1e5f4cd9e8140050d84439c7a,0x69c150a76eda745405b8e,0x19d852c5e3375dd1fa54199d978b953154c1dc27a198fa73e1588739ced83b5ce8dbb62ed93c52bd62f6abd7af68bd82f66bd8af56e761d7754011fa54195094165c5aed6a9fea8423f2e8e2a0a82ca410ad9a1fca1478b16675935b90,0x7095cf773cd9e4])
 (makeP 5 3721 [0x1c2573ddcf37a219e2,0x11005615581664014a,0x10075601cf0,0x10075805101560dc776e1c61c,0x19d876c1dae746ddb176c9e29481d7ad5601ce729feac0334090421fcad9b428a58af7ecc03302cbbbd148532c14b072b08ac13d18f45a09eb00a2068042c08b02b79adc3af41dad54019a07a15e2e52c52096112cc4300cd072b10f152f800865efd980660597743fde8a429960a58395845609e8c7a2d601413d10358110085815bcd5809bd156157a0,0x5ef18055f21a62698da5b69855cf55a55cc68215ca77a9d866f78d32b4c6d2db4c2d3134c8c02af90aef2c7caf0aba6ab4ab98ae7abaed043412ae52ba8ef539a4698da61698980557315cf6c80be434cad31b4b6d30b4c4d3234b8c02abbcb1f2bc2ab4ab98ae7abaeadeb7bae995a5b6985a626991a6357795e155a55cc573d5d7574dd325729a085ef1e1268e54f8620d88461f187961dd87b61e187a6866d3234c6d30b4b6d32abaeae9ab98ab4abc2d3e94f753e55de626989c626d8a06285899626189d7825e0f618d88550c5c22d1cb849876546952570ab34ec0ab7bcae8af16a1b3028bde3410d04ab94aea3c06ef53c00f0fbc44f103bfca3daa9aaa9bbe8e99a906be4b1a2c6931a6a1ea896840387578a7071dea493124d74cad2db4c8aef2bc2ab4abaeefe3472a7d29eea7c29f2c4d3138c4db140c50b132c4c313af04bc2cf07b0c6c3b310aa18a866e117348a7ba9f0d31b4c2d31300abc52f90aef3c12f0b2b98ae7bbd4c37b0fec3f3b0cf12bc48e2668e54647891bd6f123c06f003c3ed8f954e5551e046971df456f5df768908212456ae020b6efc2b7a232782c874d1ca9faa7e3c38f13b186f143c44aa6aaa6a3daf92c68b1a4c69bc34f103879c4c,0x50cd43161d5b96,0x7a39d1e,0x60157c86b84c02af90811b43451ad47d554155651e14855230100d56955f500ba419a26979a66697da60570564b57155c969a15c370bd5c677bdd20,0x50d1d1e,0x155a557da035735d325741b92,0x17bc5f218056989a63696da61573d5695731a085729e9377a9e8e772c8e2,0x1e2874c9bde5e2cba2,0x6051815574dd2a,0x6015a626991a65698da5b69857c87a495cf575d5e155a55cc5ef1a0868255ca5751dea7619cd22c80d3134c6d30af14ae7ab98ef53c4a4667a4dc02b4c4d3234cad31b4b6d30af90f492b9eaebabc2ae9aad2ae62f78f4a3410d04a8d6ae52ba8c0aac78a3eaf92c69a8e4f48a894a25a892f0cb028e9551a548951ed46f6876a24bb60ed73a36ed8bb64f14bc1cc6db1b8aa6aaa6f05a8dec37b9a476a5da67695dd2769de0c5549d805561d7d6aa4ed4bb00ed33b4aaac3afaed3ac7cdefbb54d549da97601da6769555875f5da776a9cd2368d0806d5a08aeceaba68223b325cf66895c27835d967675d8f4201b46c6f31bad1c104577f524d7671822aba6dca12d39d855e10865dbddc1402dd7754011fa54199d9542520c47f10e173e553154c180652c5a0d5615bd15809a0f71b50ff4825dc263e9cf869c1dbb69d1b8ebe03c54ac430e047edb90f6c1dae746ddb176c9e295621ed83b5ce8dbb62ed92f548fe36b5dc855e50e14475dad5eb97b25ea1472a7baa00a793c12ed6b41caef2f54bd6af5cbd92f50bd4aaf2eeab745e965f258d1634da253c3244b7a4543c786487a,0x76c1dae746ddb176c9e2954014f253fd01f76b5e8d5eb97b25ea17a978b1dd577454fa53f54f753e14fe53c54f953ed4fc6989a63696da615779a8e2a4ec4d3138c4db140c50b132c4c313ae107871e097859a902a56c66319ec65b19cc6cb1b0c68319ae216a30a91b060c17b062c173064c16b066c16257c9532536958a51e9642506969a0c8278783de23789d5cf55a55cc625d8c463098ca630d8c763198c561c586f61b586361fd87e620187663558d263518d66369834623d8936245894624989062158b062a98a862ad8ad62a58ac74b6ab4ba6469955d75785e1a68b0a2fa8a0f4b9255e1951654605145e9724b2aceaea3412a47af78c02bd24a1b28ac7c86926a47b410ae53d2cb20b1764946c7ca35a89ef4b2b94d042f784346015a1aba49b2034c4d31b4b6d30ab9eab4ab98bde316ed042b94f4b3bd4b20a8d6defbb0ca2ba8d2e9451794425159d2e,0x19a46ac4aaebaf4ed63bdf76599a27834b84d01aba0ae6b838b203b38f0a3b58f06ab84cd13b52ed33b4aed3bc18f09ac7cda47851b46,0x76c1dae746ddb176c9e2955e564d4009e8d447501f599de98739ced83b5ce8dbb62ed93c52f19bc58bdaaf5ebda2f66bd5af62bd82f58e7611fa5419d775401059284bb5a8fcba38a82aa100597a65e0e7b60ed73a36ed8bb64ef33c52f072af28013d30c6da03ef46a1c0e971a5d6999a636985a656991a5b6989d7d56f55c0592d5d357315e1575d569573d7bc6821a0957295d468d0b203b0eebc3635d877665ecbbd91763947a765d48e7659d8f7621b34a89b26b544d48e7659d8f76219a9577dd7b41956424bb5b34a8bbadce9ab66d475764125c669dd326055d786f784c2c6ea1c2ed6af5cbd92f50bd4b5b569cd5b973e9d1cb470be2ac9c960acfac47b126c48b128c493120c42b4cad2db4c8d3034bed3334bcd30b4c4d31b4b8af0aad2aebab92ae2ac96ae0ab98ae7ab7ad735a64696da656989a616975a66698d5d755a55e1573d5cc570164b68d6d333bd6b25aba0ee4b559557940892ca8d2ef3af8ec3fa8d4d249491524164a558d4a86f6300aee5af90ded77e563e6f7ddf14935ded77fddfc51917c860157bc68215ca77a9a1d2a9caaa34c6d2e34c8d2db4cad3134c2d2eb4ccae6bbf2adeabaeab4abc2ae7ab98ae02c96ef8ac7cdefbbeeefc249aef6bbfea243bfaefe28c8be4300aa382f78d043412ae52ba8ef53c00eff2914efd3b96e0277d163c779ddf2772ddfa522dc06d2eab80e6919a86991a5b6995a626985a63575d56957855cf5731d332c96e0158757c08b1e3bced2fb4bacd128ccae0246aefb28a8ef737c946b77b57c86f42922effaac6cd1246aa4837cd55a557da00761556a5e295ca68217bc50c943652b1567702bbe8a1d3beeefc2890d8f9bdf553955477d15d350e9aad2abeef7b40cd00ab8cb262b84e11af90e17ab86d34300aa48a924ab1a93ed6478217bc6821a0957295d477a9d3278014894969dfe51eddca520dd3377b5dff49654694201464703b344a35a8cca1a2f78d042b94e992ba0ee4a46aefabbeca48a8a8dee541dad92406900a404abf2998abeb31e879298eabe262dad8b318a6387f5add243890dbba0532416502056d95f748419082040adb2beeed9a41e2f676cd4c757d931ce2b63758db43850e076b57ae5ec97a87b60ed73a36ed8bb64f14bb5abd4b755ba2,0x67390d15315e347181b844cb10ec739c87821a2a62bc68e30370899621d8826a00a8772c1e99c20e433b6c2299f20e69a12670b09a682b82401904d43b90054ce160f4ce80e4,0x19ce43454c57a6d33543b900641350ec401132c4cc160b7181c6c,0x67390d15315e9c58450ec7a6d33543b904d43c134241cc67c,0x6e113354cc1071678d3334cc96124d09700,0x132c582dd3c,0x19ce40295856f450d74411ce72b0c88434260fe414199144491115831d3e,0x19ce55d90d543f9424,0x67390d1531500478d13357a7161143b933d41cd34241341e0,0x6739d3e,0x6739c257109c4670a9ccf73d9cf473d5cf773fdd00711dc487461daf76c1dae7161d1b76c5db278a5d047415d02723dc567a21e89739ce12b884e233854e67b9ece7a39eae7bb9fee80388ee243a30ed7bb60ed738b0e8dbb62ed93c52e823a0ae81391ee2b3d10f44bd34805ab10cc42af0d07300ca792f54cd02f70f42aca4ed6a3f6bcaa1a2a62b39e869bcf2a58a970e739c257109c4670a9ccf73d9cf473d5cf773fdd00711dc487461daf76c1dae7161d1b76c5db278a5d047415d02723dc567a21e8971a55887a69a0e662180653c97aa66817b87a1565276b51fb5e550d153159cf434de7952e1a4e4c3157b43a1324447d3c4a5cb9ce7a85ce7357a693930c071bd44f4eac16e302658e9e55dd001435d0097a81104580981a6065108739c88220a0886a2189862c00f41379a98b26228372626818ac0eb0420e098a0ca11124445ea358319914431115443530c719d6006f353165e696094c45cfc801a1cac395c6a18b349cb02262c9862636837b3c298fa63ab04a648e7d7a6900b56210fe662157868398065ea94f25ee19a05949e8576b51fb5e550d153159cf434de7952c54b86855e36ac04f50261cd0b3cea605684dea158050035619a4e78ce9872c04ea055e9c697d44f4ebd46c6055dd001435d00944311046645e8258311124445d46,0x71cdea478a97c0404958f437d7a4695d03745b5750,0x19ce6f31015461163a5085cc1696141c509907f67f942a50b149a592194a,0x1c737a91e2a5f0112c5629127437d01646c5a5740dd62e,0x41f480c]))
 (.pair 3785 (makeP 5 3753 [0x4fb59f541f1a6958d13f958c9d50,0x1c737a91e2a5f01158437da57456d0104e790374e5d62541e5a6b58a19f358a907a4ec8750,0x504c0fa,0x199566591c6472162d58ad3c173353e24f4507b69a99f44f6963258cdd56,0x562d00d44c501846e51c0473dd58,0x6739d5a,0x19ce7a9158f7a994d34461170414501445e5632504d07d58cc2fa,0x19ce7a9162b45c1ea6534d1184489ce73d4880a3d4ca69a2308b82244828a2d49e0a7a2a6a58c99e0a7a2cfa20f6b19a0faa098f6916a4145179504dd50,0x14e258d505366091a756691a552ed53844a581d44a91a9585997e,0x6739ea445c1eb07a994d34461122414501445e56325009d56,0x1ea46ef5013414501458c940f41f4804,0x19ce4f893ed7a994d3446112245a9f522028d34a0a201358c9ce73d48809ac64f5329a688c22d4828a81e83ea80c17958bd07c67d53f958d1d50,0x1eb27ac0024,0x1eb44489eaf5e91d6a,0x6f3112b5629127423100c696159b4059d62,0x1ea478a97c060310514365cae,0x11b9473c0a8,0x7acd58b403513147191b9473d32a,0x404d17058bdd52,0x6739bcc6961ce73798e39bd48f152f80f5329a688c34b0a0e39ce6f31c737a91e2a5f01a587a994d34461635507198245fd4b352e94be52ed4b56ee5bb26075e3f739cde63d48f152f80d2c2c6aa0e33048bfa966a5d297ca5da96aa5eb772dd9303af1fbd5cc0621b2e739c737a91e2a5f010df695d62269becee739c8c8a9b2a2b4e0deaa7798e39bd48f152f80c063d4c86fb764ddca244f52a1b2d2ba06e9c1b78a8a8bd4edde20268b82c5e9f1377ade12f48dd82782ea9756ab1cdda39c8ef3112b5629127423100c696159b405919d758bd6c9e0b9ce45fdea6534d1184489eae7ad93c1739cbd23d4ca69a2308bfa244f573d5ef5b27c49e0a792f59a3728e0239eccd7ac93e27acd7608b42024b16bd60dd80f891915365a2b68b5a2868b9a2a68a562258b158958c159e5665a57437d58e6ef9eb77391ce73760f5329a688c22feb16a78ebd22032aceab1ede13d70898bae501275d2c6a8bfa9becc12966a5d297ca5ab7648cab456d16b450d173454d14ac44b162b12b182b3caccb4ae86fab1cddf39c8a5db772c0ebc7ef5bb9ce4049ea6534d17f4461d74dd82c5a9e3ab3a80cb9ce75ca2629e4b01886ca2d0f5c3aed41c564918a67fc934,0x673958944891915365992716d450,0x19ce6f09175404d9f9ac5ecca6ef5ce73324e2db454d16ab3cb1637609e4a372e66ab3e3cd564d19165e53c152f9bb04654f48,0x585961441d197c,0x19e54d396174d4161e67a46fa,0x56291274031016538912b4231c97585559b414d1a746955387afd1a944a981d679d5454d2559a44a5d80,0x1139563100e4d25d80,0x19ce71cdea478a97c05639151437da575889383464599268ad8b6,0x1c5b52cd979564d324,0x19ce562d00d44c5ebc40611b94701136567dd58,0x71cdea445613946ec5eaa4e0da5767b17a153751947b11a2a68b9a2d567963058b19d6,0x7af9d76,0x6f31c737a917a1562dea67af1ebd7b0dbb27b199ec4e0dea76f15ea56ef11704f89d8e])
 (.pair 3801 (makeP 4 3785 [0x11277b0433a,0x6739c737a91e2a5f011917af1ec37b19ec55645a9d465159365e54ba6ec94be52d54bd465580c4365ec87b25ce4739ce39bd48f152f80f5329a688c3d78f5ebd868ca2b268c8ab22d4eb2f2f633d8aa5d297ca5aa97add9232ac0621b2f6439c8f5b2782fa91e2a5f01ebe60315916a750514365eb372ba7c4f593d5e7a445a101258b5eb04f89eb46ec0782,0x1a2968a9a2b68b9a2d566559e588963058b1f523c54be03311a5773adbbe7b05ce47acdbb058b53c75675cb14365e574145d8e,0x44e55387b09545563100e6ec99be,0x159f46e5ccd665438c,0x403d61e452537d41dd9e94dd161754e161f4d25974,0x154540d5cf3b999770,0x11397b315387b3dd84,0x739ce39bd48f152f80f5329a688c3d78f5eab22d4eb9ce7b15ec47af158b44d900d44c519168a9a2e68b559e58c162c766bd88e73958d78fdecc7af1ec47b29a2a68b9a2d567963058b1ce738e6f523c54be03d86f622b1af1fbd4ca69a230f5e3d7af652b22d4ebb2d58b44d900d44c5d9af67a282f673d86f653b2dda0,0x1c737b454dd536558e5e859ec4e0c2a2,0x6739ea6534d1187af1ebd7b49ed15645a9d5365ec67b1558f7abd3e27acdebc7af5ed15645a9d5365ec67b15ce73d48f152f80f5329a688c3d78f5ebda2ac8b53aa6cbd8cf62bbb07af1ed15645a9d5365ec67b153c17ac1d68de4bd5ef5a3ea458b5bc95361bc24f0105172bac5a9e4a1b280c2380cb14f89eb27abd792,0x158d7b3c282,0x71cded153754d97b1901145814de73917a167b138358a13b2565d07a5f5562a60942c6,0x1e3f7b3dd9c,0x1c735629127403108b7b4501653754d97b257a167b13837a9d1b15f511a5469d53846a519d53899937afcc2a,0x1c737b5ded47b454d97b2558a449d00c422d12a53757a167b112c405981d4e0d9e77a9d1b1551d8fc5f51af146951a754e134b67953534d396174dfd97a])
 (.pair 3805 (makeP 2 3801 [0x1ce73d4ca69bda088c3aa2bd9ef5e3dacf6abda8f68bda4d2a3d98ac8b53aa6cbdaef633d8af69b792eb57b61f5e3dacf6abda8f68bda4ac8b53af69a9b2de4bd8cf62bad51397b08a70f5e3dacf6abda8f693d7af68bda6ac8b53aa6cb792f633d8a9f13d689e0b760f598049db0,0x76c1dae746ddb176c9e297a91e7378a97c07b650da47f17aa76b43f6,0x6739ea478a97c05dbdeda6019cf97a351f96741d1c54155f366354c94bd1f8a5ea478a97c05dbded94369eda6019e8d56e5cfa7705dbc69c150a76ed50169c58dc7839e336e336f59d97a1d5307a658de4831d0c,0x19ce78a5ea478a97c05dbded94369eda6019cf97a35cec3d48f152f80bb7bdb4c0339f2f46a3f4a8333b2f43baeef6daa62f4cb9f0c6f31f49063709cfa47e59d07b6dcf863e950554214ff74715b97705cfe57cdba476e58dc6635e0e5329e334bd520e76fdb80])
 (makeP 1 3805 [0x19d87a91e2a5f0176f7b6980673e5e8d7b60ed73a36ed8bb64f14bd48f152f80bb7bdb4c033d1af6e3b5abd72f64bd42f52dba47e95066765e8775dde99637920c7708a62,0x1db076b9d1b76c5db278a5ea478a97c05dbdeda6019cf97a35edc56d5a737b758fa73e150a76d5a745405dbb73b0f523c54be02edef6d300ce7cbd1af6e2b6ad39bdbac7d39f0a853b6ad3a2a02edda3f4a8333b2f43baeea983d32ee1bb88ee2a0b2c6f0831cfa76b5db776f17ae5ec97a85ea40b2]))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem blocked (v: ℕ → Bool) (h: ∀ i,ClauseTrue v (source i)): False := by
  apply refuteC planP 2665 3806 basis (v := v) (fun j => bits_ok (h j))
  decide +kernel
end FlatDurer.Cert

namespace FlatDurer
open Cert
theorem refute_of_rows
    (h: ∀ par: ℕ → ℕ,IsRimForest par → (∀ x,tInterior x → 0 ≤ edgeScore par x) →
      ¬ hubWitness par → ∀ i,ClauseTrue (nu par) (source i)) :
    ¬ (type_of% @OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture.main) := by
  apply refute_of_certificate
  intro par hp
  by_contra hw
  push Not at hw
  exact blocked _ (h par hp hw.1 hw.2)
end FlatDurer

theorem OMA.disproof: ¬ (type_of% @OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture.main) := by
  apply FlatDurer.refute_of_rows
  intro par hp he hh i
  have hb := FlatDurer.Cert.invall (R:=FlatDurer.Cert.boundsAt) (N:=FlatDurer.Cert.nsAt)
    hp he (FlatDurer.Cert.child_mem hp) (fun x hx => List.all_eq_true.mp
      (List.all_eq_true.mp FlatDurer.Cert.bounds_pass x ((FlatDurer.Cert.memU x).mpr hx))
      (par x) (FlatDurer.Cert.parent_mem hp hx))
  exact FlatDurer.Cert.good_true hp he hh hb _ (FlatDurer.Cert.read_good _ i FlatDurer.Cert.good_pass)
