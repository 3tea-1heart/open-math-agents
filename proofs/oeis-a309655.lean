import OMAStatements.S_oeis_a309655
open Finset OMA.S_oeis_a309655
namespace Resta

/-
Giovanni Resta 在 Prime Puzzles 第 18 题给出的反例
https://www.primepuzzles.net/puzzles/puzz_018.htm

用两个上界的素数和确定反例，具体下标取 Nat.count。
Φ x b 对不超过 x 且无小于 b 的素因子的正整数求和。
先对 97 以下的素数递归筛除，再展开两层容斥。筛至 8803 时，
剩余合数都是两个素数之积，按较小素因子分组扣除即可。
位筛只储存奇数。每 8192 位分块，合并至 32 位一组，得到
每组的计数和组内位置和。以 M = 2^32 - 1 为模数，由
(2^32)^i ≡ 1 + M*i (mod M²) 同时提取总计数和组号加权和。
-/
def pt : Nat := 0x898e24f892e23988c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005000c002
def p (i : Nat) := Nat.land (Nat.shiftRight pt (Nat.mul i 14)) 16383
def normArg (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) (Nat.add n 1) 0 f

def rs (f : Nat → Nat) (d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun l n => bif Nat.beq n 0 then 0 else f l)
    (fun _ recu l n =>
      bif Nat.ble n 1 then (bif Nat.beq n 0 then 0 else f l) else
        let k := Nat.shiftRight n 1
        Nat.add (recu l k) (recu (Nat.add l k) (Nat.sub n k))) d

def ones (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
def rep (d n : Nat) : Nat := Nat.div (ones (Nat.mul d n)) (ones d)
def mask (d : Nat) : Nat := Nat.mul (ones d) (rep (Nat.mul 2 d) (Nat.div 8192 (Nat.mul 2 d)))
def cc (d a : Nat) :=
  Nat.add (Nat.land a (mask d)) (Nat.land (Nat.shiftRight a d) (mask d))
def ww (d a b : Nat) :=
  Nat.add (cc d b) (Nat.mul d (Nat.land (Nat.shiftRight a d) (mask d)))
def tot (off s : Nat) : Nat :=
  let c1 := cc 1 s
  let w1 := ww 1 s 0
  let c2 := cc 2 c1
  let w2 := ww 2 c1 w1
  let c3 := cc 4 c2
  let w3 := ww 4 c2 w2
  let c4 := cc 8 c3
  let w4 := ww 8 c3 w3
  let c := Nat.mod (cc 16 c4) 18446744065119617025
  let w := Nat.mod (ww 16 c4 w4) 4294967295
  Nat.add (Nat.add (Nat.mul off (Nat.mod c 4294967295)) (Nat.mul 64 (Nat.div c 4294967295))) (Nat.mul 2 w)

lemma normArg_eq (f : ℕ → ℕ) (n : ℕ) : normArg f n = f n := by rfl

lemma rep_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    rep d n = ∑ i ∈ range n, 2^(d*i) := by
  change ((1 <<< (d*n))-1)/((1 <<< d)-1) = _
  simp only [Nat.shiftLeft_eq, one_mul]
  simp_rw [pow_mul]
  exact (Nat.geomSum_eq (Nat.le_self_pow hd.ne' 2) n).symm

lemma chunks (f : ℕ → ℕ) (k n : ℕ) :
    (∑ i ∈ range (k*n), f i) =
      ∑ j ∈ range n, ∑ i ∈ range k, f (k*j+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

def pack (d n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 2^(d*i)

lemma pack_cons (d n : ℕ) (f : ℕ → ℕ) :
    pack d (n+1) f = f 0 + 2^d * pack d n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, mul_sum]
  simp only [mul_zero, pow_zero, mul_one, Nat.mul_succ, pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring

lemma pack_mask (d n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i, f i < 2^d) (hg : ∀ i, g i < 2^d) :
    (pack d n f &&& pack d n g) = pack d n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_cons,pack_cons,pack_cons]
    refine (Nat.mod_add_div _ (2^d)).symm.trans ?_
    rw [Nat.and_mod_two_pow, Nat.and_div_two_pow]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hf _), Nat.mod_eq_of_lt (hg _),
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hf _), Nat.div_eq_of_lt (hg _), zero_add, zero_add,
      ih _ _ (fun _ => hf _) (fun _ => hg _)]

lemma split_pack (d n : ℕ) (f : ℕ → ℕ) :
    pack d (2*n) f =
    pack (2*d) n (fun i => f (2*i) + 2^d * f (2*i+1)) := by
  unfold pack
  rw [chunks]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ, sum_range_one, add_zero, mul_add, mul_one, pow_add,
    show d*(2*i) = 2*d*i by ring]
  ring

lemma odd_pack (d n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^d) :
    pack d (2*n) f >>> d =
    pack (2*d) n (fun i => f (2*i+1) + 2^d * (if i+1<n then f (2*(i+1)) else 0)) := by
  rw [Nat.shiftRight_eq_div_pow]
  cases n with
  | zero => simp [pack]
  | succ n =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, pack_cons, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hf 0), zero_add]
    let g := fun i => if i<2*n+1 then f (i+1) else 0
    have e : pack d (2*n+1) (fun i => f (i+1)) = pack d (2*(n+1)) g := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega]
      unfold pack
      rw [sum_range_succ _ (2*n+1), show g (2*n+1) = 0 by simp [g], zero_mul, add_zero]
      exact sum_congr rfl fun i hi => by simp only [g,if_pos (mem_range.mp hi)]
    rw [e,split_pack]
    apply sum_congr rfl
    intro i hi
    have : i < n+1 := mem_range.mp hi
    simp only [g, if_pos (show 2*i<2*n+1 by omega),show (2*i+1<2*n+1) = (i+1<n+1) by apply propext; omega,
      show 2*i+1+1 = 2*(i+1) by omega]

lemma low_pack (d n : ℕ) (f g : ℕ → ℕ)
    (hd : 0<d) (hn : 2*d*n = 8192) (hf : ∀ i, f i < 2^d) (hg : ∀ i, g i < 2^d) :
    (pack (2*d) n (fun i => f i + 2^d*g i) &&& mask d) = pack (2*d) n f := by
  have hm : mask d = pack (2*d) n (fun _ => 2^d-1) := by
    change ((1 <<< d)-1)*rep (2*d) (8192/(2*d)) = _
    rw [← hn, Nat.mul_div_cancel_left _ (by omega), rep_eq (by omega)]
    simp [Nat.shiftLeft_eq, pack, mul_sum]
  rw [hm, pack_mask]
  · apply sum_congr rfl
    intro i _
    dsimp only
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i)]
  · intro i
    rw [two_mul, pow_add]
    exact lt_of_lt_of_le (show f i + 2^d * g i < 2^d * (g i+1) by
      rw [Nat.mul_succ]; have := hf i; omega) (Nat.mul_le_mul_left _ (hg i))
  · intro i
    have : 2^d ≤ (2:ℕ)^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 0 < (2:ℕ)^d := by positivity
    omega

lemma split_bits (d n : ℕ) (f : ℕ → ℕ) (hd : 0<d) (hn : 2*d*n = 8192)
    (hf : ∀ i, f i < 2^d) :
    (pack d (2*n) f &&& mask d) = pack (2*d) n (fun i => f (2*i)) ∧
    ((pack d (2*n) f >>> d) &&& mask d) = pack (2*d) n (fun i => f (2*i+1)) := by
  constructor
  · rw [split_pack]
    exact low_pack _ _ _ _ hd hn (fun i => hf _) (fun i => hf _)
  · rw [odd_pack d n f hf]
    apply low_pack _ _ _ _ hd hn (fun i => hf _)
    intro i
    split
    · exact hf _
    · positivity

def ct (f : ℕ → ℕ) (d i : ℕ) := ∑ r ∈ range d, f (d*i+r)
def wt (f : ℕ → ℕ) (d i : ℕ) := ∑ r ∈ range d, r * f (d*i+r)

lemma ct_pair (f : ℕ → ℕ) (d i : ℕ) :
    ct f (2*d) i = ct f d (2*i) + ct f d (2*i+1) := by
  unfold ct
  rw [two_mul,sum_range_add]
  simp only [show (d+d)*i=d*(2*i) by ring,show d*(2*i+1)=d*(2*i)+d by ring, add_assoc]

lemma wt_pair (f : ℕ → ℕ) (d i : ℕ) :
    wt f (2*d) i = wt f d (2*i) + wt f d (2*i+1) + d*ct f d (2*i+1) := by
  unfold wt ct
  rw [two_mul,sum_range_add,add_assoc,mul_sum,← sum_add_distrib]
  simp only [show (d+d)*i=d*(2*i) by ring,show d*(2*i+1)=d*(2*i)+d by ring, add_assoc,
    add_mul,add_comm (d * _) (_ * _),sum_add_distrib]

lemma ct_le (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (d i : ℕ) : ct f d i ≤ d := by
  simpa [ct] using (sum_le_sum (s:=range d) (f:=fun r => f (d*i+r)) (g:=fun _ => 1)
    fun r _ => hf _)

lemma wt_le (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (d i : ℕ) : wt f d i ≤ d*(d-1) := by
  unfold wt
  calc
    _ ≤ ∑ _r ∈ range d, (d-1) := by
      apply sum_le_sum
      intro r hr
      exact (Nat.mul_le_mul_left _ (hf _)).trans (by have := mem_range.mp hr; omega)
    _ = _ := by simp

def OK (f : ℕ → ℕ) (d n c w : ℕ) : Prop :=
  c = pack d n (ct f d) ∧ w = pack d n (wt f d)

lemma next {f : ℕ → ℕ} {d n c w : ℕ} (hf : ∀ i, f i ≤ 1)
    (hd : 0<d ∧ d<2^d ∧ d*(d-1)<2^d ∧ 2*d*n=8192) (e : OK f d (2*n) c w) :
    OK f (2*d) n (cc d c) (ww d c w) := by
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨a,b⟩ := split_bits d n (ct f d) hd.1 hd.2.2.2
    (fun i => lt_of_le_of_lt (ct_le f hf _ i) hd.2.1)
  obtain ⟨x,y⟩ := split_bits d n (wt f d) hd.1 hd.2.2.2
    (fun i => lt_of_le_of_lt (wt_le f hf _ i) hd.2.2.1)
  unfold OK ww cc

  constructor
  · change (pack d (2*n) (ct f d) &&& mask d) + ((pack d (2*n) (ct f d) >>> d) &&& mask d) = _
    rw [a,b]
    simp only [pack, ct_pair, add_mul, sum_add_distrib]
  · change (pack d (2*n) (wt f d) &&& mask d) + ((pack d (2*n) (wt f d) >>> d) &&& mask d) + d * ((pack d (2*n) (ct f d) >>> d) &&& mask d) = _
    rw [x,y,b]
    simp only [pack, wt_pair, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma power_residue (i : ℕ) :
    (2:ℕ)^(32*i) ≡ 1 + 4294967295*i [MOD 18446744065119617025] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [Nat.mul_succ,pow_add]
    refine (ih.mul_right _).trans ?_
    rw [show (1+4294967295*i)*2^32 = 18446744065119617025*i + (1+4294967295*(i+1)) by ring]
    exact Nat.ModEq.modulus_mul_add

lemma unpackC (f : ℕ → ℕ) (n : ℕ) :
    pack 32 n f ≡ (∑ i ∈ range n, f i) + 4294967295 * (∑ i ∈ range n, i*f i)
      [MOD 18446744065119617025] := by
  unfold pack
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    simp only [sum_range_succ]
    refine (ih.add ((power_residue n).mul_left (f n))).trans ?_
    unfold Nat.ModEq
    congr 1
    ring

lemma unpackW (f : ℕ → ℕ) (n : ℕ) :
    pack 32 n f ≡ ∑ i ∈ range n, f i [MOD 4294967295] := by
  refine ((unpackC f n).of_dvd (by decide : 4294967295 ∣ 18446744065119617025)).trans ?_
  simp [Nat.ModEq]

def bitv (s i : ℕ) := if s.testBit i then 1 else 0
lemma bitv_le (s i : ℕ) : bitv s i ≤ 1 := by unfold bitv; split <;> decide
lemma bitpack (s n : ℕ) (h : s < 2^n) : pack 1 n (bitv s) = s := by
  induction n generalizing s with
  | zero => simp only [pow_zero] at h; simp [pack, show s = 0 by omega]
  | succ n ih =>
    rw [pack_cons, pow_one, show bitv s 0 = s%2 by simp [bitv]; split <;> omega,
      show (fun i => bitv s (i+1)) = bitv (s/2) by funext i; simp [bitv,Nat.testBit_add_one],
      ih _ (by rw [pow_succ] at h; omega), Nat.mod_add_div]

set_option maxHeartbeats 1200000 in
lemma tot_ok (off s : ℕ) (hs : s < 2^8192) :
    tot off s = ∑ i ∈ range 8192, (off+2*i) * bitv s i := by
  let f := bitv s
  have hf := bitv_le s
  have h0 : OK f 1 8192 s 0 := by
    constructor
    · rw [show ct f 1 = f by funext i; simp [ct]]
      exact (bitpack s _ hs).symm
    · simp [wt,pack]
  have h1 := next (n:=4096) hf (by decide) h0
  have h2 := next (n:=2048) hf (by decide) h1
  have h3 := next (n:=1024) hf (by decide) h2
  have h4 := next (n:=512) hf (by decide) h3
  have h5 := next (n:=256) hf (by decide) h4
  let C := ∑ i ∈ range 256, ct f 32 i
  let D := ∑ i ∈ range 256, i * ct f 32 i
  let E := ∑ i ∈ range 256, wt f 32 i
  have hc : C ≤ 256*32 := by
    simpa using (sum_le_sum (s:=range 256) (f:=ct f 32) (g:=fun _ => 32)
      fun i _ => ct_le _ hf _ i)
  have hd : D ≤ 256*(256*32) := by
    simpa using (sum_le_sum (s:=range 256) (f:=fun i => i*ct f 32 i) (g:=fun _ => 256*32)
      fun i hi => Nat.mul_le_mul (mem_range.mp hi).le (ct_le _ hf _ i))
  have he : E ≤ 256*(32*31) := by
    simpa using (sum_le_sum (s:=range 256) (f:=wt f 32) (g:=fun _ => 32*31)
      fun i _ => wt_le _ hf 32 i)
  have ec : pack 32 256 (ct f 32) % 18446744065119617025 = C + 4294967295*D :=
    Eq.trans (unpackC (ct f 32) 256) (Nat.mod_eq_of_lt (by omega : C + 4294967295*D < 18446744065119617025))
  have ew : pack 32 256 (wt f 32) % 4294967295 = E :=
    Eq.trans (unpackW (wt f 32) 256) (Nat.mod_eq_of_lt (by omega : E < 4294967295))
  let c1 := cc 1 s
  let w1 := ww 1 s 0
  let c2 := cc 2 c1
  let w2 := ww 2 c1 w1
  let c3 := cc 4 c2
  let w3 := ww 4 c2 w2
  let c4 := cc 8 c3
  let w4 := ww 8 c3 w3
  let c := cc 16 c4 % 18446744065119617025
  change off * (c % 4294967295) + 64*(c/4294967295) + 2*(ww 16 c4 w4 % 4294967295) =
    ∑ i ∈ range (32*256), (off+2*i)*f i
  have hc' : c = C + 4294967295*D := congrArg (· % 18446744065119617025) h5.1 |>.trans ec
  have hw' : ww 16 c4 w4 % 4294967295 = E := congrArg (· % 4294967295) h5.2 |>.trans ew
  rw [hc', hw', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : C < 4294967295),
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega : C < 4294967295), zero_add,
    chunks]
  dsimp [C,D,E,ct,wt]
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

def scan (f : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun i a => Nat.add a (f i)) n

def scans (f : ℕ → ℕ) (n : ℕ) :=
  let j := Nat.div n 64
  Nat.add (scan (fun k => scan (fun i => f (Nat.add (Nat.mul k 64) i)) 64) j)
    (normArg (fun k => scan (fun i => f (Nat.add (Nat.mul k 64) i)) (Nat.mod n 64)) j)

def slice (s w j : ℕ) := Nat.land (Nat.shiftRight s (Nat.mul w j)) (ones w)
def tile (s i : ℕ) :=
  let t := normArg (slice s 524288) (Nat.div i 64)
  slice t 8192 (Nat.mod i 64)
def piece (s k r : ℕ) :=
  tot (Nat.add (Nat.mul 16384 k) 1) (Nat.land (normArg (tile s) k) (ones r))
def first (s n : ℕ) :=
  Nat.add (scans (fun i => piece s i 8192) (Nat.div n 8192))
    (piece s (Nat.div n 8192) (Nat.mod n 8192))

lemma scan_eq (f : ℕ → ℕ) (n : ℕ) : scan f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

lemma scans_eq (f : ℕ → ℕ) (n : ℕ) : scans f n = ∑ i ∈ range n, f i := by
  change scan (fun k => scan (fun i => f (k*64+i)) 64) (n/64) +
    normArg (fun k => scan (fun i => f (k*64+i)) (n%64)) (n/64) = _
  rw [normArg_eq]
  simp only [scan_eq,mul_comm _ 64]
  rw [← chunks,← sum_range_add, Nat.div_add_mod]

lemma slice_bit (s w j i : ℕ) (hi : i<w) :
    (slice s w j).testBit i = s.testBit (w*j+i) := by
  change ((s >>> (w*j)) &&& (1 <<< w) - 1).testBit i = _
  simp [Nat.shiftLeft_eq, hi]

lemma tile_bit (s j i : ℕ) (hi : i<8192) :
    (tile s j).testBit i = s.testBit (8192*j+i) := by
  change (slice (normArg (slice s 524288) (j/64)) 8192 (j%64)).testBit i = _
  rw [slice_bit _ _ _ _ hi,normArg_eq,slice_bit _ _ _ _ (by omega)]
  congr 1
  omega

def value (s i : ℕ) := (2*i+1) * bitv s i

lemma piece_eq (s k r : ℕ) (hr : r ≤ 8192) :
    piece s k r = ∑ i ∈ range r, value s (8192*k+i) := by
  change tot (16384*k+1) (normArg (tile s) k &&& (1 <<< r) - 1) = _
  rw [normArg_eq,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,tot_ok _ _
    ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) hr))]
  symm
  refine sum_subset_zero_on_sdiff (range_mono hr) ?_ ?_
  · intro i hi
    simp only [mem_sdiff,mem_range] at hi
    simp [bitv, Nat.testBit_mod_two_pow,hi.2]
  · intro i hi
    have hi' := mem_range.mp hi
    simp only [value,bitv,Nat.testBit_mod_two_pow,decide_eq_true hi', Bool.true_and,
      tile_bit _ _ _ (lt_of_lt_of_le hi' hr), show 2*(8192*k+i)+1 = 16384*k+1+2*i by ring]

lemma first_eq (s n : ℕ) : first s n = ∑ i ∈ range n, value s i := by
  change scans (fun i => piece s i 8192) (n/8192) + piece s (n/8192) (n%8192) = _
  rw [scans_eq,piece_eq _ _ _ (by omega)]
  simp_rw [fun k => piece_eq s k 8192 le_rfl]
  rw [← chunks,← sum_range_add, Nat.div_add_mod]

lemma rs_eq (f : ℕ → ℕ) (d l n : ℕ) (h : n ≤ 2^d) :
    rs f d l n = ∑ i ∈ range n, f (l+i) := by
  induction d generalizing l n with
  | zero =>
    have : n = 0 ∨ n = 1 := by rw [pow_zero] at h; omega
    rcases this with rfl|rfl <;> simp [rs,cond_eq_ite]
  | succ d ih =>
    change (bif Nat.ble n 1 then (bif Nat.beq n 0 then 0 else f l)
      else rs f d l (n >>> 1) + rs f d (l+(n >>> 1)) (n-(n >>> 1))) = _
    by_cases hn : n ≤ 1
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp [cond_eq_ite]
    simp only [cond_eq_ite, Nat.ble_eq, if_neg hn, Nat.shiftRight_one]
    rw [pow_succ] at h
    rw [ih _ _ (by omega), ih _ _ (by omega)]
    have e := sum_range_add (fun i => f (l+i)) (n/2) (n-n/2)
    rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at e
    simpa only [add_assoc] using e.symm

lemma rs_zero (f : ℕ → ℕ) (d n : ℕ) (h : n ≤ 2^d) :
    rs f d 0 n = 0 ↔ ∀ i < n, f i = 0 := by
  rw [rs_eq _ _ _ _ h]
  simp

def trial (n k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i prev =>
      bif Nat.beq (Nat.mod n (Nat.sub 94 i)) 0 then Nat.beq n (Nat.sub 94 i) && prev
      else prev) k

lemma trial_ok (n k : ℕ) :
    trial n k = true ↔ ∀ i < k, 94-i ∣ n → n = 94-i := by
  induction k with
  | zero => simp [trial]
  | succ k ih =>
    change (bif Nat.beq (n%(94-k)) 0 then Nat.beq n (94-k) && trial n k else trial n k) = true ↔ _
    simp only [Nat.forall_lt_succ_right, cond_eq_ite, Nat.beq_eq]
    by_cases h : 94-k ∣ n
    · have e := Nat.mod_eq_zero_of_dvd h
      simp [Nat.beq_eq, e, h, ih, and_comm]
    · rw [if_neg (mt Nat.dvd_of_mod_eq_zero h)]
      simp [h, ih]

lemma prime_test {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 8803) :
    trial n 93 = true ↔ n.Prime := by
  rw [trial_ok]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn, ?_⟩
    intro m hm hsq hmd
    have h2 := (Nat.le_sqrt.mp hsq)
    have : m < 95 := by nlinarith
    have := h (94-m) (by omega) (by rwa [show 94-(94-m) = m by omega])
    rw [show 94-(94-m) = m by omega] at this
    nlinarith
  · intro h i _ hi
    exact ((Nat.prime_def.mp h).2 _ hi |>.resolve_left (by omega)).symm

def badGap (i : ℕ) : ℕ :=
  let q := p i
  let r := p (Nat.add i 1)
  bif Nat.ble 2 q && Nat.ble (Nat.add q 1) r && Nat.ble r 8803 && trial q 93 then
    rs (fun j => bif trial (Nat.add (Nat.add q 1) j) 93 then 1 else 0)
      6 0 (Nat.sub r (Nat.add q 1)) + (bif Nat.ble (Nat.sub r (Nat.add q 1)) 64 then 0 else 1)
  else 1

set_option maxHeartbeats 0 in
theorem tableCheck : rs badGap 11 0 1095 = 0 := by decide +kernel

lemma gap {i : ℕ} (hi : i < 1095) :
    (p i).Prime ∧ p i < p (i+1) ∧ p (i+1) ≤ 8803 ∧
    ∀ q : ℕ, (q.Prime → p i < q → p (i+1) ≤ q) := by
  have h := (rs_zero badGap 11 1095 (by decide)).mp tableCheck i hi
  let a := p i
  let b := p (i+1)
  let f := fun j => bif trial (a+1+j) 93 then 1 else 0
  change (bif Nat.ble 2 a && Nat.ble (a+1) b && Nat.ble b 8803 && trial a 93
    then rs f 6 0 (b-(a+1)) + (bif Nat.ble (b-(a+1)) 64 then 0 else 1) else 1) = 0 at h
  simp only [cond_eq_ite] at h
  split at h
  next e =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := e
    have hl : b-(a+1) ≤ 2^6 := by
      split at h
      next e => exact by simpa using e
      next => omega
    have hz : rs f 6 0 (b-(a+1)) = 0 := by omega
    refine ⟨(prime_test h1 (by omega)).mp h4,h2,h3,?_⟩
    intro q hq hlt
    change a < q at hlt
    change b ≤ q
    by_contra h5
    have hy := (rs_zero f _ _ hl).mp hz (q-(a+1)) (by omega)
    dsimp [f] at hy
    rw [Nat.add_sub_of_le hlt, (prime_test hq.two_le (by omega)).mpr hq] at hy
    contradiction
  next => contradiction

def multiples (keep : Bool) (L d : ℕ) :=
  Nat.shiftLeft (rep d (Nat.add (Nat.div L d) 1))
    (Nat.add (Nat.div d 2) (bif keep then d else 0))

def strikes (keep : Bool) (L a : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j prev =>
    bif Nat.beq j 0 then 0 else Nat.lor prev (multiples keep L (p j))) a

def sieve (keep : Bool) (L a : ℕ) :=
  Nat.xor (strikes keep L a) (ones L)

lemma p0 : p 0 = 2 := by decide +kernel
lemma pa : p 1095 = 8803 := by decide +kernel
lemma pb : p 24 = 97 := by decide +kernel

lemma pm {i j : ℕ} (h : i<j) (hj : j ≤ 1095) : p i < p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := (gap (i:=j) (by omega)).2.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | t
    · exact e
    · exact (ih t (by omega)).trans e

lemma p2 {i : ℕ} (hi : i ≤ 1095) : 2 ≤ p i := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · exact p0.ge
  exact p0.ge.trans (pm h hi).le

lemma cover {a q : ℕ} (ha : a ≤ 1095) (hq : q.Prime) :
    q < p a ↔ ∃ i < a, p i = q := by
  refine ⟨fun h => ?_,fun ⟨i,hi,e⟩ => e ▸ pm hi ha⟩
  induction a with
  | zero => rw [p0] at h; exact (not_lt.mpr hq.two_le h).elim
  | succ a ih =>
    rcases lt_trichotomy q (p a) with lt|eq|gt
    · obtain ⟨i,hi,e⟩ := ih (by omega) lt
      exact ⟨i,by omega,e⟩
    · exact ⟨a,by omega,eq.symm⟩
    · exact (not_lt.mpr ((gap (i:=a) (by omega)).2.2.2 q hq gt) h).elim

lemma bit_rep {d n i : ℕ} (hd : 0 < d) (hi : i < d*n) :
    (rep d n).testBit i = true ↔ d ∣ i := by
  rw [rep_eq hd]
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [sum_range_succ',mul_zero,pow_zero]
    simp_rw [Nat.mul_succ, pow_add, mul_comm _ ((2:ℕ)^d)]
    rw [← mul_sum, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne')]
    rw [Nat.mul_succ] at hi
    split
    next h =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e ▸ dvd_zero d, fun h' => by
        by_contra ne; exact not_le.mpr h (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h')⟩
    next h =>
      rw [ih (by omega)]
      exact ⟨fun t => by simpa [Nat.sub_add_cancel (le_of_not_gt h)] using dvd_add t (dvd_refl d), fun t => Nat.dvd_sub t dvd_rfl⟩

lemma bit_mult {d i L : ℕ} (hp : d.Prime) (h2 : 2 < d) (hi : i<L) (keep : Bool) :
    (multiples keep L d).testBit i = true ↔
      d ∣ 2*i+1 ∧ (keep = true → 2*i+1 ≠ d) := by
  have ho : 2*(d/2)+1 = d := by have := hp.eq_two_or_odd; omega
  have hl : L < d*(L/d+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div L d
    have := Nat.mod_lt L hp.pos
    omega
  have hd : d ∣ 2*i+1 ↔ d/2 ≤ i ∧ d ∣ i-d/2 := by
    constructor
    · intro e
      have hh := Nat.le_of_dvd (show 0<2*i+1 by omega) e
      have h : d ∣ 2*(i-d/2) := by rw [show 2*(i-d/2) = 2*i+1-d by omega]; exact Nat.dvd_sub e dvd_rfl
      refine ⟨by omega,(hp.dvd_mul.mp h).resolve_left fun k => ?_⟩
      exact not_le.mpr h2 (Nat.le_of_dvd (by decide) k)
    · rintro ⟨h,k⟩
      rw [show 2*i+1 = 2*(i-d/2)+d by omega]
      exact dvd_add (dvd_mul_of_dvd_right k _) dvd_rfl
  change ((rep d (L/d+1) <<< (d/2+(bif keep then d else 0))).testBit i = true) ↔ _
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit_rep hp.pos (by omega),hd]
  cases keep
  · simp
  · simp only [forall_const, cond_true]
    constructor
    · rintro ⟨ha,hb⟩
      rw [show i-(d/2+d)=i-d/2-d by omega] at hb
      exact ⟨⟨by omega,by rw [← Nat.sub_add_cancel (show d ≤ i-d/2 by omega)]; exact dvd_add hb dvd_rfl⟩,by omega⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩
      have := Nat.le_of_dvd (show 0 < i - d/2 by omega) hb
      exact ⟨by omega, by rw [show i-(d/2+d)=i-d/2-d by omega]; exact Nat.dvd_sub hb dvd_rfl⟩

def Rough (b n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → b ≤ q

lemma bit_strikes {a L i : ℕ} (ha : a ≤ 1095) (hi : i<L) (keep : Bool) :
    (strikes keep L a).testBit i = true ↔
    ∃ j < a, p j ∣ 2*i+1 ∧ (keep = true → 2*i+1 ≠ p j) := by
  induction a with
  | zero => simp [strikes]
  | succ a ih =>
    change ((bif Nat.beq a 0 then 0 else strikes keep L a ||| multiples keep L (p a)).testBit i = true) ↔ _
    by_cases h : a = 0
    · subst a
      simp [p0, show ¬2 ∣ 2*i+1 by omega]
    simp only [cond_eq_ite,Nat.beq_eq,if_neg h,Nat.testBit_or,Bool.or_eq_true,
      ih (by omega),bit_mult (gap (i:=a) (by omega)).1 (by rw [← p0]; exact pm (by omega) (by omega)) hi,
      Nat.exists_lt_succ_right]

lemma bit_sieve {a L i : ℕ} (ha : a ≤ 1095) (hi : i<L) (keep : Bool) :
    (sieve keep L a).testBit i = true ↔
    Rough (p a) (2*i+1) ∨ (keep = true ∧ (2*i+1).Prime) := by
  change ((strikes keep L a ^^^ (1 <<< L)-1).testBit i = true) ↔ _
  rw [Nat.testBit_xor, Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  have h := bit_strikes ha hi keep
  let n := 2*i+1
  have e : ¬ (strikes keep L a).testBit i = true ↔
      Rough (p a) n ∨ (keep = true ∧ n.Prime) := by
    rw [h]
    constructor
    · intro h'
      by_cases hh : keep = true ∧ n.Prime
      · exact Or.inr hh
      left
      intro q hq hd
      by_contra! lt
      obtain ⟨j,hj,rfl⟩ := (cover ha hq).mp lt
      exact h' ⟨j,hj,hd,fun hk en => hh ⟨hk, by change Nat.Prime (2*i+1); rwa [en]⟩⟩
    · rintro (hr|⟨hk,hn⟩) ⟨j,hj,hd,he⟩
      · exact not_lt.mpr (hr _ (gap (i:=j) (by omega)).1 hd) (pm hj ha)
      · exact he hk (((Nat.prime_def.mp hn).2 _ hd).resolve_left
          (by have := p2 (i:=j) (by omega); omega)).symm
  rw [← e]
  cases (strikes keep L a).testBit i <;> simp

open scoped Classical
noncomputable def R (x b : ℕ) := {n ∈ Icc 1 x | Rough b n}
noncomputable def Φ (x b : ℕ) := ∑ n ∈ R x b, n
def primes (x : ℕ) := {n ∈ range (x+1) | Nat.Prime n}
def P (x : ℕ) := ∑ n ∈ primes x, n

lemma mr {n x b : ℕ} : n ∈ R x b ↔ 1 ≤ n ∧ n ≤ x ∧ Rough b n := by
  simp [R,and_assoc]
lemma mp' {n x : ℕ} : n ∈ primes x ↔ n ≤ x ∧ n.Prime := by
  simp [primes]

lemma rough_prime {b n : ℕ} (h : n.Prime) : Rough b n ↔ b ≤ n := by
  refine ⟨fun t => t n h dvd_rfl, fun t q hq hd => ?_⟩
  rwa [((Nat.prime_def.mp h).2 _ hd).resolve_left hq.ne_one]

lemma short {x b n : ℕ} (hx : x < b*b) (hn : n ≤ x) (hpos : 0<n) (h : Rough b n) :
    n = 1 ∨ n.Prime := by
  by_cases he : n = 1
  · exact Or.inl he
  right
  by_contra np
  have hh := h _ (Nat.minFac_prime he) (Nat.minFac_dvd n)
  have := Nat.minFac_sq_le_self hpos np
  rw [sq] at this
  exact not_le.mpr hx ((Nat.mul_le_mul hh hh).trans (this.trans hn))

lemma short_phi {x b : ℕ} (hx : x < b*b) (hp : 0<x) (hb : 2 ≤ b) :
    Φ x b = 1 + (P x - P (b-1)) := by
  have e : R x b = insert 1 (primes x \ primes (b-1)) := by
    ext n
    rw [mr,mem_insert,mem_sdiff,mp',mp']
    constructor
    · rintro ⟨hn,hl,hr⟩
      rcases short hx hl hn hr with rfl|h
      · exact .inl rfl
      · have := (rough_prime h).mp hr
        exact .inr ⟨⟨hl,h⟩,fun k => by omega⟩
    · rintro (rfl|⟨⟨hl,h⟩,hh⟩)
      · exact ⟨le_rfl,hp,fun q hq hd => (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩
      · exact ⟨h.pos,hl,(rough_prime h).mpr (by by_contra! a; exact hh ⟨by omega,h⟩)⟩
  unfold Φ
  rw [e,sum_insert (by simp [primes,Nat.not_prime_one])]
  congr 1
  unfold P
  rcases le_total (b-1) x with h|h
  · have sub : primes (b-1) ⊆ primes x :=
      fun i hi => mp'.mpr ⟨(mp'.mp hi).1.trans h,(mp'.mp hi).2⟩
    exact Nat.eq_sub_of_add_eq (sum_sdiff sub)
  · have sub : primes x ⊆ primes (b-1) :=
      fun i hi => mp'.mpr ⟨(mp'.mp hi).1.trans h,(mp'.mp hi).2⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,sum_empty,Nat.sub_eq_zero_of_le
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _)]

lemma split_phi {q r : ℕ} (x : ℕ) (hlt : q < r)
    (hg : ∀ t : ℕ, t.Prime → q<t → r ≤ t) :
    Φ x q = Φ x r + (if q.Prime then q * Φ (x/q) q else 0) := by
  have sub : R x r ⊆ R x q := by
    intro n hn
    obtain ⟨a,b,c⟩ := mr.mp hn
    exact mr.mpr ⟨a,b,fun t ht hd => hlt.le.trans (c t ht hd)⟩
  have diff (n : ℕ) : n ∈ R x q \ R x r ↔ n ∈ R x q ∧ q.Prime ∧ q ∣ n := by
    rw [mem_sdiff]
    constructor
    · rintro ⟨h,hh⟩
      refine ⟨h,?_⟩
      by_contra k
      obtain ⟨a,b,c⟩ := mr.mp h
      refine hh (mr.mpr ⟨a,b,?_⟩)
      intro t ht hd
      rcases (c t ht hd).eq_or_lt with e|lt
      · exact (k (e.symm ▸ And.intro ht hd)).elim
      · exact hg t ht lt
    · rintro ⟨h,hq,hd⟩
      exact ⟨h,fun t => not_le.mpr hlt ((mr.mp t).2.2 q hq hd)⟩
  unfold Φ
  conv => lhs; rw [← sum_sdiff sub,add_comm]
  congr 1
  split
  next hq =>
    rw [mul_sum]
    symm
    apply sum_bij (fun m _ => m*q)
    · intro m hm
      obtain ⟨a,b,c⟩ := mr.mp hm
      rw [diff]
      refine ⟨mr.mpr ⟨Nat.mul_pos a hq.pos,(Nat.le_div_iff_mul_le hq.pos).mp b,?_⟩,hq,dvd_mul_left _ _⟩
      intro t ht hd
      rcases ht.dvd_mul.mp hd with h|h
      · exact c t ht h
      · exact (((Nat.prime_def.mp hq).2 _ h).resolve_left ht.ne_one).ge
    · intro m hm n hn he
      exact Nat.eq_of_mul_eq_mul_right hq.pos he
    · intro n hn
      obtain ⟨h,_,hd⟩ := (diff n).mp hn
      obtain ⟨a,b,c⟩ := mr.mp h
      obtain ⟨m,rfl⟩ := hd
      exact ⟨m,mr.mpr ⟨Nat.pos_of_mul_pos_left a,(Nat.le_div_iff_mul_le hq.pos).mpr
        (by rwa [mul_comm]),fun t ht e => c _ ht (e.trans (dvd_mul_left _ _))⟩,mul_comm _ _⟩
    · exact fun _ _ => mul_comm _ _
  next hn =>
    have : R x q \ R x r = ∅ := by ext n; simp [diff,hn]
    simp [this]

lemma rec_phi (x i j : ℕ) (hj : j ≤ 1095) (hi : i ≤ j) :
    Φ x (p i) = Φ x (p j) + ∑ k ∈ Ico i j, p k * Φ (x/p k) (p k) := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    obtain ⟨hp,hlt,_,hg⟩ := gap (i:=j) (by omega)
    rw [ih (by omega), split_phi x hlt hg, if_pos hp, sum_Ico_succ_top h]
    ac_rfl

def tri (x : ℕ) := Nat.div (Nat.mul x (Nat.add x 1)) 2
lemma phi2 (x : ℕ) : Φ x (p 0) = tri x := by
  rw [p0]
  have e : R x 2 = range (x+1) \ {0} := by
    ext n
    rw [mr,mem_sdiff,mem_range,mem_singleton]
    have : Rough 2 n := fun q hq _ => hq.two_le
    simp only [this, and_true]
    omega
  unfold Φ
  have h : ({0} : Finset ℕ) ⊆ range (x+1) := by simp
  have hx := sum_sdiff (f:=fun i : ℕ => i) h
  rw [sum_singleton,add_zero] at hx
  rw [e,hx]
  change _ = x*(x+1)/2
  have := sum_range_id_mul_two (x+1)
  rw [Nat.add_sub_cancel,mul_comm (x+1)] at this
  omega

lemma first_as (s x : ℕ) (t : Finset ℕ)
    (ht : ∀ i, i < (x+1)/2 → ((s.testBit i = true) ↔ 2*i+1 ∈ t))
    (ho : ∀ n ∈ t, n % 2 = 1 ∧ n ≤ x) :
    first s ((x+1)/2) = ∑ n ∈ t, n := by
  rw [first_eq]
  simp only [value,bitv,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun i _ => 2*i+1)
  · intro i hi
    obtain ⟨hl,hb⟩ := mem_filter.mp hi
    exact (ht i (mem_range.mp hl)).mp hb
  · intros i _ j _ h
    omega
  · intro n hn
    obtain ⟨hn1,hn2⟩ := ho n hn
    have e : n/2 < (x+1)/2 := by omega
    have en : 2*(n/2)+1 = n := by omega
    exact ⟨n/2,mem_filter.mpr ⟨mem_range.mpr e,(ht _ e).mpr (en.symm ▸ hn)⟩,en⟩
  · intros; rfl

lemma first_phi {x L a : ℕ} (ha : a ≤ 1095) (ha' : 0 < a) (hl : x ≤ 2*L) :
    first (sieve false L a) ((x+1)/2) = Φ x (p a) := by
  apply first_as
  · intro i hi
    rw [bit_sieve ha (by omega),mr]
    simp only [Bool.false_eq_true,false_and,or_false]
    exact ⟨fun h => ⟨by omega,by omega,h⟩,fun h => h.2.2⟩
  · intro n hn
    obtain ⟨_,h,r⟩ := mr.mp hn
    have hne : ¬ 2 ∣ n := fun h2 => not_le.mpr (pm ha' ha) (p0.symm ▸ r 2 Nat.prime_two h2)
    exact ⟨by omega,h⟩

lemma first_P {x L a : ℕ} (ha : a ≤ 1095) (hp : 2 ≤ x) (hl : x ≤ 2*L)
    (hs : x < p a * p a) :
    1 + first (sieve true L a) ((x+1)/2) = P x := by
  have e : first (sieve true L a) ((x+1)/2) = ∑ n ∈ insert 1 (primes x \ {2}), n := by
    apply first_as
    · intro i hi
      rw [bit_sieve ha (by omega),mem_insert,mem_sdiff,mp',mem_singleton]
      simp only [true_and]
      constructor
      · rintro (h|h)
        · rcases short hs (by omega : 2*i+1 ≤ x) (by omega) h with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨⟨by omega,h1⟩,by omega⟩
        · exact Or.inr ⟨⟨by omega,h⟩,by omega⟩
      · rintro (h|⟨⟨_,h⟩,_⟩)
        · rw [h]
          left
          exact fun q hq hd => (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
        · exact Or.inr h
    · intro n hn
      rw [mem_insert,mem_sdiff,mp',mem_singleton] at hn
      rcases hn with rfl|⟨⟨hlt,hpr⟩,hne⟩
      · omega
      exact ⟨hpr.eq_two_or_odd.resolve_left hne,hlt⟩
  have h : ({2} : Finset ℕ) ⊆ primes x := singleton_subset_iff.mpr (mp'.mpr ⟨hp,Nat.prime_two⟩)
  have he := sum_sdiff (f:=fun i : ℕ => i) h
  rw [sum_singleton] at he
  rw [e,sum_insert (by simp [primes,Nat.not_prime_one])]
  unfold P
  omega
def unitVal (s i : Nat) :=
  let x := normArg (tile s) (Nat.div i 8192)
  Nat.mul (Nat.add (Nat.mul 2 i) 1) (Nat.land (Nat.shiftRight x (Nat.mod i 8192)) 1)

def fine (s n : Nat) :=
  let b := Nat.div n 64
  Nat.add (normArg (fun j => first s (Nat.mul j 64)) b)
    (normArg (fun j => scan (fun i => unitVal s (Nat.add (Nat.mul j 64) i)) (Nat.mod n 64)) b)

def sm (x : Nat) :=
  bif Nat.ble 2 x then Nat.add 1 (normArg (fine (sieve true 409600 160)) (Nat.div (Nat.add x 1) 2))
  else 0

def len (j : Nat) :=
  bif Nat.ble j 39 then 38800000 else
  bif Nat.ble j 63 then 11000000 else
  bif Nat.ble j 99 then 3600000 else
  bif Nat.ble j 159 then 1200000 else 409600

def leaf (t j : Nat) :=
  bif Nat.ble (Nat.add t 1) (Nat.mul (p j) (p j)) && Nat.ble t 819200 then
    Nat.add 1 (Nat.sub (sm t) (sm (Nat.sub (p j) 1))) else
    first (normArg (fun L => sieve false L j) (len j)) (Nat.div (Nat.add t 1) 2)

def row (x j : Nat) :=
  Nat.mul (p j) (scan (fun k =>
    let u := Nat.sub 1094 k
    Nat.mul (p u) (leaf (Nat.div (Nat.div x (p j)) (p u)) j)) (Nat.sub 1094 j))

def pairs (x l n : Nat) := rs (normArg (row x)) 11 l n
lemma unit_eq (s i : ℕ) : unitVal s i = value s i := by
  change (2*i+1) * ((normArg (tile s) (i/8192) >>> (i%8192)) &&& 1) = _
  rw [normArg_eq, Nat.and_one_is_mod]
  unfold value bitv
  congr 1
  have e : (tile s (i/8192) >>> (i%8192)).testBit 0 = s.testBit i := by
    rw [Nat.testBit_shiftRight,add_zero,tile_bit _ _ _ (by omega), Nat.div_add_mod]
  rw [← e,Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

lemma fine_eq (s n : ℕ) : fine s n = first s n := by
  change normArg (fun j => first s (j*64)) (n/64) +
    normArg (fun j => scan (fun i => unitVal s (j*64+i)) (n%64)) (n/64) = _
  simp only [normArg_eq, first_eq, scan_eq,unit_eq]
  rw [← sum_range_add,mul_comm _ 64,Nat.div_add_mod]

lemma sm_ok {x : ℕ} (h : x ≤ 819200) : sm x = P x := by
  change (bif Nat.ble 2 x then 1 + normArg (fine (sieve true 409600 160)) ((x+1)/2) else 0) = _
  simp only [cond_eq_ite, Nat.ble_eq,normArg_eq,fine_eq]
  split
  next hx =>
    exact first_P (by decide) hx (by omega) (by rw [show p 160 = 947 by decide +kernel]; omega)
  next hx =>
    have e : primes x = ∅ := by
      ext i
      rw [mp']
      simp only [notMem_empty,iff_false]
      rintro ⟨a,b⟩
      have := b.two_le
      omega
    simp [P,e]

lemma plen {j t : ℕ} (hj : 24 ≤ j) (hj' : j ≤ 1095)
    (h : t * (p j) * (p j) ≤ 667515565537) : t ≤ 2 * len j := by
  have bound (k z : ℕ) (hk : k ≤ j) (hz : p k = z) : t*z*z ≤ 667515565537 := by
    have e : z ≤ p j := by rw [← hz]; exact (hk.eq_or_lt.elim (by intro e; rw [e]) (fun l => (pm l hj').le))
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ e) e).trans h
  change t ≤ 2 * (bif Nat.ble j 39 then 38800000 else bif Nat.ble j 63 then 11000000 else
    bif Nat.ble j 99 then 3600000 else bif Nat.ble j 159 then 1200000 else 409600)
  simp only [cond_eq_ite,Nat.ble_eq]
  split
  · have := bound 24 97 hj pb; omega
  split
  · have := bound 40 179 (by omega) (by decide +kernel); omega
  split
  · have := bound 64 313 (by omega) (by decide +kernel); omega
  split
  · have := bound 100 547 (by omega) (by decide +kernel); omega
  · have := bound 160 947 (by omega) (by decide +kernel); omega

lemma leaf_ok {x j i : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hj : 24 ≤ j) (hji : j < i) (hi : i < 1095) :
    leaf (x / p j / p i) j = Φ (x / p j / p i) (p j) := by
  let t := x / p j / p i
  have hji' := pm hji hi.le
  have hu := pm hi le_rfl
  rw [pa] at hu
  have hj' := p2 (i:=j) (by omega)
  have hp : 0 < t := by
    change 1 ≤ x / p j / p i
    rw [Nat.le_div_iff_mul_le (by omega),Nat.le_div_iff_mul_le (by omega),one_mul]
    exact (Nat.mul_le_mul hu.le (hji'.trans hu).le).trans (by omega)
  change (bif Nat.ble (t+1) (p j * p j) && Nat.ble t 819200
    then 1 + (sm t - sm (p j - 1)) else first (normArg (fun L => sieve false L j) (len j)) ((t+1)/2)) = Φ t (p j)
  simp only [cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  split
  next h => rw [sm_ok h.2,sm_ok (by omega),short_phi h.1 hp hj']
  next =>
    rw [normArg_eq]
    apply first_phi (by omega) (by omega)
    apply plen hj (by omega)
    calc
      _ ≤ t * p i * p j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hji'.le)
      _ ≤ x / p j * p j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ x := Nat.div_mul_le_self _ _
      _ ≤ _ := hx'

noncomputable def rowSum (x j : ℕ) := p j * ∑ i ∈ Ico (j+1) 1095, p i * Φ (x / p j / p i) (p j)

lemma rs_ico (f : ℕ → ℕ) (d l n : ℕ) (h : n ≤ 2^d) :
    rs f d l n = ∑ i ∈ Ico l (l+n), f i := by
  rw [rs_eq _ _ _ _ h,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

lemma row_ok {x j : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hj : j ∈ Ico 24 1095) : row x j = rowSum x j := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  let f := fun i => p i * leaf (x / p j / p i) j
  change p j * scan (fun k => f (1094-k)) (1094-j) = _
  rw [scan_eq, ← Nat.Ico_zero_eq_range,sum_Ico_reflect f 0 (n:=1094) (by omega),
    show 1094+1-(1094-j) = j+1 by omega]
  unfold rowSum
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  unfold f
  rw [leaf_ok hx hx' ha hl hh]

lemma pairs_ok {x l n : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hl : 24 ≤ l) (hn : l+n ≤ 1095) :
    pairs x l n = ∑ i ∈ Ico l (l+n), rowSum x i := by
  rw [pairs,rs_ico _ _ _ _ (by omega)]
  apply sum_congr rfl
  intro j hj
  rw [normArg_eq,row_ok hx hx' (by simp only [mem_Ico] at *; omega)]

lemma triangle (x : ℕ) :
    Φ x (p 1095) + (∑ i ∈ Ico 24 1095, p i * Φ (x/p i) (p 24)) =
    Φ x (p 24) + (∑ j ∈ Ico 24 1095, rowSum x j) := by
  have e := rec_phi x 24 1095 le_rfl (by decide)
  rw [e]
  have h : (∑ i ∈ Ico 24 1095, p i * Φ (x/p i) (p 24)) =
      (∑ i ∈ Ico 24 1095, p i * Φ (x/p i) (p i)) + ∑ j ∈ Ico 24 1095, rowSum x j := by
    unfold rowSum
    simp only [mul_sum]
    rw [sum_Ico_Ico_comm',← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [rec_phi (x/p i) 24 i b.le a,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm (p i) (p j)]
    ring
  rw [h,add_assoc]

def little (d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun t _ => tri t)
    (fun _ recu t j =>
      bif Nat.beq j 0 then tri t else
      bif Nat.ble t 77600000 then first (sieve false 38800000 j) (Nat.div (Nat.add t 1) 2)
      else Nat.sub (tri t) (scan (fun i => Nat.mul (p i) (recu (Nat.div t (p i)) i)) j)) d

lemma little_ok {d j : ℕ} (hj : j ≤ d) (hd : d ≤ 24) (t : ℕ) :
    little d t j = Φ t (p j) := by
  induction d generalizing t j with
  | zero => have : j = 0 := by omega
            subst j; rw [phi2]; rfl
  | succ d ih =>
    change (bif Nat.beq j 0 then tri t else
      bif Nat.ble t 77600000 then first (sieve false 38800000 j) ((t+1)/2)
      else tri t - scan (fun i => p i * little d (t / p i) i) j) = _
    simp only [cond_eq_ite,Nat.beq_eq,Nat.ble_eq]
    split
    next h => rw [h,phi2]
    next h =>
      split
      next ht => exact first_phi (by omega) (by omega) (by omega)
      next =>
        rw [scan_eq,← phi2,rec_phi t 0 j (by omega) (by omega),Nat.Ico_zero_eq_range]
        have hh := sum_congr (s₁:=range j) (s₂:=range j) rfl
          (f:=fun i => p i * little d (t / p i) i)
          (g:=fun i => p i * Φ (t/p i) (p i))
          (fun i hi => by rw [ih (by have := mem_range.mp hi; omega) (by omega)])
        rw [hh,Nat.add_sub_cancel]

def linear (x : ℕ) :=
  rs (fun i => Nat.mul (p i) (little 24 (Nat.div x (p i)) 24)) 11 24 1071

lemma relation {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) :
    Φ x 8803 + linear x = little 24 x 24 + pairs x 24 1071 := by
  rw [← pa,little_ok le_rfl le_rfl, pairs_ok hx hx' le_rfl le_rfl, linear,rs_ico _ _ _ _ (by decide)]
  change _ + (∑ i ∈ Ico 24 1095, p i * little 24 (x / p i) 24) = _
  simp_rw [little_ok (j:=24) le_rfl le_rfl]
  exact triangle x

lemma pairs_split {x l a b : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hl : 24 ≤ l) (hn : l+(a+b) ≤ 1095) :
    pairs x l (a+b) = pairs x l a + pairs x (l+a) b := by
  rw [pairs_ok hx hx' hl hn, pairs_ok hx hx' hl (by omega),
    pairs_ok hx hx' (by omega) (by omega),sum_Ico_consecutive _ (by omega) (by omega),add_assoc]

def bigP (x : Nat) :=
  Nat.add 1 (first (sieve true 38000000 1095) (Nat.div (Nat.add x 1) 2))

def coin (x i : Nat) :=
  let q := unitVal (sieve true 409600 160) i
  bif Nat.ble i 4400 then 0 else
  bif Nat.beq q 0 then 0 else
  Nat.mul q (Nat.sub (bigP (Nat.div x q)) (sm (Nat.sub q 1)))

def bin (x k : Nat) :=
  scan (fun i => coin x (Nat.add (Nat.mul 512 k) i)) 512

def semi (x : Nat) := rs (bin x) 10 0 800
lemma Pmono : Monotone P := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mp'.mpr ⟨(mp'.mp hn).1.trans h,(mp'.mp hn).2⟩
  · intros; omega

lemma Psucc (n : ℕ) : P (n+1) = P n + (if (n+1).Prime then n+1 else 0) := by
  unfold P primes
  rw [sum_filter,sum_filter,sum_range_succ]

def cost (x q : ℕ) : ℕ := if q.Prime then q*(P (x/q) - P (q-1)) else 0

lemma semiAux {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    {n : ℕ} (hn : 8802 ≤ n) (hu : n ≤ 819199) :
    Φ x 8803 + P 8802 = Φ x (n+1) + P n + ∑ q ∈ Ico 8803 (n+1), cost x q := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hs : x/(n+1) < (n+1)*(n+1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact lt_of_lt_of_le (show x < 8803*8803*8803 by omega)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hp : 0 < x/(n+1) := Nat.div_pos (by omega) (by omega)
    rw [ih (by omega),split_phi x (Nat.lt_succ_self (n+1)) (fun _ _ e => e),Psucc,
      sum_Ico_succ_top (show 8803 ≤ n+1 by omega),short_phi hs hp (by omega)]
    unfold cost
    rw [Nat.add_sub_cancel]
    split <;> ring

lemma semiMath {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) :
    Φ x 8803 + P 8802 = 1 + P x + ∑ q ∈ Ico 8803 819200, cost x q := by
  have h := semiAux hx hx' (n:=819199) (by decide) le_rfl
  rw [short_phi (by omega : x < (819199+1)*(819199+1)) (by omega) (by decide),
    Nat.add_sub_cancel,add_assoc 1, Nat.sub_add_cancel (Pmono (by omega : 819199 ≤ x))] at h
  exact h

lemma oddCosts (x : ℕ) :
    (∑ q ∈ Ico 8803 819200, cost x q) =
    ∑ i ∈ range 409600, if i ≤ 4400 then 0 else cost x (2*i+1) := by
  have e (q : ℕ) (hq : 8803 ≤ q) (he : q % 2 ≠ 1) : cost x q = 0 := by
    have h : ¬ q.Prime := fun k => by have := k.eq_two_or_odd; omega
    simp [cost,h]
  rw [← sum_filter_of_ne (p:=fun q => q%2 = 1) (by
    intro q hq h
    by_contra hh
    exact h (e q (mem_Ico.mp hq).1 hh))]
  rw [show (fun i => if i ≤ 4400 then 0 else cost x (2*i+1)) =
      (fun i => if ¬ i ≤ 4400 then cost x (2*i+1) else 0) by funext i; rw [ite_not],
    ← sum_filter]
  symm
  apply sum_bij (fun i _ => 2*i+1)
  · intro i hi
    simp only [mem_filter,mem_range,mem_Ico] at *
    omega
  · intros i _ j _ h; omega
  · intro q hq
    simp only [mem_filter,mem_Ico] at hq
    refine ⟨q/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_⟩
    omega
  · intros; rfl

lemma oddVal {i : ℕ} (hi : i < 409600) (hi' : 4400 < i) :
    unitVal (sieve true 409600 160) i = if (2*i+1).Prime then 2*i+1 else 0 := by
  rw [unit_eq]
  have h : (sieve true 409600 160).testBit i = true ↔ (2*i+1).Prime := by
    rw [bit_sieve (by decide) hi]
    simp only [true_and,or_iff_right_iff_imp]
    intro r
    exact (short (by rw [show p 160 = 947 by decide +kernel]; omega :
      2*i+1 < p 160 * p 160) le_rfl (by omega) r).resolve_left (by omega)
  simp [value,bitv,h]

lemma coin_ok {x i : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) (hi : i < 409600) :
    coin x i = if i ≤ 4400 then 0 else cost x (2*i+1) := by
  let q := unitVal (sieve true 409600 160) i
  change (bif Nat.ble i 4400 then 0 else bif Nat.beq q 0 then 0 else
    q * (bigP (x/q) - sm (q-1))) = _
  simp only [cond_eq_ite,Nat.ble_eq,Nat.beq_eq]
  by_cases hl : i ≤ 4400
  · simp [hl]
  rw [if_neg hl,if_neg hl]
  have h : q = _ := oddVal hi (by omega)
  rw [h]
  unfold cost
  by_cases hp : (2*i+1).Prime
  · rw [if_pos hp,if_pos hp,if_neg (by omega),sm_ok (by omega)]
    have hu : x/(2*i+1) ≤ 76000000 := by
      have ht := Nat.div_mul_le_self x (2*i+1)
      have he : 8803 ≤ 2*i+1 := by omega
      have := (Nat.mul_le_mul_left _ he).trans ht
      omega
    have hm : 2 ≤ x/(2*i+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact congrArg (fun a => (2*i+1)*(a-P (2*i+1-1))) (first_P (a:=1095)
      (L:=38000000) le_rfl hm (by omega) (by rw [pa]; omega))
  · simp [hp]

lemma semi_ok {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) :
    Φ x 8803 + P 8802 = 1 + P x + semi x := by
  rw [semiMath hx hx', oddCosts]
  unfold semi
  rw [rs_eq _ _ _ _ (by decide)]
  apply congrArg (fun z => 1 + P x + z)
  change (∑ i ∈ range (512*800), if i ≤ 4400 then 0 else cost x (2*i+1)) = _
  rw [chunks]
  apply sum_congr rfl
  intro j hj
  change _ = scan (fun i => coin x (512*(0+j)+i)) 512
  rw [scan_eq,zero_add]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hj
  have := mem_range.mp hi
  exact (coin_ok hx hx' (by omega)).symm
lemma prefix_eq (x : ℕ) : S (Nat.count Nat.Prime (x+1)) = P x := by
  apply sum_bij (fun i _ => Nat.nth Nat.Prime i)
  · intro i hi
    exact mp'.mpr ⟨Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (mem_range.mp hi)),Nat.prime_nth_prime _⟩
  · intro i _ j _ h
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  · intro q hq
    obtain ⟨h,hp⟩ := mp'.mp hq
    exact ⟨Nat.count Nat.Prime q,mem_range.mpr (Nat.count_strict_mono hp (by omega)),Nat.nth_count hp⟩
  · intros; rfl

lemma refute (h₁ : P 468872968241 = 4169395490114624428834)
    (h₂ : P 667515565537 = 8338790980229248857668) :
    ¬ (∀ n : ℕ, a n = 0 ↔ n ∈ ({0, 2, 532} : Finset ℕ)) := by
  let n := Nat.count Nat.Prime (468872968241+1)
  let k := Nat.count Nat.Prime (667515565537+1)
  have h : n ≤ k := Nat.count_monotone Nat.Prime (by decide : 468872968241+1 ≤ 667515565537+1)
  have hn : S n = 4169395490114624428834 := (prefix_eq _).trans h₁
  have hk : S k = 8338790980229248857668 := (prefix_eq _).trans h₂
  have hbig : 532 < n := by
    have hb : S n ≤ ∑ _i ∈ range n, 468872968241 := by
      apply sum_le_sum
      intro i hi
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (mem_range.mp hi))
    rw [sum_const,card_range,smul_eq_mul] at hb
    omega
  have join : S n + F n (k-n) = S k := by
    have e : S (n+(k-n)) = S n + F n (k-n) := sum_range_add (Nat.nth Nat.Prime) n (k-n)
    rwa [Nat.add_sub_of_le h,eq_comm] at e
  have hz : a n = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le (s:={d : ℕ | ∃ m : ℕ, F n m + d = S n}) ?_)
    exact ⟨k-n,by omega⟩
  intro e
  have := (e n).mp hz
  simp only [mem_insert,mem_singleton] at this
  omega

theorem baseCheck : sm 8802 = 4478234 := by decide +kernel
lemma baseValue : P 8802 = 4478234 := (sm_ok (by decide)).symm.trans baseCheck

lemma certify (x u v w z t : ℕ) (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hc : little 24 x 24 = u) (hd : linear x = v) (he : pairs x 24 1071 = w)
    (hf : semi x = z) (num : 4478234 + u + w = 1 + t + z + v) : P x = t := by
  have h := relation hx hx'
  have k := semi_ok hx hx'
  rw [hc,hd,he] at h
  rw [baseValue,hf] at k
  omega

set_option maxHeartbeats 0 in
theorem semis : semi 468872968241 = 2673552966779212574537 ∧ semi 667515565537 = 5516139983145836899846 := by decide +kernel

set_option maxHeartbeats 0 in
theorem smallA : little 24 468872968241 24 = 13363154617692706529168 ∧ linear 468872968241 = 9036942788946446849799 := by decide +kernel

set_option maxHeartbeats 0 in
theorem smallB : little 24 667515565537 24 = 27084536033985482273118 ∧ linear 667515565537 = 18316362569669873101824 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA24 : pairs 468872968241 24 16 = 964768495957570658328 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB24 : pairs 667515565537 24 16 = 1954944978378265979824 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA40 : pairs 468872968241 40 24 = 567517600269995484529 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB40 : pairs 667515565537 40 24 = 1154803906512746208457 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA64 : pairs 468872968241 64 36 = 344103455592041178286 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB64 : pairs 667515565537 64 36 = 701125557999570143984 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA100 : pairs 468872968241 100 90 = 320384634123140389433 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB100 : pairs 667515565537 100 90 = 635512718794828546641 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA190 : pairs 468872968241 190 180 = 209762310528761713506 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB190 : pairs 667515565537 190 180 = 412040865899688150427 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA370 : pairs 468872968241 370 240 = 86155621209678080030 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB370 : pairs 667515565537 370 240 = 170981085229377726899 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsA610 : pairs 468872968241 610 485 = 24044510466385341657 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowsB610 : pairs 667515565537 610 485 = 57348386244995351755 := by decide +kernel

lemma combine {x a b l u v : ℕ} (hx : 100000000 ≤ x) (hy : x ≤ 667515565537)
    (hl : 24 ≤ l) (hn : l+(a+b) ≤ 1095)
    (h : pairs x l a = u) (k : pairs x (l+a) b = v) : pairs x l (a+b) = u+v :=
  (pairs_split hx hy hl hn).trans (congrArg₂ Nat.add h k)

lemma fromA370 : pairs 468872968241 370 725 = 110200131676063421687 :=
  combine (x:=468872968241) (l:=370) (a:=240) (b:=485) (u:=86155621209678080030) (v:=24044510466385341657)
    (by decide) (by decide) (by decide) (by decide) rowsA370 rowsA610

lemma fromA190 : pairs 468872968241 190 905 = 319962442204825135193 :=
  combine (x:=468872968241) (l:=190) (a:=180) (b:=725) (u:=209762310528761713506) (v:=110200131676063421687)
    (by decide) (by decide) (by decide) (by decide) rowsA190 fromA370

lemma fromA100 : pairs 468872968241 100 995 = 640347076327965524626 :=
  combine (x:=468872968241) (l:=100) (a:=90) (b:=905) (u:=320384634123140389433) (v:=319962442204825135193)
    (by decide) (by decide) (by decide) (by decide) rowsA100 fromA190

lemma fromA64 : pairs 468872968241 64 1031 = 984450531920006702912 :=
  combine (x:=468872968241) (l:=64) (a:=36) (b:=995) (u:=344103455592041178286) (v:=640347076327965524626)
    (by decide) (by decide) (by decide) (by decide) rowsA64 fromA100

lemma fromA40 : pairs 468872968241 40 1055 = 1551968132190002187441 :=
  combine (x:=468872968241) (l:=40) (a:=24) (b:=1031) (u:=567517600269995484529) (v:=984450531920006702912)
    (by decide) (by decide) (by decide) (by decide) rowsA40 fromA64

lemma fromA24 : pairs 468872968241 24 1071 = 2516736628147572845769 :=
  combine (x:=468872968241) (l:=24) (a:=16) (b:=1055) (u:=964768495957570658328) (v:=1551968132190002187441)
    (by decide) (by decide) (by decide) (by decide) rowsA24 fromA40

theorem sumA : P 468872968241 = 4169395490114624428834 :=
  certify 468872968241 13363154617692706529168 9036942788946446849799 2516736628147572845769
    2673552966779212574537 4169395490114624428834 (by decide) (by decide) smallA.1 smallA.2 fromA24 semis.1 (by decide)

lemma fromB370 : pairs 667515565537 370 725 = 228329471474373078654 :=
  combine (x:=667515565537) (l:=370) (a:=240) (b:=485) (u:=170981085229377726899) (v:=57348386244995351755)
    (by decide) (by decide) (by decide) (by decide) rowsB370 rowsB610

lemma fromB190 : pairs 667515565537 190 905 = 640370337374061229081 :=
  combine (x:=667515565537) (l:=190) (a:=180) (b:=725) (u:=412040865899688150427) (v:=228329471474373078654)
    (by decide) (by decide) (by decide) (by decide) rowsB190 fromB370

lemma fromB100 : pairs 667515565537 100 995 = 1275883056168889775722 :=
  combine (x:=667515565537) (l:=100) (a:=90) (b:=905) (u:=635512718794828546641) (v:=640370337374061229081)
    (by decide) (by decide) (by decide) (by decide) rowsB100 fromB190

lemma fromB64 : pairs 667515565537 64 1031 = 1977008614168459919706 :=
  combine (x:=667515565537) (l:=64) (a:=36) (b:=995) (u:=701125557999570143984) (v:=1275883056168889775722)
    (by decide) (by decide) (by decide) (by decide) rowsB64 fromB100

lemma fromB40 : pairs 667515565537 40 1055 = 3131812520681206128163 :=
  combine (x:=667515565537) (l:=40) (a:=24) (b:=1031) (u:=1154803906512746208457) (v:=1977008614168459919706)
    (by decide) (by decide) (by decide) (by decide) rowsB40 fromB64

lemma fromB24 : pairs 667515565537 24 1071 = 5086757499059472107987 :=
  combine (x:=667515565537) (l:=24) (a:=16) (b:=1055) (u:=1954944978378265979824) (v:=3131812520681206128163)
    (by decide) (by decide) (by decide) (by decide) rowsB24 fromB40

theorem sumB : P 667515565537 = 8338790980229248857668 :=
  certify 667515565537 27084536033985482273118 18316362569669873101824 5086757499059472107987
    5516139983145836899846 8338790980229248857668 (by decide) (by decide) smallB.1 smallB.2 fromB24 semis.2 (by decide)

end Resta

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309655.main) :=
  Resta.refute Resta.sumA Resta.sumB
