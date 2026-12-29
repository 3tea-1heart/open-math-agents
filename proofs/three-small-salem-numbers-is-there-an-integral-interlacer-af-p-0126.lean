import OMAStatements.S_three_small_salem_numbers_is_there_an_integral_interlacer_af_p_0126

-- Credit: @ArcaneSgtPepper
-- Original proof: https://github.com/lefttosolve2/open-math-agents/pull/378030 (c6934a2)
-- 本地复验仅补充来源注释，数学证明及 Lean 代码均沿用原作者版本。

/-
No strict interlacer for any of the three traces, even after any
finite cyclotomic supplement.

Proof outline

* Lagrange interpolation converts the quotient into a positive atomic
  probability measure with integral polynomial expectations. The
  exceptional atom is at t + 1/t, with t in a certified interval of
  length 10^(-40). All other atoms lie in [-2,2].
* Multiplication by nonnegative polynomials of expectation one lets
  us assume Best. Then the moments of z^n + z^(-n), written as
  polynomials in z + z^(-1), are nonnegative integers a(n). They
  obey a(i+j) >= a(i)+a(j)-1 for i,j > 0, and grow eventually.
* The matrix of moments indexed by absolute differences is controlled
  by its exceptional atom and a positive semidefinite remainder.
  Use a filter with a zero at t^(-1), then test on the sum or
  difference of a vector and its reflection. The two inequalities
  bound the next possible integer moment.
* Let m be the first positive index with a nonzero moment. If m is
  small, a long initial periodic segment may be spliced down by a
  multiple of m. The splice changes the filter at one boundary only.
  We bound that error and the rounding error from representing
  t + 1/t with denominator 2^48.
* Otherwise we know a(1), ..., a(2G) vanish, with G either 22 or 27.
  Take the last gap of G zeros. On the two sides of the test use
  short blocks whose internal matrix is now known exactly. The
  cross terms involve only the moments starting just after the gap.
  This removes any bound on the position of the gap.

The two finite searches are ordinary Nat functions. Each candidate
passes a proved necessary condition. A vector used to test a matrix
can be chosen by any rule. No effectiveness assumption on that rule
enters the proof. The last part partitions the two search spaces into
intervals and evaluates every interval in the kernel. Theorems about
coverage check that the partition leaves no gaps.
-/

-- First search. A true result certifies exclusion on [l,r).
namespace SInter

def K : Nat := 118
def B : Nat := 2^K
def Q : Nat := 2^48
def S : Nat := 2^17
def H : Nat := 2^22
def D : Nat := 2^82

def upto (f : Nat → Bool) : Nat → Bool
| 0 => true
| i+1 => f i && upto f i

def digit (v off : Nat) : Nat :=
  ((((v >>> (off-1))+1) >>> 1) + B/2) &&& (B-1)

def boundN (v off : Nat) : Nat :=
  ((((v >>> (off-1))+1) >>> 1)) &&& (B-1)

def fixp (old aux m y : Nat) : Nat :=
  (((S*old + y*aux + (3*S*H + S/2 - y*H)*m - S*aux) >>> 17) &&& ((2*H-1)*m))

def slot (d n : Nat) := 5 * (d+5-n)

def tagNext (d n x tag : Nat) :=
  if n == d then (d <<< 30) + ((min x 31) <<< 25)
  else if n < d + 6 then tag + ((min x 31) <<< (slot d n)) else tag

def skipped (l r d n tag : Nat) : Bool :=
  if d == 0 then decide (r ≤ ((n+1) <<< 30))
  else tag ≥ r || l ≥ tag + (1 <<< slot d n)

def probe (lam m l rgt : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
| 0,_,_,_,_,_,_,_,_,_,_,_ => false
| fuel+1,n,top,a,b,w,u,v,t,dev,peak,tag =>
  if skipped l rgt dev n tag then true
  else
  if dev == 0 && 80 + m ≤ n then true
  else if 81 ≤ dev && 2*dev ≤ n+1 then false
  else
  let k := n*K
  let a1 := u + (1 <<< (2*k)) - H*w
  let a2 := v + (1 <<< (2*k)) - H*w
  let prod := a1*a2
  let size := if n == 1 then S*S else boundN prod (k-K)
  let xx := if n == 1 then S*S*(2*lam-2*Q*b) + B/2 else digit (prod*t) (2*k-2*K)
  let yy := digit (a1*a1*t) (2*k-K)
  let eps := if 81 ≤ n+1 && (dev == 0 || 81 ≤ dev) then 2^24*(peak+2) else 0
  let e := (2*peak+eps) * size*n
  let h := b*lam
  let guess := (h <<< 34)+yy
  let up := (guess+xx+e+D-B-(a <<< 82)) >>> 82
  let low := (guess+D-1-xx-e-(a <<< 82)) >>> 82
  let last := if n+1 < m then 0 else if n+1 == m then 1
              else (top >>> ((n+1-m)*32)) &&& (2^32-1)
  let half := if n%2 == 1 then 2*((top >>> ((n+1)*16)) &&& (2^32-1))-1 else 0
  let lo := max last (max low half)
  let hi := if n+1 < m then min 1 up else up
  let f := fun i =>
    let x := lo+i
    let y := h + 8*Q - ((a+x) <<< 48)
    let U := xx - B/2
    let r := min (2*S) (((((D*(a+x) + B/2 + U - guess) <<< 17)+U/2)) / U)
    let ma := w*B+1
    let ul := u + (H <<< k)
    let vr := v*B + H
    let uu := fixp ul vr ma r
    let vv := fixp vr ul ma r
    let tt := B*t + ((B*B+y-B-8*Q) <<< (2*k)) + y - 8*Q
    let d := if dev == 0 && x != (if (n+1)%m == 0 then 1 else 0) then n+1 else dev
    h+8*Q ≥ (a+x)*Q && y ≤ 16*Q && x < 2^32 &&
    probe lam m l rgt fuel (n+1) (top+(x <<< ((n+1)*32))) b x ma uu vv tt d (max peak x) (tagNext d (n+1) x tag)
  (hi-lo ≤ 11 && upto f (hi-lo))

def runM (lam m l r a : Nat) : Bool :=
 probe lam m l r 230 1 (2 + (a <<< 32)) 2 a 1 (S+H) (S+H) (B*B+2*lam-2*Q*a) (if 2 ≤ a then 1 else 0) 2 (tagNext 1 1 a 0)
def part (lam m l r : Nat) : Bool :=
 if m == 1 then runM lam m l r 1 && runM lam m l r 2
 else runM lam m l r 0

end SInter

namespace SInter

def Complete (lam m l r : Nat) : Prop :=
  ∀ code : Nat, l ≤ code → code < r →
    ∃ a b, a ≤ code ∧ code < b ∧ part lam m a b = true

theorem leaf {lam m l r : Nat} (h : part lam m l r = true) : Complete lam m l r :=
  fun _ hl hr => ⟨l,r,hl,hr,h⟩

theorem join {lam m l b r : Nat} (h : Complete lam m l b) (g : Complete lam m b r) :
    Complete lam m l r := by
  intro code hl hr
  by_cases le : b ≤ code
  · exact g _ le hr
  · exact h _ hl (Nat.lt_of_not_ge le)

end SInter

-- Second search. The parameter r supplies hints for the test vectors.
namespace SInter

def horizon (lam : Nat) := bif Nat.beq lam 580764135829005 then 27 else 22

theorem span_hor (lam : Nat) : 22 ≤ horizon lam ∧ horizon lam ≤ 27 := by
  unfold horizon
  cases Nat.beq lam 580764135829005 <;> decide

def block (l : Nat) := (1 <<< (l*K))-1

def repeat1 (l : Nat) := block l / (B-1)

def flipHalf (j x : Nat) :=
  let mask := block 64 / ((1 <<< (j*K))+1)
  ((x &&& mask) <<< (j*K)) ||| ((x >>> (j*K)) &&& mask)

def reflect64 (x : Nat) :=
  flipHalf 32 (flipHalf 16 (flipHalf 8 (flipHalf 4 (flipHalf 2 (flipHalf 1 x)))))

def revD (l x : Nat) := (reflect64 x >>> ((64-l)*K)) &&& block l

def clean (l x : Nat) :=
  ((((x >>> K) &&& ((2*H-1)*repeat1 (l-1))) <<< K) + (S+H))

def unc (l x : Nat) := x + (1 <<< (2*(l*K))) - H*repeat1 l

def smooth (l r a x : Nat) (plus : Bool) :=
  let C := 2^56
  let k := l*K
  let w := repeat1 l
  let V := revD l x
  let z := ((a*unc l V + (1 <<< (k-K-1))) >>> (k-K)) + C*repeat1 (l+1)
  let z0 := z &&& (B-1)
  let zl := (z >>> k) &&& (B-1)
  let af := r &&& block l
  let ar := revD (l+1) r &&& block l
  let rl := ar &&& (B-1)
  let deltaL := C+zl+((rl*C) >>> 48)-((rl*z0) >>> 48)
  let lhs := af*z0 + ar*deltaL + Q*C*w
  let rhs := af*C + ar*(2*C) + Q*(z &&& block l)
  let base := 2*Q*x + 6*S*af + (6*Q*H+4*Q+2^110)*w
  let res := if plus then base + 3*lhs - 3*rhs else base + 3*rhs - 3*lhs
  clean l (res >>> 51)

def tryVec (l r a x : Nat) (plus : Bool) :=
  smooth l r a (smooth l r a (clean l x) plus) plus

def side (l n lam peak t x : Nat) (plus : Bool) :=
  let p := unc l x
  let q := unc l (revD l x)
  let size := boundN (p*q) ((l-1)*K)
  let adj := digit (p*q) (l*K)
  let h := if n == 0 then B/2 else digit (p*p*t) (n*K)
  let u := 2*lam*size + 4*Q*(B/2) + (peak+2)*l*size
  let v := 4*Q*adj
  if plus then (u+h,v+B/2) else (u+B/2,v+h)

def mix (l x y d : Nat) (plus : Bool) :=
  let w := repeat1 l
  let w' := repeat1 (l+1)
  let u := d*x
  let v := (2*S-d)*y
  let core := u + v + ((2*S*H) <<< (l*K)) + (S+2^46)*w'
  let a := B*(u+(2*S-d)*H*w)
  let b := B*(v+d*H*w)
  (if plus then core+a-b else core+b-a) >>> 18

def ntag (n : Nat) := 2*(63-n)

def newTag (n tag x : Nat) :=
  if n < 63 then tag+((x%4) <<< ntag (n+1)) else tag

def offPart (n tag lo hi : Nat) : Bool :=
  tag ≥ hi || lo ≥ tag+(1 <<< ntag n)

def tailStep (n t y : Nat) := t + ((B*B+y-B-8*Q) <<< (n*K))

def search (lam r lo hi : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
| 0 => fun _ _ _ _ _ _ _ _ _ _ => false
| fuel+1 => fun n tag gap a b peak t ar x y =>
  if offPart n tag lo hi then true else
  let l := (n+horizon lam)/2
  let p := tryVec l r ar x true
  let q := tryVec l r ar y false
  let h := b*lam
  let c := h <<< 34
  let (rp,rm) := side l n lam peak t p true
  let (sp,sm) := side l n lam peak t q false
  let low := (c+sm+D-1-sp-(a <<< 82)) >>> 82
  let high := (c+rp+D-rm-(a <<< 82)) >>> 82
  let lowerB := (h+Q-1-5*Q-(a <<< 48)) >>> 48
  let upperB := (h+6*Q-(a <<< 48)) >>> 48
  let left := max (if n == 0 || gap == horizon lam - 1 then 1 else 0) (max low lowerB)
  let right := min high upperB
  let den := rp+sp-rm-sm
  let f := fun i =>
    let z := left+i
    let g := h+8*Q-((a+z) <<< 48)
    let d := min (2*S) (((sp+D*(z+a)-sm-c)*(2*S)+den/2)/den)
    z < 2^32 &&
      search lam r lo hi fuel (n+1) (newTag n tag z) (if z == 0 then gap+1 else 0)
        b z (max peak z) (tailStep n t g) (ar*B+z) (mix l p q d true) (mix l p q d false)
  (right-left ≤ 11 && upto f (right-left))

def far (lam r lo hi : Nat) :=
  let x := (r+(H*2^31+2^30)*repeat1 (horizon lam/2)) >>> 31
  search lam r lo hi (3*horizon lam+1) 0 0 0 0 0 0 B 0 x x

def Checked (lam r l h : Nat) : Prop :=
  ∀ c : Nat, l ≤ c → c < h → ∃ a b, a ≤ c ∧ c < b ∧ far lam r a b = true

theorem bud {lam r l h : Nat} (s : far lam r l h = true) : Checked lam r l h :=
  fun _ hl hr => ⟨l,h,hl,hr,s⟩

theorem link {lam r l z h : Nat} (a : Checked lam r l z) (b : Checked lam r z h) :
    Checked lam r l h := by
  intro c hl hr
  by_cases hz : z ≤ c
  · exact b _ hz hr
  · exact a _ hl (Nat.lt_of_not_ge hz)

end SInter

-- Packed initial hints. Their accuracy is irrelevant to soundness.
namespace SInter
def rho44 : Nat := 0x92797c400000000000000000000002f0fef300000000000000000000000f1effb400000000000000000000004dbc04a000000000000000000000018f9df2c0000000000000000000000806598500000000000000000000002940fe7c0000000000000000000000d413ec800000000000000000000004423fbe800000000000000000000015e4bf9c0000000000000000000000708cdf60000000000000000000000242991ee0000000000000000000000b9e749200000000000000000000003bbb12000000000000000000000001331048b800000000000000000000062a8d3570000000000000000000001fb3034b0000000000000000000000a2f5a1a9000000000000000000000345bddcec0000000000000000000010d2a8d76000000000000000000000567ba9448000000000000000000001bc977f640000000000000000000008ed8e5624000000000000000000002de5942ba000000000000000000000ebf23231c000000000000000000004bcf3694800000000000000000000185b889b50000000000000000000007d379c5ae00000000000000000000283b760e9400000000000000000000ced36fa5400000000000000000000427400178800000000000000000001559f3c4fd000000000000000000006dc35968780000000000000000000234450ad8d00000000000000000000b54cbb9d8400000000000000000003a4066cbda000000000000000000012b759ffaa0000000000000000000060375d466300000000000000000001eea0d6463000000000000000000009eec88bde60000000000000000000330feeb69080000000000000000001068025c53c0000000000000000000545764c3fc00000000000000000001b194f7251e00000000000000000008b4f4d5da000000000000000000002cc29c973080000000000000000000e61a64b03a000000000000000000049ee9cb18e200000000000000000017c11dd81e780000000000000000007a1dc8bda52000000000000000000273c67a2f8fc000000000000000000c9b43e4dd5600000000000000000040ceb6e2f7ac0000000000000000014d297d7893b0000000000000000006b0b7ee48850000000000000000002264bccf3b39000000000000000000b0cf5da696e80000000000000000038cf1c32db64000000000000000001240b2c444558000000000000000005dd56461c50c000000000000000001e26117fe8b70000000000000000009afd053dd8af0000000000000000031cc37f20954000000000000000001000000000000
end SInter

namespace SInter
def rho40 : Nat := 0x66eb5b400000000000000000000002140f4200000000000000000000000abe93340000000000000000000000378b93f000000000000000000000011f2697800000000000000000000005cc79d700000000000000000000001dfa41f000000000000000000000009af96a300000000000000000000003212aa58000000000000000000000102dc544000000000000000000000053a39b340000000000000000000001b06309a00000000000000000000008bb4ca640000000000000000000002d23c54a0000000000000000000000e95b930c0000000000000000000004b662299000000000000000000000185c9c2240000000000000000000007df13e7500000000000000000000028b14bdb0000000000000000000000d25e084f00000000000000000000043f87d34c0000000000000000000015f62ddf20000000000000000000007188d64c80000000000000000000024aefc043000000000000000000000bda455818000000000000000000003d46317360000000000000000000013cc483cdc0000000000000000000066595eab2000000000000000000002111c8e85800000000000000000000aaf55a56800000000000000000000373cca26d8000000000000000000011d8f48129000000000000000000005c4402e10400000000000000000001dcfbc5dd4000000000000000000009a1d974ad0000000000000000000031cba3a77e00000000000000000001016d25b8fc0000000000000000000532cf7d55700000000000000000001adfdb78c6800000000000000000008aee9fb1a200000000000000000002ce3bdf6dac0000000000000000000e810913c1e00000000000000000004afb2f69bf0000000000000000000183a0dcab6c00000000000000000007d3e99befd4000000000000000000287793676e70000000000000000000d133a2dc9ac0000000000000000004398136b2af00000000000000000015d70712339400000000000000000070e7cb2ccb4000000000000000000247af3571944000000000000000000bc9755f1caf0000000000000000003cef47500df40000000000000000013b0331d49bc00000000000000000065c8313d69300000000000000000020e2e095962f000000000000000000aa02db36b0b80000000000000000036ee7018dd500000000000000000011bfa3a74ddb0000000000000000005bc122fcec5e000000000000000001da5731a616d4000000000000000009942fc33cb7600000000000000000318501b80917800000000000000001000000000000
end SInter

namespace SInter
def rho46 : Nat := 0x64878f80000000000000000000000207e61900000000000000000000000a80b5d000000000000000000000003650f110000000000000000000000118e6d6000000000000000000000005acb64a00000000000000000000001d58d994000000000000000000000097c579f0000000000000000000000310e6c000000000000000000000000fdb32bb000000000000000000000052008f9c0000000000000000000001a8153060000000000000000000000891300b80000000000000000000002c4e4bb40000000000000000000000e521d9680000000000000000000004a0fb1a400000000000000000000017f0401fc0000000000000000000007bcce0bf0000000000000000000002803efa98000000000000000000000cef191e700000000000000000000042e3af42000000000000000000000159ece58f0000000000000000000006fcfd1a4c000000000000000000002423f064a000000000000000000000bae75ac8c000000000000000000003c697846f000000000000000000001386d44b880000000000000000000064fbf5bd80000000000000000000020a401211400000000000000000000a8cdefc0e00000000000000000000368fd51a74000000000000000000011a2c1521d000000000000000000005b3485543000000000000000000001d7ad4714d0000000000000000000098753501f00000000000000000000314738f56c00000000000000000000fed8ebcba40000000000000000000525f822c3800000000000000000001aa00384324000000000000000000089b1b7607000000000000000000002c81988dfe40000000000000000000e62b274e3700000000000000000004a65726a4bc000000000000000000180bf7d04af00000000000000000007c5c38d4b80000000000000000000283244c2ec50000000000000000000cfe12ecbce40000000000000000004331222ddf200000000000000000015b7d6e862a40000000000000000007051482c321000000000000000000244dc8e49d80000000000000000000bbbfc3948b20000000000000000003caf6b35a07400000000000000000139d7044347f0000000000000000006570e2d47b6c0000000000000000020c9cc41edc4000000000000000000a99163acc9200000000000000000036cf01f91c070000000000000000011b72cccabdc4000000000000000005b9e1fc5e609000000000000000001d9cf6a7da9a4000000000000000009925bb935c0700000000000000000318047b02db5800000000000000001000000000000
end SInter

open Finset Polynomial
open OMA.S_three_small_salem_numbers_is_there_an_integral_interlacer_af_p_0126
namespace SInter
noncomputable section

-- From a strict interlacer to a discrete measure.
def tr (t : ℝ) := t + t⁻¹

structure Mass (t : ℝ) where
  s : Finset ℝ
  w : ℝ → ℝ
  inside : ∀ x ∈ s, x ≠ tr t → x ∈ Set.Icc (-2) 2
  key : tr t ∈ s
  gain : 0 < w (tr t)
  pos : ∀ x ∈ s, 0 ≤ w x
  one : ∑ x ∈ s, w x = 1
  intMom : ∀ f : ℤ[X], ∃ z : ℤ, ∑ x ∈ s, w x * aeval x f = (z : ℝ)

abbrev overR (p : ℤ[X]) := p.map (algebraMap ℤ ℝ)

lemma ofInterlacer {t : ℝ} {p h : ℤ[X]} (hp : p.Monic) (sp : (overR p).Splits)
    (root : aeval (tr t) p = 0)
    (bound : ∀ x : ℝ, aeval x p = 0 → x ≠ tr t → x ∈ Set.Icc (-2) 2)
    (good : IsStrictInterlacer p h) : Nonempty (Mass t) := by
  obtain ⟨hh, hn, hs⟩ := good
  let q := overR p
  have qm : q.Monic := hp.map _
  let s := q.roots.toFinset
  have root_iff (x : ℝ) : x ∈ s ↔ aeval x p = 0 := by
    rw [← eval_map_algebraMap]
    exact Multiset.mem_toFinset.trans (mem_roots qm.ne_zero)
  have simple : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    by_cases hx : x ∈ s
    · have hx' := hs x ((root_iff x).mp hx)
      have dx : ¬(derivative q).IsRoot x := by
        change eval x (derivative (p.map (algebraMap ℤ ℝ))) ≠ 0
        rw [derivative_map, eval_map_algebraMap]
        exact right_ne_zero_of_mul (ne_of_gt hx')
      have b := rootMultiplicity_sub_one_le_derivative_rootMultiplicity q x
      rw [rootMultiplicity_eq_zero dx] at b
      rw [count_roots]
      omega
    · have hx' : x ∉ q.roots := fun a ↦ hx (Multiset.mem_toFinset.mpr a)
      simp [Multiset.count_eq_zero.mpr hx']
  have size : s.card = p.natDegree := by
    exact (Multiset.toFinset_card_of_nodup simple).trans
      (sp.natDegree_eq_card_roots.symm.trans (hp.natDegree_map _))
  have dx (x) (hx : x ∈ s) :
      aeval x (derivative p) = ∏ y ∈ s.erase x, (x - y) := by
    have hv : s.val = q.roots := by
      rw [show s = q.roots.toFinset from rfl, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr simple]
    rw [← eval_map_algebraMap, ← derivative_map]
    change eval x (derivative q) = _
    rw [sp.eval_root_derivative qm (Multiset.mem_toFinset.mp hx), Finset.prod,
      Finset.erase_val, hv]
  let w : ℝ → ℝ := fun x => aeval x h / aeval x (derivative p)
  have pos (x) (hx : x ∈ s) : 0 < w x := by
    have prodPos := hs x ((root_iff x).mp hx)
    exact div_pos_iff.mpr (mul_pos_iff.mp prodPos)
  have moments (f : ℤ[X]) :
      ∑ x ∈ s, w x * aeval x f = (((h * f) %ₘ p).coeff (s.card - 1) : ℝ) := by
    have hdeg : (overR ((h * f) %ₘ p)).degree < (s.card : WithBot ℕ) := by
      rw [size, ← degree_eq_natDegree hp.ne_zero, ← hp.degree_map (algebraMap ℤ ℝ),
        overR, map_modByMonic _ hp]
      exact degree_modByMonic_lt _ qm
    have a := Lagrange.coeff_eq_sum (Set.injOn_id (↑s : Set ℝ)) hdeg
    rw [overR, coeff_map] at a
    rw [show ((((h * f) %ₘ p).coeff (s.card - 1) : ℤ) : ℝ) =
          algebraMap ℤ ℝ (((h * f) %ₘ p).coeff (s.card - 1)) by simp, a]
    apply sum_congr rfl
    intro x hx
    simp only [id_eq, eval_map_algebraMap, aeval_modByMonic_eq_self_of_root ((root_iff x).mp hx),
      map_mul, w, dx x hx]
    ring
  have key := (root_iff _).mpr root
  refine ⟨⟨s, w, fun x hx => bound x ((root_iff x).mp hx), key, pos _ key,
    fun x hx => (pos x hx).le, ?_, fun f => ⟨_, moments f⟩⟩⟩
  have ho := moments 1
  have less : h.degree < p.degree := by
    rw [degree_eq_natDegree hh.ne_zero, degree_eq_natDegree hp.ne_zero]
    exact_mod_cast (by omega : h.natDegree < p.natDegree)
  simpa [size, ← hn, (modByMonic_eq_self_iff hp).mpr less, hh.coeff_natDegree] using ho

-- Increasing the exceptional weight while keeping integral expectations.
namespace Mass

variable {t : ℝ}

def E (u : Mass t) (f : ℤ[X]) := ∑ x ∈ u.s, u.w x * aeval x f

@[simp] lemma E_add (u : Mass t) (f g : ℤ[X]) :
    u.E (f + g) = u.E f + u.E g := by
  simp [E, mul_add, sum_add_distrib]

@[simp] lemma E_sub (u : Mass t) (f g : ℤ[X]) :
    u.E (f - g) = u.E f - u.E g := by
  simp [E, mul_sub, sum_sub_distrib]

@[simp] lemma E_one (u : Mass t) : u.E 1 = 1 := by
  simp [E, u.one]

@[simp] lemma E_ofNat (u : Mass t) (n : ℕ) [n.AtLeastTwo] :
    u.E (ofNat(n) : ℤ[X]) = ofNat(n) := by
  simp [E, map_ofNat, ← sum_mul, u.one]

lemma le_one (u : Mass t) : u.w (tr t) ≤ 1 := by
  exact (single_le_sum u.pos u.key).trans_eq u.one

def Best (u : Mass t) : Prop :=
  ∀ f : ℤ[X], (∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ aeval x f) →
    (101 : ℝ) / 100 ≤ aeval (tr t) f → 2 ≤ u.E f

lemma grow (u : Mass t) (hu : ¬u.Best) :
    ∃ v : Mass t, u.w (tr t) * (101/100) ≤ v.w (tr t) := by
  unfold Best at hu
  push Not at hu
  obtain ⟨f, hf, hgain, hsmall⟩ := hu
  let w : ℝ → ℝ := fun x => u.w x * aeval x f
  have wt : 0 < w (tr t) := mul_pos u.gain (by linarith)
  have ww (x) (hx : x ∈ u.s) : 0 ≤ w x := by
    by_cases top : x = tr t
    · rw [top]
      exact wt.le
    · exact mul_nonneg (u.pos x hx) (hf _ (u.inside x hx top))
  have one : ∑ x ∈ u.s, w x = 1 := by
    have pos : 0 < u.E f := sum_pos' ww ⟨_, u.key, wt⟩
    obtain ⟨z,hz⟩ := u.intMom f
    change u.E f = (z : ℝ) at hz
    rw [hz] at pos hsmall
    have h1 : 0 < z := by exact_mod_cast pos
    have h2 : z < 2 := by exact_mod_cast hsmall
    change u.E f = 1
    rw [hz, show z = 1 by omega]
    norm_num
  have ints (g : ℤ[X]) : ∃ z : ℤ, ∑ x ∈ u.s, w x * aeval x g = (z : ℝ) := by
    simpa [w, mul_assoc] using u.intMom (f * g)
  exact ⟨⟨u.s, w, u.inside, u.key, wt, ww, one, ints⟩,
    mul_le_mul_of_nonneg_left hgain u.gain.le⟩

lemma best (u : Mass t) : ∃ v : Mass t, v.Best := by
  by_contra! none
  have seq (n : ℕ) : ∃ v : Mass t, u.w (tr t) * (1+n/100 : ℝ) ≤ v.w (tr t) := by
    induction n with
    | zero => exact ⟨u, by simp⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨z,hz⟩ := v.grow (none v)
      refine ⟨z, le_trans ?_ hz⟩
      rw [Nat.cast_succ]
      have := mul_nonneg u.gain.le (Nat.cast_nonneg (α := ℝ) n)
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (100/(u.w (tr t)))
  obtain ⟨v,hv⟩ := seq n
  rw [div_lt_iff₀ u.gain] at hn
  linarith [v.le_one, u.gain]

end Mass

-- Uniqueness of the monic trace polynomial.
def P (j : ℕ) : ℤ[X] := Chebyshev.C ℤ j

@[simp] lemma P_zero : P 0 = 2 := by simp [P]
@[simp] lemma P_one : P 1 = X := by simp [P]
lemma P_step (n : ℕ) : P (n+2) = X * P (n+1) - P n := by
  simp only [P, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.C_add_two]

lemma P_mul (i j : ℕ) : P i * P j = P (i+j) + P ((i:ℤ)-j).natAbs := by
  simp only [P, Nat.cast_add, Chebyshev.C_natAbs, Chebyshev.C_mul_C]

lemma P_deg (n : ℕ) : (P n).natDegree = n ∧ (1 ≤ n → (P n).Monic) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [monic_X]
  | more n ih h =>
    rw [P_step]
    have pm := monic_X.mul (h.2 (by omega))
    have dl : (P n).natDegree < (X * P (n+1)).natDegree := by
      rw [ih.1, natDegree_X_mul (h.2 (by omega)).ne_zero, h.1]
      omega
    exact ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt dl,
        natDegree_X_mul (h.2 (by omega)).ne_zero, h.1],
      fun _ => pm.sub_of_left (degree_lt_degree dl)⟩

lemma P_laurent {K : Type} [Field K] [Algebra ℤ K] {z : K} (hz : z ≠ 0) (n : ℕ) :
    aeval (z + z⁻¹) (P n) = z^n + (z^n)⁻¹ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [map_ofNat, one_add_one_eq_two]
  | one => simp
  | more n ih h =>
    rw [P_step, map_sub, map_mul, aeval_X, ih, h, pow_succ, pow_succ]
    field_simp
    ring

lemma P_cos (θ : ℝ) (n : ℕ) : aeval (2 * Real.cos θ) (P n) = 2 * Real.cos (n*θ) := by
  simp [P, Chebyshev.aeval_C, Chebyshev.C_two_mul_real_cos]

lemma circle {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) : ∃ θ, x = 2 * Real.cos θ := by
  refine ⟨Real.arccos (x/2), ?_⟩
  obtain ⟨ha, hb⟩ := hx
  rw [Real.cos_arccos (by linarith) (by linarith)]
  ring

lemma P_bounds {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (n : ℕ) :
    aeval x (P n) ∈ Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨θ,rfl⟩ := circle hx
  rw [P_cos]
  exact ⟨by linarith [Real.neg_one_le_cos (n*θ)], by linarith [Real.cos_le_one (n*θ)]⟩

lemma ontoLaurent (x : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ x = z + z⁻¹ := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (x^2 - 4) (show 0 < (2 : ℕ) by decide)
  let z := (x+d)/2
  have eq : z * (x-z) = 1 := by
    unfold z
    linear_combination -hd/4
  have nz : z ≠ 0 := left_ne_zero_of_mul (eq ▸ one_ne_zero)
  refine ⟨z,nz,?_⟩
  field_simp
  linear_combination eq

lemma psiFactor {j : ℕ} (hj : 1 ≤ j) :
    (Psi j).Monic ∧ Psi j ∣ P j - 2 := by
  have pm : (P j - 2).Monic := by
    apply ((P_deg j).2 hj).sub_of_left
    apply degree_lt_degree
    simp [(P_deg j).1]
    omega
  have hr : aeval (2 * Real.cos (2 * Real.pi / j)) (P j - 2) = (0:ℝ) := by
    have hz : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    rw [map_sub, P_cos, show (j:ℝ)*(2*Real.pi/j) = 2*Real.pi by field_simp,
      Real.cos_two_pi]
    norm_num [map_ofNat]
  have hI : IsIntegral ℤ (2 * Real.cos (2 * Real.pi / j)) := ⟨_,pm,hr⟩
  exact ⟨minpoly.monic hI, minpoly.isIntegrallyClosed_dvd hI hr⟩

-- Reality and location of the cyclotomic roots, including the endpoints.
def GoodRoot (t : ℝ) (p : ℤ[X]) : Prop :=
  p.Monic ∧ (overR p).Splits ∧ aeval (tr t) p = 0 ∧
    (∀ x : ℝ, aeval x p = 0 → x ≠ tr t → x ∈ Set.Icc (-2) 2)

lemma psi_comp {j : ℕ} (hj : 1 ≤ j) {x : ℂ} (hx : aeval x (Psi j) = 0) :
    ∃ y ∈ Set.Icc (-2 : ℝ) 2, (y : ℂ) = x := by
  obtain ⟨d,hd⟩ := (psiFactor hj).2
  have hp : aeval x (P j) = 2 := by
    have hz := congrArg (aeval x) hd
    rw [map_mul, hx, zero_mul, map_sub, map_ofNat] at hz
    exact sub_eq_zero.mp hz
  obtain ⟨z,hz,rfl⟩ := ontoLaurent x
  rw [P_laurent hz] at hp
  have h1 : z ^ j = 1 := by
    have hh : (z ^ j - 1)^2 = 0 := by
      have : z ^ j ≠ 0 := pow_ne_zero _ hz
      field_simp at hp
      linear_combination hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have hn := Complex.norm_eq_one_of_pow_eq_one h1 (by omega)
  have e := Complex.abs_re_le_norm z
  rw [hn, abs_le] at e
  exact ⟨2 * z.re, ⟨by linarith [e.1], by linarith [e.2]⟩,
    by rw [Complex.inv_eq_conj hn, Complex.add_conj]⟩

lemma liftEval (x : ℝ) (p : ℤ[X]) : ((aeval x p : ℝ) : ℂ) = aeval (x : ℂ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Complex.ofReal_add, hp, hq, map_add]
  | monomial n a => simp [aeval_monomial]

lemma psi_split {j : ℕ} (hj : 1 ≤ j) : (overR (Psi j)).Splits := by
  apply Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro a ha
  have e := isRoot_of_mem_roots ha
  rw [IsRoot.def, overR, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℝ ℂ,
    eval_map_algebraMap] at e
  obtain ⟨y, _, rfl⟩ := psi_comp hj e
  exact ⟨y,rfl⟩

lemma good_mul {t : ℝ} {p : ℤ[X]} (h : GoodRoot t p) {j : ℕ} (hj : 1 ≤ j) :
    GoodRoot t (p * Psi j) := by
  obtain ⟨hm, hs, hr,hb⟩ := h
  refine ⟨hm.mul (psiFactor hj).1, ?_, by rw [map_mul, hr, zero_mul], ?_⟩
  · rw [overR, Polynomial.map_mul]
    exact hs.mul (psi_split hj)
  · intro x hx hne
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h|h
    · exact hb x h hne
    have ee : aeval (x:ℂ) (Psi j) = 0 := by rw [← liftEval, h, Complex.ofReal_zero]
    obtain ⟨y, hy, he⟩ := psi_comp hj ee
    exact (Complex.ofReal_injective he) ▸ hy

lemma good_prod {t : ℝ} {p : ℤ[X]} (h : GoodRoot t p) {J : Finset ℕ} (hj : ∀ j ∈ J, 1 ≤ j) :
    GoodRoot t (p * ∏ j ∈ J, Psi j) := by
  induction J using Finset.induction_on with
  | empty => simpa using h
  | @insert j J hjJ ih =>
    rw [prod_insert hjJ, mul_comm (Psi j), ← mul_assoc]
    exact good_mul (ih (fun i hi => hj i (mem_insert_of_mem hi))) (hj j (mem_insert_self _ _))

lemma best_of_good {t : ℝ} {p : ℤ[X]} (h : GoodRoot t p) {J : Finset ℕ} (hj : ∀ j ∈ J, 1 ≤ j)
    {q : ℤ[X]} (hq : IsStrictInterlacer (p * ∏ j ∈ J, Psi j) q) : ∃ u : Mass t, u.Best := by
  obtain ⟨hm, hs, hr, hb⟩ := good_prod h hj
  obtain ⟨u⟩ := ofInterlacer hm hs hr hb hq
  exact u.best

-- Explicit traces and rational isolating intervals for the three inputs.
def mon : List ℤ → ℤ[X]
  | [] => 1
  | i::l => X * mon l + C i

lemma mon_spec (a : List ℤ) : (mon a).Monic ∧ (mon a).natDegree = a.length := by
  induction a with
  | nil => simp [mon, monic_one]
  | cons i l ih =>
    have h : (C i).natDegree < (X * mon l).natDegree := by
      rw [natDegree_C, natDegree_X_mul ih.1.ne_zero]
      omega
    rw [mon, natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_mul ih.1.ne_zero, ih.2]
    exact ⟨(monic_X.mul ih.1).add_of_left (degree_lt_degree h), rfl⟩

lemma eq_trace {M q r : ℤ[X]} {n : ℕ} (h : IsTrace M q n) (h' : IsTrace M r n) : q = r := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
  apply Polynomial.funext
  intro x
  obtain ⟨z,hz,rfl⟩ := ontoLaurent x
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact mul_left_cancel₀ (pow_ne_zero n hz) ((h z hz).symm.trans (h' z hz))

def c44 : List ℤ := [-1,2,121,191,-1210,-1624,4719,4654,-9438,-6721,11011,5642,-8008,-2925,3740,951,-1122,-189,209,21,-22,-1]
def xs44 : List ℤ := [-1993,-1927,-1864,-1782,-1564,-1431,-1130,-974,-511,-321,-122,81,487,876,1062,1305,1511,1643,1755,1847,1997]
def tau44 : ℤ := 12851991792056121673121923839188965665087

def c40 : List ℤ := [1,-13,-94,130,820,-468,-2639,793,4290,-715,-4004,364,2275,-105,-800,16,170,-1,-20,0]
def xs40 : List ℤ := [-1976,-1910,-1753,-1668,-1545,-1197,-1155,-862,-459,-206,57,467,776,968,1304,1593,1656,1854,1998]
def tau40 : ℤ := 12924186575824265462810312291402378723522

def c46 : List ℤ := [-1,-20,-16,425,204,-2749,-714,8481,1122,-14663,-935,15457,442,-10402,-119,4557,17,-1293,-1,229,0,-23,0]
def xs46 : List ℤ := [-1997,-1937,-1913,-1800,-1672,-1486,-1242,-1023,-674,-566,-201,-56,339,694,727,888,1109,1437,1598,1819,1901,1999]
def tau46 : ℤ := 12929007217801027946308705962438607257211
def scale : ℤ := 10^40

-- Check the three reciprocal polynomial identities.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma identify44 : IsTrace M1 (mon c44) 22 := by
  intro z hz
  norm_num [M1, c44, mon, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, map_neg, aeval_X, aeval_C]
  field_simp
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma identify40 : IsTrace M2 (mon c40) 20 := by
  intro z hz
  norm_num [M2, c40, mon, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, map_neg, aeval_X, aeval_C]
  field_simp
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma identify46 : IsTrace M3 (mon c46) 23 := by
  intro z hz
  norm_num [M3, c46, mon, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, map_neg, aeval_X, aeval_C]
  field_simp
  ring

-- A sign certificate for every root.
def evalZ (x d : ℤ) : List ℤ → ℤ
  | [] => 1
  | y::a => x * evalZ x d a + y * d^(a.length+1)

lemma evalZ_spec {x d : ℤ} (hd : 0 < d) (a : List ℤ) :
    (evalZ x d a : ℝ) = aeval ((x : ℝ) / d) (mon a) * (d:ℝ)^a.length := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  induction a with
  | nil => simp [evalZ,mon]
  | cons i a ih =>
    simp only [evalZ, mon, List.length_cons, map_add, map_mul, Int.cast_add, Int.cast_mul,
      Int.cast_pow, aeval_X, aeval_C, ih]
    simp only [algebraMap_int_eq]
    rw [pow_succ]
    field_simp
    rfl

lemma in_between {l r : ℝ} (hlt : l < r) (p : ℤ[X]) (hs : aeval l p * aeval r p < 0) :
    ∃ x : ℝ, x ∈ Set.Ioo l r ∧ aeval x p = 0 := by
  have c := (Polynomial.continuous_aeval (A := ℝ) p).continuousOn (s := Set.Icc l r)
  rcases mul_neg_iff.mp hs with h|h
  · exact intermediate_value_Ioo' hlt.le c (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h.2,h.1⟩)
  · exact intermediate_value_Ioo hlt.le c (show (0:ℝ) ∈ Set.Ioo _ _ from h)

def seriesOK (a : List ℤ) (k : ℤ) : List ℤ → Bool
  | [] => decide (k ≤ 2000)
  | j::l => decide (k < j ∧ evalZ k 1000 a * evalZ j 1000 a < 0) && seriesOK a j l

lemma interior {a l : List ℤ} {k : ℤ} (h : seriesOK a k l = true) :
    ∃ s : Finset ℝ, s.card = l.length ∧ ∀ x ∈ s,
      aeval x (mon a) = 0 ∧ k / (1000:ℝ) < x ∧ x ≤ 2 := by
  induction l generalizing k with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons j l ih =>
    simp only [seriesOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨s,cs,bs⟩ := ih h.2
    have hlt : (k:ℝ)/1000 < (j:ℝ)/1000 := by exact div_lt_div_of_pos_right (by exact_mod_cast h.1.1) (by norm_num)
    have neg : (evalZ k 1000 a : ℝ) * (evalZ j 1000 a : ℝ) < 0 := by exact_mod_cast h.1.2
    rw [evalZ_spec (by decide), evalZ_spec (by decide), Int.cast_ofNat] at neg
    have hneg : aeval ((k:ℝ)/1000) (mon a) * aeval ((j:ℝ)/1000) (mon a) < 0 := by
      nth_rw 1 [← mul_mul_mul_comm] at neg
      exact neg_of_mul_neg_left neg (by positivity)
    obtain ⟨x,hx,zx⟩ := in_between hlt _ hneg
    have nx : x ∉ s := fun b => not_lt_of_ge hx.2.le (bs x b).2.1
    refine ⟨insert x s, by rw [card_insert_of_notMem nx, cs, List.length_cons], ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · have last : j ≤ 2000 := by
        have aux (m : List ℤ) (u : ℤ) (hh : seriesOK a u m = true) : u ≤ 2000 := by
          induction m generalizing u with
          | nil => simpa [seriesOK] using hh
          | cons v w hv =>
            simp only [seriesOK, Bool.and_eq_true, decide_eq_true_eq] at hh
            exact hh.1.1.le.trans (hv v hh.2)
        exact aux l j h.2
      exact ⟨zx,hx.1, by linarith [hx.2, show (j:ℝ) ≤ 2000 by exact_mod_cast last]⟩
    · exact ⟨(bs y hy).1, hlt.trans (bs y hy).2.1, (bs y hy).2.2⟩

-- Count roots and single out the exceptional one.
def Y (a : List ℤ) (v : ℤ) := evalZ (v^2+scale^2) (v*scale) a

def cut (v : ℤ) : ℝ := v / (scale:ℝ)

lemma valY {v : ℤ} (a : List ℤ) (hv : 0 < v) :
    (Y a v : ℝ) = aeval (tr (cut v)) (mon a) * ((v*scale : ℤ) : ℝ)^a.length := by
  have hs : 0 < scale := by decide
  have eq : (((v^2+scale^2 : ℤ) : ℝ) / ((v*scale : ℤ) : ℝ)) = tr (cut v) := by
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, tr, cut]
    have sp : 0 < (scale:ℝ) := by exact_mod_cast hs
    have vp : 0 < (v:ℝ) := by exact_mod_cast hv
    field_simp
  rw [Y, evalZ_spec (mul_pos hv hs), eq]

lemma tr_large {t : ℝ} (ht : 1 < t) : 2 < tr t := by
  unfold tr
  have ht0 : 0 < t := by linarith
  field_simp
  nlinarith [sq_pos_of_pos (show 0 < t-1 by linarith)]

lemma high_root {a : List ℤ} {v : ℤ} (hv : scale < v)
    (h : Y a v < 0 ∧ 0 < Y a (v+1)) :
    ∃ t ∈ Set.Ioo (cut v) (cut (v+1)), aeval (tr t) (mon a) = 0 ∧ 2 < tr t := by
  have hs : 0 < scale := by decide
  have vp : 0 < v := hs.trans hv
  have sp : 0 < (scale:ℝ) := by exact_mod_cast hs
  have lo : 1 < cut v := by
    rw [cut, lt_div_iff₀ sp, one_mul]
    exact_mod_cast hv
  have lt : cut v < cut (v+1) :=
    div_lt_div_of_pos_right (by exact_mod_cast (show v < v+1 by omega)) sp
  have neg : (Y a v : ℝ) < 0 := by exact_mod_cast h.1
  have pos : 0 < (Y a (v+1) : ℝ) := by exact_mod_cast h.2
  rw [valY a vp] at neg
  rw [valY a (by omega)] at pos
  have n := neg_of_mul_neg_left neg (by positivity)
  have p := pos_of_mul_pos_left pos (by positivity)
  have cont : ContinuousOn tr (Set.Icc (cut v) (cut (v+1))) := by
    refine continuousOn_id.add (continuousOn_id.inv₀ ?_)
    intro t ht
    exact ne_of_gt ((show 0 < cut v by linarith).trans_le ht.1)
  have co := (Polynomial.continuous_aeval (A := ℝ) (mon a)).comp_continuousOn cont
  obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo lt.le co
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨n,p⟩)
  exact ⟨t,ht,hz,tr_large (lo.trans ht.1)⟩

def checkRoot (a grid : List ℤ) (v : ℤ) : Bool :=
  decide (grid.length+1 = a.length ∧ scale < v ∧ Y a v < 0 ∧ 0 < Y a (v+1)) &&
    seriesOK a (-2000) grid

lemma good_if {a grid : List ℤ} {v : ℤ} (ok : checkRoot a grid v = true) :
    ∃ t ∈ Set.Ioo (cut v) (cut (v+1)), GoodRoot t (mon a) := by
  simp only [checkRoot, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hs, hv, signs⟩, hc⟩ := ok
  obtain ⟨t,ht,z,gt⟩ := high_root hv signs
  obtain ⟨s,cs,bs⟩ := interior hc
  obtain ⟨pm,pd⟩ := mon_spec a
  let q := overR (mon a)
  have qd : q.natDegree = a.length := (pm.natDegree_map _).trans pd
  have root (x : ℝ) : x ∈ q.roots.toFinset ↔ aeval x (mon a) = 0 := by
    rw [← eval_map_algebraMap]
    exact Multiset.mem_toFinset.trans (mem_roots (pm.map _).ne_zero)
  have nf : tr t ∉ s := fun h => not_lt_of_ge (bs _ h).2.2 gt
  have sub : insert (tr t) s ⊆ q.roots.toFinset := by
    intro x hx
    rw [root]
    rcases mem_insert.mp hx with rfl | hx
    · exact z
    · exact (bs x hx).1
  have sz : (insert (tr t) s).card = q.natDegree := by
    rw [card_insert_of_notMem nf, cs, hs, qd]
  have eq : insert (tr t) s = q.roots.toFinset :=
    eq_of_subset_of_card_le sub (sz ▸ (q.roots.toFinset_card_le.trans q.card_roots'))
  refine ⟨t, ht, pm, splits_iff_card_roots.mpr (le_antisymm q.card_roots' ?_), z, ?_⟩
  · rw [eq] at sz
    exact sz ▸ q.roots.toFinset_card_le
  · intro x hx ne
    rw [← root, ← eq, mem_insert] at hx
    obtain ⟨_,l,r⟩ := bs x (hx.resolve_left ne)
    norm_num at l
    exact ⟨by linarith,r⟩

set_option maxHeartbeats 5000000 in
lemma verified44 : checkRoot c44 xs44 tau44 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma verified40 : checkRoot c40 xs40 tau40 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma verified46 : checkRoot c46 xs46 tau46 = true := by decide +kernel

-- Chebyshev moments and their addition law.
def Here (t : ℝ) : Prop := 128/100 < t ∧ t < 13/10

lemma fromCut {v : ℤ} (hv : 128*scale < 100*v ∧ 10*(v+1) < 13*scale)
    {t : ℝ} (ht : t ∈ Set.Ioo (cut v) (cut (v+1))) : Here t := by
  have hs : 0 < (scale:ℝ) := by exact_mod_cast (show 0 < scale by decide)
  constructor
  · refine lt_trans ?_ ht.1
    rw [cut, div_lt_div_iff₀ (by norm_num) hs, mul_comm _ (100:ℝ)]
    exact_mod_cast hv.1
  · refine lt_trans ht.2 ?_
    rw [cut, div_lt_div_iff₀ hs (by norm_num), mul_comm _ (10:ℝ)]
    exact_mod_cast hv.2

lemma tr_mono {x y : ℝ} (h : 1 ≤ x) (le : x ≤ y) : tr x ≤ tr y := by
  have hp : 0 < x := by linarith
  have yp := hp.trans_le le
  unfold tr
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ x*y - 1 by nlinarith [mul_le_mul_of_nonneg_left h yp.le])]

lemma tr_four {t : ℝ} (h : Here t) {n : ℕ} (hn : 4 ≤ n) :
    (61 : ℝ)/20 ≤ tr (t^n) := by
  refine le_trans (b := tr ((128/100 : ℝ)^4)) (by norm_num [tr]) (tr_mono (by norm_num) ?_)
  exact (pow_le_pow_left₀ (by norm_num) h.1.le 4).trans
    (pow_le_pow_right₀ (by linarith [h.1]) hn)

namespace Mass

variable {t : ℝ} (u : Mass t)

def A (i : ℕ) := u.E (P i)

@[simp] lemma A0 : u.A 0 = 2 := by simp [A]

lemma nonnegA (ht : Here t) (h : u.Best) (i : ℕ) : 0 ≤ u.A i := by
  have h1 : 1 < t := by linarith [ht.1]
  have aux : 2 ≤ u.E (2 + P i) := by
    apply h
    · intro x hx
      rw [map_add, map_ofNat]
      linarith [(P_bounds hx i).1]
    · rw [map_add, map_ofNat, tr, P_laurent (by linarith : t ≠ 0)]
      have hp : 0 < t^i := pow_pos (by linarith) _
      linarith [inv_pos.mpr hp]
  rw [E_add, E_ofNat] at aux
  unfold A
  linarith

lemma addA (ht : Here t) (h : u.Best) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    u.A i + u.A j - 1 ≤ u.A (i+j) := by
  have aux : 2 ≤ u.E (3 - P i - P j + P (i+j)) := by
    apply h
    · intro x hx
      obtain ⟨θ,rfl⟩ := circle hx
      simp only [map_add, map_sub, map_ofNat, P_cos, Nat.cast_add, add_mul, Real.cos_add]
      have hh := sq_nonneg (Real.cos (i*θ) + Real.cos (j*θ) - 1)
      have hh' := sq_nonneg (Real.sin (i*θ) - Real.sin (j*θ))
      linarith [Real.sin_sq_add_cos_sq (i*θ), Real.sin_sq_add_cos_sq (j*θ)]
    · have ht1 : 1 < t := by linarith [ht.1]
      have ti : t ≤ t^i := by simpa using pow_le_pow_right₀ ht1.le hi
      have tj : t ≤ t^j := by simpa using pow_le_pow_right₀ ht1.le hj
      have ih := inv_lt_one_of_one_lt₀ (ht1.trans_le ti)
      have jh := inv_lt_one_of_one_lt₀ (ht1.trans_le tj)
      simp only [map_add, map_sub, map_ofNat, tr, P_laurent (show t ≠ 0 by linarith),
        pow_add, mul_inv]
      nlinarith [mul_nonneg (show 0 ≤ t^i-1-1/5 by linarith [ht.1])
        (show 0 ≤ t^j-1-1/5 by linarith [ht.1]),
        mul_nonneg (sub_nonneg.mpr ih.le) (sub_nonneg.mpr jh.le), ht.1]
  simp only [E_add, E_sub, E_ofNat] at aux
  unfold A
  linarith

lemma diffA (ht : Here t) (h : u.Best) {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) :
    2 ≤ 4 - 2*u.A i - 2*u.A j + u.A (i+j) + u.A ((i:ℤ)-j).natAbs := by
  have aux : 2 ≤ u.E ((2 - P i) * (2 - P j)) := by
    apply h
    · intro x hx
      simp only [map_mul, map_sub, map_ofNat]
      exact mul_nonneg (sub_nonneg.mpr (P_bounds hx i).2) (sub_nonneg.mpr (P_bounds hx j).2)
    · simp only [map_mul, map_sub, map_ofNat, tr, P_laurent (show t ≠ 0 by linarith [ht.1])]
      have ie := tr_four ht hi
      have je := tr_four ht hj
      unfold tr at ie je
      nlinarith [mul_nonneg (sub_nonneg.mpr ie) (sub_nonneg.mpr je)]
  rw [show (2 - P i)*(2-P j) = (4-(P i+P i)-(P j+P j))+P i*P j by ring, P_mul] at aux
  simp only [E_add, E_sub, E_ofNat] at aux
  unfold A
  linarith

end Mass

-- Control of moments by separating off the exceptional atom.
namespace Mass
variable {t : ℝ} (u : Mass t)

def off (f : ℝ → ℝ) := ∑ x ∈ u.s.erase (tr t), u.w x * f x

lemma splitE (f : ℤ[X]) :
    u.off (fun x => aeval x f) + u.w (tr t) * aeval (tr t) f = u.E f := by
  exact sum_erase_add _ (fun x => u.w x * aeval x f) u.key

lemma off_nonneg (f : ℝ → ℝ) (h : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ f x) :
    0 ≤ u.off f := by
  apply sum_nonneg
  intro x hx
  obtain ⟨hne, hx⟩ := mem_erase.mp hx
  exact mul_nonneg (u.pos x hx) (h x (u.inside x hx hne))

lemma off_bounds (f : ℝ → ℝ) (h : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ f x) :
    (-2) * u.off f ≤ u.off (fun x => x * f x) ∧
    u.off (fun x => x * f x) ≤ 2 * u.off f := by
  unfold off
  rw [mul_sum, mul_sum]
  constructor <;> apply sum_le_sum <;> intro x hx
  · obtain ⟨hn, hs⟩ := mem_erase.mp hx
    have hi := u.inside x hs hn
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi.1 (h x hi)) (u.pos x hs)
  · obtain ⟨hn, hs⟩ := mem_erase.mp hx
    have hi := u.inside x hs hn
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi.2 (h x hi)) (u.pos x hs)

lemma smallA (h : u.Best) (ht : Here t) {n : ℕ} (hn : 1 ≤ n)
    (hw : u.w (tr t) * t^n < 1 / 5) : u.A n = 0 ∨ u.A n = 1 := by
  have tt : 1 < t := by linarith [ht.1]
  have power : 1 < t^n := one_lt_pow₀ tt (by omega)
  have trp := tr_large power
  have tlt : tr t < 3 := by unfold tr; linarith [inv_lt_one_of_one_lt₀ tt, ht.2]
  have inv := inv_lt_one_of_one_lt₀ power
  let f := 2 - P n
  have hg (x) (hx : x ∈ Set.Icc (-2 : ℝ) 2) : 0 ≤ aeval x f := by
    rw [show f = _ from rfl, map_sub, map_ofNat]
    exact sub_nonneg.mpr (P_bounds hx n).2
  let g : ℝ → ℝ := fun x => aeval x f
  have b : aeval (tr t) f = 2 - tr (t^n) := by
    simp only [f, map_sub, map_ofNat, tr, P_laurent (show t ≠ 0 by linarith)]
  have e : u.off g + u.w (tr t) * (2-tr (t^n)) = 2 - u.A n := by
    rw [← b, show g = _ from rfl, splitE]
    simp [f, A]
  have win : 0 < u.w (tr t) * (tr (t^n)-2) := mul_pos u.gain (sub_pos.mpr trp)
  have wout : u.w (tr t) * (tr (t^n)-2) < 1/5 :=
    lt_trans (mul_lt_mul_of_pos_left (by unfold tr; linarith) u.gain) hw
  have offg : 0 ≤ u.off g := u.off_nonneg g hg
  have inc : 0 ≤ u.A n := u.nonnegA ht h n
  have lt : u.A n < 3 := by linarith
  have ne : u.A n ≠ 2 := by
    intro h2
    have pos : 0 < u.off g := by linarith
    have low := mul_lt_mul_of_pos_right (tr_large tt) pos
    have hi := mul_lt_mul_of_pos_right tlt pos
    obtain ⟨lb, ub⟩ := u.off_bounds g hg
    obtain ⟨z,hz⟩ := u.intMom (X*f)
    change u.E (X*f) = (z : ℝ) at hz
    rw [← u.splitE] at hz
    simp only [map_mul, aeval_X] at hz
    change u.off (fun x => x * g x) + u.w (tr t) * (tr t * aeval (tr t) f) = (z : ℝ) at hz
    rw [b] at hz
    have htop : u.off g = -(u.w (tr t) * (2-tr (t^n))) := by linarith
    have het : u.off (fun x => x * g x) - tr t * u.off g = (z : ℝ) := by
      rw [htop]
      linear_combination hz
    have nl : (-1 : ℝ) < (z : ℝ) := by linarith
    have nh : (z : ℝ) < 0 := by linarith
    have : (-1 : ℤ) < z := by exact_mod_cast nl
    have : z < 0 := by exact_mod_cast nh
    omega
  obtain ⟨z,hz⟩ := u.intMom (P n)
  change u.A n = (z : ℝ) at hz
  rw [hz] at inc lt ne ⊢
  norm_cast at inc lt ne ⊢
  omega
end Mass

-- Packed integers in base 2^118. Each digit stores a signed test coefficient with a bias.
def box (k n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range n, a i * (2^k)^i

lemma box_nil (k : ℕ) (a : ℕ → ℕ) : box k 0 a = 0 := by simp [box]

lemma box_end (k n : ℕ) (a : ℕ → ℕ) :
    box k (n+1) a = box k n a + a n * (2^k)^n := by
  exact sum_range_succ _ _

lemma box_cons (k n : ℕ) (a : ℕ → ℕ) :
    box k (n+1) a = a 0 + 2^k * box k n (fun i => a (i+1)) := by
  unfold box
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma box_congr {k n : ℕ} {a b : ℕ → ℕ} (h : ∀ i < n, a i = b i) : box k n a = box k n b := by
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma box_lt {k n : ℕ} {a : ℕ → ℕ} (h : ∀ i < n, a i < 2^k) :
    box k n a < (2^k)^n := by
  induction n generalizing a with
  | zero => simp [box]
  | succ n ih =>
    rw [box_cons, pow_succ']
    have e := ih (a:=fun j => a (j+1)) (fun j hj => h (j+1) (by omega))
    have hh := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt e)
    rw [Nat.mul_succ] at hh
    exact (Nat.add_lt_add_right (h 0 (Nat.succ_pos _)) _).trans_le ((Nat.add_comm ..).le.trans hh)

lemma box_read {k n i : ℕ} {a : ℕ → ℕ} (h : ∀ i < n, a i < 2^k) (hi : i < n) :
    box k n a / 2^(k*i) % 2^k = a i := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    rw [box_cons]
    have b := h 0 (Nat.succ_pos n)
    cases i with
    | zero =>
      rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
    | succ i =>
      rw [Nat.mul_succ, pow_add, mul_comm (2^(k*i)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]
      exact ih (fun j hj => h (j+1) (by omega)) (by omega)

lemma box_bits {k n i : ℕ} {a : ℕ → ℕ} (h : ∀ i < n, a i < 2^k) (hi : i < n) :
    (box k n a >>> (i*k)) &&& (2^k-1) = a i := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, mul_comm i k]
  exact box_read h hi

lemma and_shift (x y k : ℕ) :
    (x &&& y) >>> k = (x >>> k) &&& (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]

lemma of_boxDigits {k n x : ℕ} {a : ℕ → ℕ} (h : x < (2^k)^n)
    (hh : ∀ i < n, x / 2^(k*i) % 2^k = a i) : x = box k n a := by
  induction n generalizing a x with
  | zero => simpa [box] using h
  | succ n ih =>
    rw [box_cons]
    have h0 := hh 0 (Nat.succ_pos _)
    simp only [mul_zero, pow_zero, Nat.div_one] at h0
    rw [← h0]
    have hq : x / 2^k = box k n (fun i => a (i+1)) := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ]
        exact h
      · intro i hi
        rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm, ← Nat.mul_succ]
        exact hh (i+1) (by omega)
    rw [← hq]
    exact (Nat.mod_add_div ..).symm

lemma box_scale (c k n : ℕ) (a : ℕ → ℕ) :
    c * box k n a = box k n (fun i => c * a i) := by
  simp [box, mul_sum, mul_assoc]

lemma box_plus (k n : ℕ) (a b : ℕ → ℕ) :
    box k n a + box k n b = box k n (fun i => a i+b i) := by
  simp [box, add_mul, sum_add_distrib]

lemma read_low (x : ℕ) : ((x >>> 17) % 2^K &&& (2*H-1)) = (x % 2^K)/S % (2*H) := by
  change ((x >>> 17) % 2^K &&& (2^23-1)) = (x % 2^K)/2^17 % 2^23
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (by decide : 2^23 ∣ 2^K)]
  conv => rhs; arg 1; arg 1; arg 2; rw [show 2^K = 2^17 * 2^101 by decide]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 2^23 ∣ 2^101)]

lemma box_low {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, a i < 2^K) :
    ((box K n a >>> 17) &&& ((2*H-1)*box K n (fun _ => 1))) =
      box K n (fun i => a i / S % (2*H)) := by
  rw [box_scale]
  have hm (i : ℕ) (_ : i < n) : (fun _ : ℕ => (2*H-1)*1) i < 2^K := by dsimp; decide
  apply of_boxDigits (Nat.and_le_right.trans_lt (box_lt hm))
  intro i hi
  rw [← Nat.shiftRight_eq_div_pow, and_shift, Nat.and_mod_two_pow]
  have eq := box_read hm hi
  rw [← Nat.shiftRight_eq_div_pow] at eq
  rw [eq, mul_one, ← Nat.shiftRight_add, add_comm, Nat.shiftRight_add, read_low,
      Nat.shiftRight_eq_div_pow, box_read ha hi]

-- The vector update preserves the range and reflected order of the digits.
def numeral (x z y : ℕ) := S*x + y*z + (3*S*H + S/2 - y*H) - S*z
def roll (x z y : ℕ) := numeral x z y / S % (2*H)

lemma digit_size {x z y : ℕ} (hx : x < 2*H) (hz : z < 2*H) (hy : y ≤ 2*S) :
    S*z ≤ S*x + y*z + (3*S*H+S/2-y*H) ∧ numeral x z y < 2^K := by
  have h₁ := Nat.mul_le_mul_right z hy
  have h₂ := Nat.mul_le_mul_right H hy
  have h₃ := mul_le_mul_of_nonneg_left hz.le (Nat.zero_le y)
  have l : S*z + y*H ≤ y*z + 3*S*H := by
    by_cases h : z ≤ H
    · unfold S H at *
      omega
    · have h₄ : y*H ≤ y*z := Nat.mul_le_mul_left _ (le_of_not_ge h)
      unfold S H at *
      omega
  unfold numeral S H K at *
  omega

lemma roll0 {y : ℕ} (hy : y ≤ 2*S) : roll (S+H) H y = S+H := by
  have h : y*H ≤ 3*S*H + S/2 := by unfold S H at *; omega
  unfold roll numeral
  unfold S H at *
  omega

lemma fixp_step {n y : ℕ} {p q : ℕ → ℕ} (hp : ∀ i < n, p i < 2*H)
    (hq : ∀ i < n, q i < 2*H) (hy : y ≤ 2*S) :
    fixp (box K n p) (box K n q) (box K n (fun _ => 1)) y =
      box K n (fun i => roll (p i) (q i) y) := by
  have small (i) (hi : i < n) := digit_size (hp _ hi) (hq _ hi) hy
  have eq : S * box K n p + y * box K n q + (3*S*H + S/2 - y*H) * box K n (fun _ => 1) =
      box K n (fun i => numeral (p i) (q i) y) + S * box K n q := by
    simp only [box_scale, box_plus, mul_one]
    apply box_congr
    intro i hi
    exact (Nat.sub_add_cancel (small i hi).1).symm
  rw [fixp, eq, Nat.add_sub_cancel, box_low (fun i hi => (small i hi).2)]
  rfl

def validP (n u v : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, p 0 = S+H ∧ (∀ i < n, p i < 2*H) ∧
    u = box K n p ∧ v = box K n (fun i => p (n-1-i))

def unitBox (n : ℕ) := box K n (fun _ => 1)

lemma plusUnit (n : ℕ) : unitBox n * B + 1 = unitBox (n+1) := by
  rw [unitBox, unitBox, box_cons, add_comm, mul_comm]
  rfl

lemma startP : validP 1 (S+H) (S+H) := by
  refine ⟨fun _ => S+H,rfl,fun _ _ => ?_,?_,?_⟩
  · exact (by decide : S+H < 2*H)
  · simp [box]
  · simp [box]

lemma nextP {n u v y : ℕ} (hn : 0 < n) (hp : validP n u v) (hy : y ≤ 2*S) :
    validP (n+1)
      (fixp (u + (H <<< (n*K))) (v*B+H) (unitBox (n+1)) y)
      (fixp (v*B+H) (u + (H <<< (n*K))) (unitBox (n+1)) y) := by
  obtain ⟨p,p0,pb,rfl,rfl⟩ := hp
  let l : ℕ → ℕ := fun i => if i < n then p i else H
  let r : ℕ → ℕ := fun i => l (n-i)
  have ll (i) (_hi : i < n+1) : l i < 2*H := by
    unfold l
    split
    · apply pb; assumption
    · decide
  have rr (i) (_hi : i < n+1) : r i < 2*H := ll (n-i) (by omega)
  have ul : box K n p + (H <<< (n*K)) = box K (n+1) l := by
    rw [box_end, Nat.shiftLeft_eq, mul_comm n K, pow_mul]
    have he : box K n l = box K n p := box_congr fun i hi => if_pos hi
    simp [he,l]
  have vr : box K n (fun i => p (n-1-i)) * B + H = box K (n+1) r := by
    rw [box_cons, add_comm, mul_comm]
    have he : r 0 = H := by simp [r,l]
    rw [he]
    congr 2
    apply box_congr
    intro i hi
    simp only [r,l, show n-(i+1) = n-1-i by omega, if_pos (show n-1-i < n by omega)]
  rw [ul, vr, unitBox, fixp_step ll rr hy, fixp_step rr ll hy]
  refine ⟨fun i => roll (l i) (r i) y, ?_, fun i _ => Nat.mod_lt _ (by decide), rfl, ?_⟩
  · simpa [r,l,hn,p0] using roll0 hy
  · apply box_congr
    intro i hi
    have hh : n-(n-i) = i := by omega
    simp [r,hh]

-- Integer alignment and exact digit extraction.
abbrev bb : ℤ := (B : ℤ)

lemma bigB : (4 : ℤ) ≤ bb := by decide
lemma posB : 0 < bb := by decide

def Align (r : ℕ) (v d e : ℤ) : Prop :=
  |d| ≤ e ∧ ∃ z : ℤ, |v - (d + z*bb) * bb^r| * bb ≤ e * bb^r

namespace Align
variable {r : ℕ} {v d e v' d' e' : ℤ}

lemma zero (r : ℕ) (he : 0 ≤ e) : Align r 0 0 e := by
  exact ⟨by simpa, 0, by simpa using mul_nonneg he (pow_nonneg posB.le r)⟩

lemma exact_value (r : ℕ) (h : |d| ≤ e) : Align r (d*bb^r) d e := by
  refine ⟨h,0,?_⟩
  simpa using mul_nonneg ((abs_nonneg _).trans h) (pow_nonneg posB.le r)

lemma add (hv : Align r v d e) (hw : Align r v' d' e') :
    Align r (v+v') (d+d') (e+e') := by
  obtain ⟨hd,z,hz⟩ := hv
  obtain ⟨hd',z',hz'⟩ := hw
  refine ⟨(abs_add_le ..).trans (add_le_add hd hd'),z+z',?_⟩
  rw [show v+v'-(d+d'+(z+z')*bb)*bb^r =
    v-(d+z*bb)*bb^r + (v'-(d'+z'*bb)*bb^r) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) posB.le).trans ?_
  rw [add_mul, add_mul e]
  exact add_le_add hz hz'

lemma mul (hv : Align r v d e) {a u : ℤ} (ha : |a| ≤ u) :
    Align r (a*v) (a*d) (u*e) := by
  obtain ⟨hd,z,hz⟩ := hv
  have he := (abs_nonneg _).trans hd
  refine ⟨?_,a*z,?_⟩
  · rw [abs_mul]
    exact mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  · rw [show a*v-(a*d+a*z*bb)*bb^r = a*(v-(d+z*bb)*bb^r) by ring,
        abs_mul, mul_assoc, mul_assoc]
    exact mul_le_mul ha hz (mul_nonneg (abs_nonneg _) posB.le) ((abs_nonneg _).trans ha)

lemma high (hv : Align r v d e) (z : ℤ) : Align r (v+z*bb^(r+1)) d e := by
  obtain ⟨hd,a,ha⟩ := hv
  refine ⟨hd,a+z,?_⟩
  rw [show v+z*bb^(r+1)-(d+(a+z)*bb)*bb^r = v-(d+a*bb)*bb^r by ring]
  exact ha

lemma congr (hv : Align r v d e) (h : bb^(r+1) ∣ v' - v) : Align r v' d e := by
  obtain ⟨z,hz⟩ := h
  rw [show v' = v + z*bb^(r+1) by linarith]
  exact hv.high z

lemma sum {n : ℕ} {f g : ℕ → ℤ} (hf : ∀ i < n, Align r (f i) (g i) e) :
    Align r (∑ i ∈ range n, f i) (∑ i ∈ range n, g i) (n * e) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul]
    exact zero _ le_rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact (ih fun i hi => hf i (by omega)).add (hf n (by omega))

lemma rounded {x : ℕ} (hv : Align r (x:ℤ) d e) (he : e*2 < bb) (hr : 0 < r) :
    ∃ z : ℤ, (((((x >>> (r*K-1))+1) >>> 1) : ℕ) : ℤ) = d + z*bb := by
  obtain ⟨_,z,h⟩ := hv
  let t := d + z*bb
  let b := (2:ℤ)^(r*K-1)
  have hb : 0 < b := by unfold b; positivity
  have power : bb^r = b*2 := by
    unfold b bb B
    push_cast
    rw [← pow_mul, mul_comm K r, ← pow_succ]
    have hk : 0 < r*K := Nat.mul_pos hr (show 0 < K by decide)
    rw [Nat.sub_add_cancel hk]
  have small : |(x:ℤ)-t*bb^r| < b := by
    apply lt_of_mul_lt_mul_right _ posB.le
    refine h.trans_lt ?_
    rw [power]
    have hh := mul_lt_mul_of_pos_right he hb
    linarith
  rw [power] at small
  obtain ⟨l,u⟩ := abs_lt.mp small
  have lo : t*2-1 ≤ (x:ℤ) / b := (Int.le_ediv_iff_mul_le hb).mpr (by linarith)
  have hi : (x:ℤ) / b < t*2+1 := (Int.ediv_lt_iff_lt_mul hb).mpr (by linarith)
  refine ⟨z,?_⟩
  change _ = t
  simp only [Nat.shiftRight_eq_div_pow, Nat.cast_add, Int.natCast_ediv, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, pow_one]
  change ((x:ℤ)/b+1)/2 = t
  omega

lemma decode {x : ℕ} (hv : Align r (x:ℤ) d e) (he : e*2 < bb) (hr : 0 < r) :
    (digit x (r*K) : ℤ) = d + (B/2 : ℕ) := by
  obtain ⟨z,hz⟩ := hv.rounded he hr
  have hw := abs_le.mp hv.1
  have hh : bb = 2 * ((B/2:ℕ) : ℤ) := by decide
  rw [digit, B, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, Nat.cast_add, hz]
  change (d+z*bb+((B/2:ℕ) : ℤ))%bb = d + ((B/2:ℕ) : ℤ)
  rw [add_right_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega

lemma decodeN {x : ℕ} (hv : Align r (x:ℤ) d e) (he : e*2 < bb) (hr : 0 < r) (hd : 0 ≤ d) :
    (boundN x (r*K) : ℤ) = d := by
  obtain ⟨z,hz⟩ := hv.rounded he hr
  rw [boundN, B, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, hz]
  exact (Int.add_mul_emod_self_right ..).trans (Int.emod_eq_of_lt hd (by linarith [abs_le.mp hv.1]))

end Align

-- Finite sums as powers of the base.
def enc (n : ℕ) (p : ℕ → ℤ) : ℤ := ∑ i ∈ range n, p i * bb^i

def pick (k r n : ℕ) (f : ℕ → ℤ) : ℤ := if k ≤ r ∧ r < k+n then f (r-k) else 0

lemma enc_end (n : ℕ) (f : ℕ → ℤ) :
    enc (n+1) f = enc n f + f n * bb^n := sum_range_succ _ _

lemma encBound {n : ℕ} {f : ℕ → ℤ} {F : ℤ} (hF : 0 ≤ F) (hf : ∀ i < n, |f i| ≤ F) :
    |enc n f| * bb ≤ 2*F*bb^n := by
  induction n with
  | zero => simpa [enc] using hF
  | succ n ih =>
    rw [enc_end]
    refine (mul_le_mul_of_nonneg_right (abs_add_le ..) posB.le).trans ?_
    rw [add_mul, abs_mul, abs_of_nonneg (pow_nonneg posB.le _)]
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf n (by omega))
      (pow_nonneg posB.le n)) posB.le
    have u := mul_le_mul_of_nonneg_left bigB (mul_nonneg hF (pow_nonneg posB.le n))
    rw [pow_succ]
    linarith [ih fun i hi => hf _ (by omega), mul_nonneg hF (pow_nonneg posB.le n)]

lemma encRest {n k r : ℕ} {f : ℕ → ℤ} {F : ℤ} (hk : k+n ≤ r) (hF : 0 ≤ F)
    (hf : ∀ i < n, |f i| ≤ F) : |bb^k * enc n f| * bb ≤ 2*F*bb^r := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg posB.le k), mul_assoc]
  apply (mul_le_mul_of_nonneg_left (encBound hF hf) (pow_nonneg posB.le k)).trans
  rw [show bb^k * (2*F*bb^n) = 2*F*bb^(k+n) by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [bigB]) hk) (by positivity)

lemma encPick {n : ℕ} {f : ℕ → ℤ} {F : ℤ} (k r : ℕ) (hF : 0 ≤ F)
    (hf : ∀ i < n, |f i| ≤ F) : Align r (bb^k * enc n f) (pick k r n f) (2*F) := by
  have ht : 0 ≤ 2*F := by positivity
  induction n with
  | zero =>
    have h : ¬ (k ≤ r ∧ r < k+0) := by omega
    rw [pick, if_neg h]
    simpa [enc] using Align.zero r ht
  | succ n ih =>
    have hf' (i) (hi : i < n) := hf i (by omega)
    rcases lt_trichotomy (k+n) r with hl|he|hg
    · rw [pick, if_neg (by omega)]
      exact ⟨by simpa,0,by simpa using encRest (by omega : k+(n+1) ≤ r) hF hf⟩
    · subst r
      rw [pick, if_pos (by omega), Nat.add_sub_cancel_left, enc_end]
      refine ⟨(hf _ (by omega)).trans (by omega),0,?_⟩
      rw [pow_add, show bb^k * (enc n f + f n * bb^n) - (f n + 0 * bb) * (bb^k * bb^n) =
         bb^k * enc n f by ring, ← pow_add]
      exact encRest le_rfl hF hf'
    · have eq : pick k r (n+1) f = pick k r n f := by
        simp only [pick, show r < k+(n+1) by omega, hg]
      rw [eq,enc_end]
      apply (ih hf').congr
      rw [show bb^k * (enc n f + f n * bb^n) - bb^k * enc n f = f n * bb^(k+n)
        by rw [pow_add]; ring]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hg) _

-- Coefficient extraction from a product of packed sums.
lemma encTwo {n m : ℕ} {p f : ℕ → ℤ} {P F : ℤ} (r : ℕ) (hF : 0 ≤ F)
    (hp : ∀ i < n, |p i| ≤ P) (hf : ∀ i < m, |f i| ≤ F) :
    Align r (enc n p * enc m f) (∑ i ∈ range n, p i * pick i r m f) (n*(P*(2*F))) := by
  rw [enc, sum_mul]
  apply Align.sum
  intro i hi
  rw [mul_assoc]
  exact (encPick i r hF hf).mul (hp _ hi)

lemma encThree {n m l : ℕ} {p q f : ℕ → ℤ} {P R F : ℤ} (r : ℕ) (hF : 0 ≤ F)
    (hp : ∀ i < n, |p i| ≤ P) (hq : ∀ i < m, |q i| ≤ R) (hf : ∀ i < l, |f i| ≤ F) :
    Align r (enc n p * enc m q * enc l f)
     (∑ i ∈ range n, ∑ j ∈ range m, p i*q j * pick (i+j) r l f)
     (n*(m*(P*R*(2*F)))) := by
  rw [enc, sum_mul, sum_mul]
  apply Align.sum
  intro i hi
  rw [enc, mul_sum, sum_mul]
  apply Align.sum
  intro j hj
  rw [show p i * bb^i * (q j * bb^j) * enc l f = p i*q j * (bb^(i+j)*enc l f)
    by rw [pow_add]; ring]
  apply (encPick (i+j) r hF hf).mul
  rw [abs_mul]
  exact mul_le_mul (hp _ hi) (hq _ hj) (abs_nonneg _) ((abs_nonneg _).trans (hp _ hi))

def rad (i j : ℕ) : ℕ := ((i:ℤ)-j).natAbs
def diag (n : ℕ) (b : ℕ → ℤ) (k : ℕ) := b (rad (n-1) k)

def Uq {R : Type} [CommRing R] (n : ℕ) (p b : ℕ → R) :=
  ∑ i ∈ range n, ∑ j ∈ range n, p i * p j * b (rad i j)

def Rq {R : Type} [CommRing R] (n : ℕ) (p b : ℕ → R) :=
  ∑ i ∈ range n, ∑ j ∈ range n, p i * p j * b (rad n (i+j))

def normP {R : Type} [CommRing R] (n : ℕ) (p : ℕ → R) := ∑ i ∈ range n, p i * p i

def revP {R : Type} (n : ℕ) (p : ℕ → R) (i : ℕ) := p (n-1-i)

lemma revBound {p : ℕ → ℤ} {n : ℕ} {P : ℤ} (hp : ∀ i < n, |p i| ≤ P) :
    ∀ i < n, |revP n p i| ≤ P := fun i hi => hp _ (by omega)

lemma diagBound {b : ℕ → ℤ} {n : ℕ} {F : ℤ} (hb : ∀ i < n, |b i| ≤ F) :
    ∀ i < 2*n-1, |diag n b i| ≤ F := by
  intro i hi
  apply hb
  unfold rad
  omega

lemma alignNorm {p : ℕ → ℤ} {n : ℕ} {P : ℤ} (hp : ∀ i < n, |p i| ≤ P) (hP : 0 ≤ P) :
    Align (n-1) (enc n p * enc n (revP n p)) (normP n p) (n*(P*(2*P))) := by
  convert encTwo (n-1) hP hp (revBound hp) using 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [pick, if_pos (by omega), revP, show n-1-(n-1-i) = i by omega]

-- Quadratic forms from the middle coefficients of a triple product.
def masked {R : Type} [Zero R] (n : ℕ) (b : ℕ → R) (i : ℕ) := if i = n then 0 else b i

lemma splitR {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (p b : ℕ → R) :
    Rq n p b = Rq n p (masked n b) + p 0*p 0*b n := by
  rw [← sub_eq_iff_eq_add', Rq, Rq, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [← sum_sub_distrib, sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp [rad,masked]
    · intro j hj hj0
      rw [mem_range] at hj
      simp only [masked,if_neg (show rad n (0+j) ≠ n by unfold rad; omega), sub_self]
  · intro i hi hi0
    rw [mem_range] at hi
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [masked, if_neg (by unfold rad; omega)]

lemma alignU {p b : ℕ → ℤ} {n : ℕ} {P F : ℤ} (hp : ∀ i < n, |p i| ≤ P)
    (hb : ∀ i < n, |b i| ≤ F) (hF : 0 ≤ F) :
    Align (2*n-2) (enc n p * enc n (revP n p) * enc (2*n-1) (diag n b))
      (Uq n p b) (n*(n*(P*P*(2*F)))) := by
  convert encThree (2*n-2) hF hp (revBound hp) (diagBound hb) using 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [← sum_range_reflect _ n]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [pick, if_pos (by omega), diag, revP]
  rw [show rad (n-1) (2*n-2-(i+j)) = rad i (n-1-j) by unfold rad; omega]

lemma alignR {p b : ℕ → ℤ} {n : ℕ} {P F : ℤ} (hp : ∀ i < n, |p i| ≤ P)
    (hb : ∀ i < n, |b i| ≤ F) (hF : 0 ≤ F) :
    Align (2*n-1) (enc n p * enc n p * enc (2*n-1) (diag n b))
      (Rq n p (masked n b)) (n*(n*(P*P*(2*F)))) := by
  convert encThree (2*n-1) hF hp hp (diagBound hb) using 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [masked,pick]
  by_cases h : i+j = 0
  · rw [if_pos (by unfold rad; omega),if_neg (by omega)]
  · rw [if_neg (by unfold rad; omega),if_pos (by omega),diag]
    rw [show rad (n-1) (2*n-1-(i+j)) = rad n (i+j) by unfold rad; omega]

-- Bounds preventing interference between adjacent digits.
def adjust (n u : ℕ) := u + (1 <<< (2*(n*K))) - H*unitBox n
def coeff (p : ℕ → ℕ) (i : ℕ) : ℤ := (p i:ℤ) - H

lemma powerPad (n : ℕ) : 2^(2*(n*K)) = B^(2*n) := by
  rw [B, ← pow_mul,show K*(2*n) = 2*(n*K) by ring]

lemma adjEnc (n : ℕ) (p : ℕ → ℕ) :
    (adjust n (box K n p) : ℤ) = enc n (coeff p) + bb^(2*n) := by
  have hu : H * unitBox n < B^n := by
    rw [unitBox,box_scale]
    apply box_lt
    intro i hi
    decide
  have hl : H * unitBox n ≤ B^(2*n) := hu.le.trans
    (pow_le_pow_right₀ (by decide : 1 ≤ B) (by omega))
  rw [adjust, Nat.shiftLeft_eq, one_mul, powerPad, Nat.cast_sub (by omega)]
  rw [unitBox,box,box,enc]
  unfold bb B
  push_cast
  simp only [sub_mul, sum_sub_distrib, coeff, one_mul, mul_sum]
  ring

lemma signedBound {n : ℕ} {p : ℕ → ℕ} (hp : ∀ i < n, p i < 2*H) :
    ∀ i < n, |coeff p i| ≤ H := by
  intro i hi
  unfold coeff
  have := hp i hi
  rw [abs_le]
  omega

lemma enc_cons (n : ℕ) (f : ℕ → ℤ) :
    enc (n+1) f = f 0 + bb * enc n (fun i => f (i+1)) := by
  rw [enc,enc,sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,mul_one,pow_succ]
  congr 1
  apply sum_congr rfl
  intro i hi
  ring

lemma diagPush {n : ℕ} (hn : 0 < n) (b : ℕ → ℤ) :
    enc (2*(n+1)-1) (diag (n+1) b) =
    b n + bb * enc (2*n-1) (diag n b) + b n * bb^(2*n) := by
  have a : diag (n+1) b (2*n) = b n := congrArg b (by unfold rad; omega)
  have c : diag (n+1) b 0 = b n := congrArg b (by unfold rad; omega)
  have d : (fun i => diag (n+1) b (i+1)) = diag n b := by
    funext i
    exact congrArg b (by unfold rad; omega)
  rw [show 2*(n+1)-1 = 2*n+1 by omega, enc_end, a]
  conv => lhs; arg 1; arg 1; rw [show 2*n = 2*n-1+1 by omega]
  rw [enc_cons, c, d]

def window (n t : ℕ) (b : ℕ → ℤ) := (t:ℤ) = enc (2*n-1) (diag n b) + bb^(2*n)

def winNext (n t y : ℕ) := B*t + ((B*B+y-B-8*Q) <<< (2*(n*K))) + y - 8*Q

lemma win_next {n t y : ℕ} {b : ℕ → ℤ} (hn : 0 < n) (hw : window n t b)
    (hy : (y:ℤ) = b n + 8*Q) : window (n+1) (winNext n t y) b := by
  have h : B + 16*Q ≤ B*B := by decide
  have hb : 1 ≤ B^(2*n) := Nat.one_le_pow _ _ (by decide)
  have hh : 8*Q ≤ (B*B+y-B-8*Q)*B^(2*n) :=
    (show 8*Q ≤ B*B+y-B-8*Q by omega).trans (Nat.le_mul_of_pos_right _ hb)
  unfold window at *
  rw [winNext,Nat.shiftLeft_eq,powerPad,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,
    Nat.cast_mul, Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),hw,diagPush hn b]
  push_cast
  rw [hy]
  change _ = _ + bb^(2*(n+1))
  rw [show 2*(n+1) = 2*n+2 by ring, pow_add]
  unfold bb
  ring

-- Recover the two forms and the squared norm.
lemma Align.pair {r k : ℕ} {x y d e : ℤ} (ha : Align r (x*y) d e) (hr : r < k) :
    Align r ((x+bb^k)*(y+bb^k)) d e := by
  apply ha.congr
  rw [show (x+bb^k)*(y+bb^k)-x*y = bb^k*(x+y+bb^k) by ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _

lemma Align.triple {r k : ℕ} {x y z d e : ℤ} (ha : Align r (x*y*z) d e) (hr : r < k) :
    Align r ((x+bb^k)*(y+bb^k)*(z+bb^k)) d e := by
  apply ha.congr
  rw [show (x+bb^k)*(y+bb^k)*(z+bb^k)-x*y*z =
    bb^k*((x+y+bb^k)*z+(x+bb^k)*(y+bb^k)) by ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _

def signal (n u v : ℕ) :=
  if n == 1 then S*S else boundN (adjust n u * adjust n v) (n*K-K)

def center (n u v t lam a : ℕ) :=
  if n == 1 then S*S*(2*lam-2*Q*a) + B/2
  else digit (adjust n u * adjust n v * t) (2*(n*K)-2*K)

def cross (n u t : ℕ) := digit (adjust n u * adjust n u * t) (2*(n*K)-K)

lemma tinyErr {n : ℕ} (hn : n ≤ 230) :
    (n:ℤ)*(n*(H*(H:ℤ)*(2*(8*(Q:ℤ))))) * 2 < bb := by
  calc
    _ ≤ (230:ℤ)*(230*(H*(H:ℤ)*(2*(8*(Q:ℤ))))) * 2 := by gcongr <;> exact_mod_cast hn
    _ < _ := by decide

lemma norm_nonneg {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) (p : ℕ → R) : 0 ≤ normP n p :=
  sum_nonneg fun _i _ => mul_self_nonneg _

lemma sig_ok {n : ℕ} {p : ℕ → ℕ} (hn : 1 < n) (hmax : n ≤ 230) (hp : ∀ i < n, p i < 2*H) :
    (signal n (box K n p) (box K n (revP n p)) : ℤ) = normP n (coeff p) := by
  have a := (alignNorm (signedBound hp) (Nat.cast_nonneg _)).pair (by omega : n-1 < 2*n)
  have ha : Align (n-1) (↑(adjust n (box K n p) * adjust n (box K n (revP n p))) : ℤ)
     (normP n (coeff p)) (n*((H:ℤ)*(2*H))) := by
    rw [Nat.cast_mul,adjEnc,adjEnc]
    exact a
  simp only [signal,beq_iff_eq, if_neg (by omega : n ≠ 1),← Nat.sub_one_mul n K]
  exact ha.decodeN (by unfold H bb B K; omega) (by omega) (norm_nonneg _ _)

lemma ctr_ok {n t lam a : ℕ} {p : ℕ → ℕ} {b : ℕ → ℤ}
    (hn : 1 < n) (hmax : n ≤ 230) (hp : ∀ i < n, p i < 2*H)
    (hw : window n t b) (hb : ∀ i < n, |b i| ≤ 8*Q) :
    (center n (box K n p) (box K n (revP n p)) t lam a : ℤ) =
        Uq n (coeff p) b + (B/2 : ℕ) := by
  have z := (alignU (signedBound hp) hb (by positivity)).triple (by omega : 2*n-2 < 2*n)
  have hz : Align (2*n-2) ((↑(adjust n (box K n p) * adjust n (box K n (revP n p)) * t)) : ℤ)
     (Uq n (coeff p) b) (n*(n*(H*(H:ℤ)*(2*(8*(Q:ℤ)))))) := by
    rw [Nat.cast_mul,Nat.cast_mul,adjEnc,adjEnc,hw]
    exact z
  simp only [center,beq_iff_eq,if_neg (by omega : n ≠ 1),
    ← mul_assoc 2 n K,← Nat.sub_mul]
  exact hz.decode (tinyErr hmax) (by omega)

lemma cross_ok {n t : ℕ} {p : ℕ → ℕ} {b : ℕ → ℤ}
    (hn : 0 < n) (hmax : n ≤ 230) (hp : ∀ i < n, p i < 2*H)
    (hw : window n t b) (hb : ∀ i < n, |b i| ≤ 8*Q) :
    (cross n (box K n p) t : ℤ) = Rq n (coeff p) (masked n b) + (B/2 : ℕ) := by
  have z := (alignR (signedBound hp) hb (by positivity)).triple (by omega : 2*n-1 < 2*n)
  have hz : Align (2*n-1) ((↑(adjust n (box K n p) * adjust n (box K n p) * t)) : ℤ)
     (Rq n (coeff p) (masked n b)) (n*(n*(H*(H:ℤ)*(2*(8*(Q:ℤ)))))) := by
    rw [Nat.cast_mul,Nat.cast_mul,adjEnc,hw]
    exact z
  rw [cross, ← mul_assoc 2 n K, ← Nat.sub_one_mul]
  exact hz.decode (tinyErr hmax) (by omega)

-- Bounds on the next digit of a possible sequence.
def form (lam : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  (a n:ℤ)*lam - (Q:ℤ)*((a (rad n 1):ℤ) + a (n+1))

lemma f0 {a : ℕ → ℕ} (h : a 0 = 2) (lam : ℕ) :
    form lam a 0 = 2*(lam:ℤ)-2*Q*a 1 := by
  rw [form,h,show rad 0 1 = 1 by decide]
  push_cast
  ring

lemma fs {n : ℕ} (hn : 1 ≤ n) (lam : ℕ) (a : ℕ → ℕ) :
    form lam a n = (a n:ℤ)*lam - (Q:ℤ)*((a (n-1):ℤ) + a (n+1)) := by
  rw [form,show rad n 1 = n-1 by unfold rad;omega]

lemma packet {n u v t lam : ℕ} {a : ℕ → ℕ}
    (hn : 0 < n) (hmax : n ≤ 230) (hu : validP n u v)
    (hw : window n t (form lam a)) (hb : ∀ i < n, |form lam a i| ≤ 8*Q)
    (h0 : a 0 = 2) (h1 : a 1 ≤ 2) (hl : 2*Q ≤ lam) :
    ∃ p : ℕ → ℤ, p 0 = S ∧
      (signal n u v : ℤ) = normP n p ∧
      (center n u v t lam (a n) : ℤ) = Uq n p (form lam a) + (B/2 : ℕ) ∧
      (cross n u t : ℤ) = Rq n p (masked n (form lam a)) + (B/2 : ℕ) := by
  obtain ⟨p,hp,hq,rfl,rfl⟩ := hu
  have pc : coeff p 0 = S := by simp [coeff,hp]
  refine ⟨coeff p,pc,?_,?_,cross_ok hn hmax hq hw hb⟩
  · by_cases h : n = 1
    · subst n
      simp [signal,normP,pc]
    · exact sig_ok (by omega) hmax hq
  · by_cases h : n = 1
    · subst n
      have hs : 2*Q*a 1 ≤ 2*lam := by unfold Q at *; omega
      simp only [center,beq_self_eq_true,if_true,Uq,range_one,sum_singleton,pc,
        show rad 0 0 = 0 by decide,f0 h0, Nat.cast_add,Nat.cast_mul,Nat.cast_sub hs,Nat.cast_ofNat]
    · exact ctr_ok (by omega) hmax hq hw hb

def deviation (d n : ℕ) := if d ≤ n then d else 0

def extra (dev n peak : ℕ) :=
  if 81 ≤ n+1 && (dev == 0 || 81 ≤ dev) then 2^24*(peak+2) else 0

def delta (dev n peak : ℕ) := 2*peak + extra dev n peak

def needed (m i : ℕ) := if i%m == 0 then 1 else 0

structure Possible (lam m d : ℕ) (a : ℕ → ℕ) : Prop where
  ll : 2*Q ≤ lam
  lu : lam ≤ 3*Q
  mp : 1 ≤ m
  mb : m ≤ 66
  dp : 1 ≤ d
  db : d ≤ 80+m
  a0 : a 0 = 2
  a1 : a 1 ≤ 2
  init : ∀ i, 1 ≤ i → i < m → a i = 0
  start : 1 ≤ a m
  before : ∀ i, 1 ≤ i → i < d → a i = needed m i
  atd : a d ≠ needed m d
  last : ∀ i, m < i → a (i-m) ≤ a i
  dbl : ∀ i, 1 ≤ i → (d ≤ 80 ∨ 2*i < 2*d) → 2*a i ≤ a (2*i)+1
  bound : ∀ n peak, 1 ≤ n → (d ≤ 80 ∨ n+1 < 2*d) → (∀ i ≤ n, a i ≤ peak) →
    ∀ p : ℕ → ℤ, |Rq n p (form lam a)| ≤
      Uq n p (form lam a) + (delta (deviation d n) n peak:ℤ) * normP n p * n

-- Each sequence has a code in one interval of the first search.
def serial (d : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => tagNext d (n+1) (a (n+1)) (serial d a n)

def code (d : ℕ) (a : ℕ → ℕ) := serial d a 230

lemma ser_steps {d n : ℕ} (a : ℕ → ℕ) (hn : d ≤ n) :
    serial d a n ≤ serial d a (n+1) ∧
    serial d a (n+1) + (1 <<< slot d (n+1)) ≤ serial d a n + (1 <<< slot d n) := by
  rw [serial,tagNext,if_neg (mt beq_iff_eq.mp (by omega))]
  split
  · have h : slot d n = slot d (n+1) + 5 := by unfold slot; omega
    rw [h]
    simp only [Nat.shiftLeft_eq,one_mul,pow_add]
    have ht := Nat.mul_le_mul_right (2 ^ slot d (n+1)) (min_le_right (a (n+1)) 31)
    omega
  · rw [show slot d (n+1) = slot d n by unfold slot; omega]
    exact ⟨le_rfl,le_rfl⟩

lemma ser_more {d n j : ℕ} (a : ℕ → ℕ) (hn : d ≤ n) (hj : n ≤ j) :
    serial d a n ≤ serial d a j ∧
    serial d a j + (1 <<< slot d j) ≤ serial d a n + (1 <<< slot d n) := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j hj ih =>
    have h := ser_steps a (hn.trans hj)
    exact ⟨ih.1.trans h.1,h.2.trans ih.2⟩

lemma ser_interval {d n : ℕ} (a : ℕ → ℕ) (hn : d ≤ n) (hm : n ≤ 230) :
    serial d a n ≤ code d a ∧ code d a < serial d a n + (1 <<< slot d n) := by
  have h := ser_more a hn hm
  exact ⟨h.1, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by
    rw [Nat.shiftLeft_eq]; positivity)) h.2⟩

lemma code_bounds {d : ℕ} (a : ℕ → ℕ) (hd : 1 ≤ d) (h : d ≤ 146) :
    d*2^30 ≤ code d a ∧ code d a < 2^40 := by
  obtain ⟨l,u⟩ := ser_interval a (le_refl d) (by omega)
  have start : serial d a d = d*2^30 + (min (a d) 31)*2^25 := by
    cases d with
    | zero => omega
    | succ d => simp [serial,tagNext,Nat.shiftLeft_eq]
  rw [start] at l u
  rw [show slot d d = 25 by unfold slot; omega,Nat.shiftLeft_eq] at u
  omega

lemma ser_skip {d n tag l r : ℕ} {a : ℕ → ℕ} (hd : 1 ≤ d) (hb : d ≤ 146)
    (hn : n ≤ 230) (ht : d ≤ n → tag = serial d a n)
    (hl : l ≤ code d a) (hr : code d a < r) : skipped l r (deviation d n) n tag = false := by
  by_cases h : d ≤ n
  · have hst := ser_interval a h hn
    rw [deviation,if_pos h,skipped,if_neg (mt beq_iff_eq.mp (by omega)),ht h]
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
    omega
  · have hc := (code_bounds a hd hb).1
    rw [deviation,if_neg h,skipped,beq_self_eq_true,if_pos rfl,decide_eq_false_iff_not,
      Nat.shiftLeft_eq]
    omega

lemma ser_update {n tag d : ℕ} {a : ℕ → ℕ} (ht : d ≤ n → tag = serial d a n) :
    d ≤ n+1 → tagNext (deviation d (n+1)) (n+1) (a (n+1)) tag = serial d a (n+1) := by
  intro h
  rw [serial,deviation,if_pos h]
  rcases h.eq_or_lt with he|he
  · simp [tagNext,he]
  · rw [ht (by omega)]

-- The lower and upper endpoints contain every possible continuation.
def upper (t xx e a : ℕ) := (t+xx+e+D-B-(a <<< 82)) >>> 82
def lower (t xx e a : ℕ) := (t+D-1-xx-e-(a <<< 82)) >>> 82
def expct (b lam yy : ℕ) := ((b*lam) <<< 34) + yy

lemma bounds_int {a b x lam xx yy e : ℕ} {U R : ℤ}
    (hx : (xx:ℤ) = U+(B/2:ℕ)) (hy : (yy:ℤ) = R+(B/2:ℕ))
    (h : |R+(S:ℤ)*S*((b:ℤ)*lam-Q*((a:ℤ)+x))| ≤ U+e) :
    lower (expct b lam yy) xx e a ≤ x ∧ x < upper (expct b lam yy) xx e a := by
  have hl : (((b*lam:ℕ):ℤ)) = (b:ℤ)*lam := by simp
  rw [← hl,abs_le] at h
  unfold lower upper expct
  simp only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold B K D at *
  unfold Q S at h
  omega

def old (n m top : ℕ) : ℕ := if n+1 < m then 0 else if n+1 == m then 1
    else (top >>> ((n+1-m)*32)) &&& (2^32-1)
def twin (n top : ℕ) : ℕ :=
  if n%2 == 1 then 2*((top >>> ((n+1)*16)) &&& (2^32-1))-1 else 0

def floorAt (n m top guess xx e a : ℕ) :=
  max (old n m top) (max (lower guess xx e a) (twin n top))
def ceilAt (n m guess xx e a : ℕ) :=
  if n+1 < m then min 1 (upper guess xx e a) else upper guess xx e a

namespace Possible
variable {a : ℕ → ℕ} {m d n lam t u v peak : ℕ}

lemma old_le (w : Possible lam m d a) (hs : ∀ i < n+1, a i < 2^32) :
    old n m (box 32 (n+1) a) ≤ a (n+1) := by
  have hm := w.mp
  simp only [old,beq_iff_eq]
  split
  · omega
  · split
    next h => rw [h]; exact w.start
    · rw [box_bits hs (by omega)]
      exact w.last _ (by omega)

lemma twin_le (w : Possible lam m d a) (hn : 1 ≤ n) (hd : d ≤ 80 ∨ n+1 < 2*d)
    (hs : ∀ i < n+1, a i < 2^32) : twin n (box 32 (n+1) a) ≤ a (n+1) := by
  simp only [twin,beq_iff_eq]
  split
  · have hw : n+1 = 2*((n+1)/2) := by omega
    have h := w.dbl ((n+1)/2) (by omega) (by omega)
    rw [← hw] at h
    rw [show (n+1)*16 = ((n+1)/2)*32 by omega, box_bits hs (by omega)]
    omega
  · omega

lemma span (w : Possible lam m d a) (hn : 1 ≤ n) (hm : n ≤ 230) (hd : d ≤ 80 ∨ n+1 < 2*d)
    (hs : ∀ i < n+1, a i < 2^32) (hp : ∀ i ≤ n, a i ≤ peak) (hu : validP n u v)
    (hw : window n t (form lam a)) (hb : ∀ i < n, |form lam a i| ≤ 8*Q) :
    let xx := center n u v t lam (a n)
    let guess := expct (a n) lam (cross n u t)
    let e := delta (deviation d n) n peak * signal n u v * n
    floorAt n m (box 32 (n+1) a) guess xx e (a (n-1)) ≤ a (n+1) ∧
    a (n+1) < ceilAt n m guess xx e (a (n-1)) := by
  obtain ⟨p,p0,size,x,y⟩ := packet hn hm hu hw hb w.a0 w.a1 w.ll
  have h := w.bound n peak hn hd hp p
  rw [splitR hn, p0,fs hn,← size,← Nat.cast_mul,← Nat.cast_mul] at h
  have g := bounds_int x y h
  refine ⟨max_le (w.old_le hs) (max_le g.1 (w.twin_le hn hd hs)),?_⟩
  unfold ceilAt
  split
  next h => exact lt_min (by rw [w.init _ (by omega) h];omega) g.2
  · exact g.2
end Possible

-- Validity of the checks used before descending.
lemma upto_at {g : ℕ → Bool} {i j : ℕ} (h : upto g j = true) (hh : i < j) : g i = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [upto,Bool.and_eq_true] at h
    by_cases hj : i = j
    · rw [hj];exact h.1
    · exact ih h.2 (by omega)

def devNext (dev m n x : ℕ) :=
  if dev == 0 && x != needed m (n+1) then n+1 else dev

namespace Possible
variable {a : ℕ → ℕ} {m d n lam : ℕ}

lemma changed (w : Possible lam m d a) (n : ℕ) :
    devNext (deviation d n) m n (a (n+1)) = deviation d (n+1) := by
  have hd := w.dp
  rcases lt_trichotomy (n+1) d with h|h|h
  · simp [devNext,deviation,w.before _ (by omega) h,
      show ¬d ≤ n by omega,show ¬d ≤ n+1 by omega]
  · subst d
    simp [devNext,deviation,w.atd]
  · simp [devNext,deviation,show d ≤ n by omega, h.le,show d ≠ 0 by omega]

lemma first_dev (w : Possible lam m d a) :
    (if 2 ≤ a 1 then 1 else 0) = deviation d 1 := by
  have hd := w.dp
  have h := w.a1
  have hm := w.mp
  rcases hd.eq_or_lt with e|e
  · subst d
    have hw := w.atd
    by_cases m1 : m = 1
    · subst m
      have hp := w.start
      rw [show needed 1 1 = 1 by decide] at hw
      rw [deviation,if_pos (by omega : 2 ≤ a 1),if_pos le_rfl]
    · rw [w.init 1 (by omega) (by omega)] at hw
      simp [needed,Nat.mod_eq_of_lt (by omega : 1 < m)] at hw
  · have b := w.before 1 le_rfl e
    have h₁ : a 1 ≤ 1 := by rw [b,needed];split <;> omega
    rw [deviation,if_neg (by omega : ¬ 2 ≤ a 1),if_neg (by omega)]

lemma no_skip (w : Possible lam m d a) (n : ℕ) :
    (deviation d n == 0 && decide (80+m ≤ n)) = false := by
  have hd := w.dp
  have hb := w.db
  simp only [deviation,Bool.and_eq_false_imp,beq_iff_eq,decide_eq_false_iff_not]
  split <;> omega

lemma allowed (w : Possible lam m d a) (n : ℕ)
    (h : ¬ ((decide (81 ≤ deviation d n) && decide (2*deviation d n ≤ n+1)) = true)) :
    d ≤ 80 ∨ n+1 < 2*d := by
  have hd := w.dp
  by_contra hbad
  apply h
  rw [deviation,if_pos (by omega),Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
end Possible

def makeY (h c x : ℕ) := h + 8*Q - ((c+x) <<< 48)

lemma makeNice {a : ℕ → ℕ} {n lam : ℕ} (hn : 1 ≤ n)
    (hl : (a (n-1)+a (n+1))*Q ≤ a n*lam+8*Q)
    (hh : makeY (a n*lam) (a (n-1)) (a (n+1)) ≤ 16*Q) :
    (makeY (a n*lam) (a (n-1)) (a (n+1)):ℤ) = form lam a n + 8*Q ∧
    |form lam a n| ≤ 8*Q := by
  rw [fs hn,abs_le]
  unfold makeY at *
  rw [Nat.shiftLeft_eq] at hh ⊢
  have h : (a n:ℤ)*lam = ((a n*lam:ℕ):ℤ) := by simp
  rw [h]
  unfold Q at *
  omega

-- Pass to a child of a surviving node.
def testY (c x guess xx : ℕ) :=
  let U := xx-B/2
  min (2*S) ((((D*(c+x) + B/2 + U - guess) <<< 17)+U/2) / U)

def extend (lam m l r fuel n top c b u v t dev peak tag x : ℕ) :=
  let y := makeY (b*lam) c x
  let z := testY c x (expct b lam (cross n u t)) (center n u v t lam b)
  let w := unitBox n*B+1
  let ul := u + (H <<< (n*K))
  let vr := v*B + H
  let d := devNext dev m n x
  (b*lam+8*Q ≥ (c+x)*Q && y ≤ 16*Q && x < 2^32 &&
    probe lam m l r fuel (n+1) (top+(x <<< ((n+1)*32))) b x w (fixp ul vr w z)
      (fixp vr ul w z) (winNext n t y) d (max peak x) (tagNext d (n+1) x tag))

def live (lam m d l r fuel n u v t peak tag : ℕ) (a : ℕ → ℕ) :=
  probe lam m l r fuel n (box 32 (n+1) a) (a (n-1)) (a n) (unitBox n)
    u v t (deviation d n) peak tag = true

theorem Possible.follow {a : ℕ → ℕ} {m d n lam t u v peak tag l r fuel : ℕ}
    (w : Possible lam m d a) (hl : l ≤ code d a) (hr : code d a < r)
    (hn : 1 ≤ n) (hm : n ≤ 230) (ht : d ≤ n → tag = serial d a n)
    (hs : ∀ i < n+1, a i < 2^32) (hp : ∀ i ≤ n, a i ≤ peak) (hu : validP n u v)
    (hw : window n t (form lam a)) (hb : ∀ i < n, |form lam a i| ≤ 8*Q)
    (h : live lam m d l r (fuel+1) n u v t peak tag a) :
    extend lam m l r fuel n (box 32 (n+1) a) (a (n-1)) (a n) u v t
      (deviation d n) peak tag (a (n+1)) = true := by
  have hsk := ser_skip w.dp (by linarith [w.mb,w.db]) hm ht hl hr
  rw [live,probe,hsk,if_neg (by decide : ¬false = true),w.no_skip,
    if_neg (by decide : ¬false = true)] at h
  by_cases hc : (decide (81 ≤ deviation d n) && decide (2*deviation d n ≤ n+1)) = true
  · rw [if_pos hc] at h
    contradiction
  rw [if_neg hc] at h
  let xx := center n u v t lam (a n)
  let guess := expct (a n) lam (cross n u t)
  let e := delta (deviation d n) n peak * signal n u v * n
  let lo := floorAt n m (box 32 (n+1) a) guess xx e (a (n-1))
  let hi := ceilAt n m guess xx e (a (n-1))
  let g := extend lam m l r fuel n (box 32 (n+1) a) (a (n-1)) (a n) u v t
      (deviation d n) peak tag
  change (decide (hi-lo ≤ 11) && upto (fun i => g (lo+i)) (hi-lo)) = true at h
  have b : lo ≤ a (n+1) ∧ a (n+1) < hi := w.span hn hm (w.allowed n hc) hs hp hu hw hb
  have h' := upto_at (Bool.and_eq_true_iff.mp h).2 (show a (n+1)-lo < hi-lo from
    Nat.sub_lt_sub_right b.1 b.2)
  rw [Nat.add_sub_of_le b.1] at h'
  exact h'

-- Induction on the remaining depth. Exhausting the depth counts as failure.
theorem Possible.impossible {a : ℕ → ℕ} {m d n lam t u v peak tag l r fuel : ℕ}
    (w : Possible lam m d a) (hl : l ≤ code d a) (hr : code d a < r)
    (hn : 1 ≤ n) (hm : n+fuel ≤ 231) (ht : d ≤ n → tag = serial d a n)
    (hs : ∀ i < n+1, a i < 2^32) (hp : ∀ i ≤ n, a i ≤ peak) (hu : validP n u v)
    (hw : window n t (form lam a)) (hb : ∀ i < n, |form lam a i| ≤ 8*Q)
    (h : live lam m d l r fuel n u v t peak tag a) : False := by
  induction fuel generalizing n u v t peak tag with
  | zero => simp [live,probe] at h
  | succ k ih =>
    have c := w.follow hl hr hn (by omega) ht hs hp hu hw hb h
    simp only [extend,Bool.and_eq_true_iff,decide_eq_true_eq,w.changed,plusUnit] at c
    obtain ⟨⟨⟨hx,hy⟩,hz⟩,hc⟩ := c
    have ⟨hmk,hb'⟩ := makeNice (a:=a) (lam:=lam) hn hx hy
    have nx (i : ℕ) (hi : i < n+1+1) : a i < 2^32 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hh
      · exact hz
      · exact hs i hh
    have np (i : ℕ) (hi : i ≤ n+1) : a i ≤ max peak (a (n+1)) := by
      rcases hi.eq_or_lt with rfl|hh
      · exact le_max_right _ _
      · exact (hp _ (Nat.le_of_lt_succ hh)).trans (le_max_left _ _)
    have nb (i : ℕ) (hi : i < n+1) : |form lam a i| ≤ 8*Q := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hh
      · exact hb'
      · exact hb i hh
    let z := testY (a (n-1)) (a (n+1)) (expct (a n) lam (cross n u t))
      (center n u v t lam (a n))
    have nz : z ≤ 2*S := min_le_left _ _
    apply ih (Nat.le_succ_of_le hn) (by omega) (ser_update ht) nx np
      (nextP hn hu nz) (win_next hn hw hmk) nb
    rw [live,box_end]
    rw [Nat.shiftLeft_eq,mul_comm (n+1) 32,pow_mul] at hc
    exact hc

-- An accepted cover excludes every possible sequence for its m.
namespace Possible
variable {a : ℕ → ℕ} {m d lam l r : ℕ}

lemma run_at (w : Possible lam m d a) (h : part lam m l r = true) :
    runM lam m l r (a 1) = true := by
  have ha := w.a1
  have hm := w.mp
  by_cases m1 : m = 1
  · subst m
    have hp := w.start
    simp only [part,beq_self_eq_true,if_true,Bool.and_eq_true_iff] at h
    rcases (show a 1 = 1 ∨ a 1 = 2 by omega) with g|g
    · rw [g];exact h.1
    · rw [g];exact h.2
  · rw [part,if_neg (mt beq_iff_eq.mp m1)] at h
    rw [w.init 1 le_rfl (by omega)]
    exact h

lemma initial_window (w : Possible lam m d a) :
    window 1 (B*B+2*lam-2*Q*a 1) (form lam a) := by
  have hl := w.ll
  have ha := w.a1
  have h : 2*Q*a 1 ≤ B*B+2*lam := by unfold Q at *;omega
  rw [window, Nat.cast_sub h,show 2*1-1=1 by decide, show 2*1=2 by decide]
  simp only [enc,range_one,sum_singleton,diag, show rad (1-1) 0 = 0 by decide,
    f0 w.a0,pow_zero,mul_one]
  push_cast
  unfold bb
  ring

lemma initial (w : Possible lam m d a) (h : part lam m l r = true) :
    live lam m d l r 230 1 (S+H) (S+H) (B*B+2*lam-2*Q*a 1) 2
      (tagNext 1 1 (a 1) 0) a := by
  have b : box 32 (1+1) a = 2+(a 1 <<< 32) := by
    rw [box_end,box_end,box_nil,w.a0,Nat.shiftLeft_eq]
    simp
  have hrun := w.run_at h
  rw [runM,w.first_dev] at hrun
  rw [live,b,show 1-1=0 by decide,w.a0, show unitBox 1 = 1 by simp [unitBox,box]]
  exact hrun

theorem no_way (w : Possible lam m d a) (h : Complete lam m 0 (2^40)) : False := by
  have hb := code_bounds a w.dp (by linarith [w.mb,w.db])
  obtain ⟨l,r,hl,hr,hp⟩ := h (code d a) (by omega) hb.2
  have hs (i) (hi : i ≤ 1) : a i ≤ 2 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact w.a0.le
    · exact w.a1
  refine w.impossible hl hr le_rfl le_rfl ?_ (fun i hi => (hs _ (by omega)).trans_lt
    (by decide : 2 < 2^32)) hs startP w.initial_window ?_ (w.initial hp)
  · intro hd
    have h1 : d = 1 := by linarith [w.dp]
    subst d
    rfl
  · intro i hi
    rw [show i=0 by omega,f0 w.a0,abs_le]
    have hl := w.ll
    have ha := w.a1
    have hu := w.lu
    unfold Q at *
    omega
end Possible

-- Recover a sequence of natural numbers from the real moments.
lemma Here.one {t : ℝ} (ht : Here t) : 1 < t := by linarith [ht.1]

lemma Here.pos {t : ℝ} (ht : Here t) : 0 < t := by linarith [ht.one]

namespace Mass
variable {t : ℝ} (u : Mass t)

lemma convert_nat (ht : Here t) (h : u.Best) : ∃ a : ℕ → ℕ, ∀ i, u.A i = (a i:ℝ) := by
  have hh (i) : ∃ z : ℕ, u.A i = (z:ℝ) := by
    obtain ⟨z,hz⟩ := u.intMom (P i)
    change u.A i = (z:ℝ) at hz
    have n := u.nonnegA ht h i
    rw [hz] at n
    have nn : 0 ≤ z := by exact_mod_cast n
    exact ⟨z.toNat,by rw [hz, ← Int.cast_natCast,Int.toNat_of_nonneg nn]⟩
  exact ⟨fun i => (hh i).choose,fun i => (hh i).choose_spec⟩

lemma lowerA (ht : Here t) (n : ℕ) : u.w (tr t) * t^n ≤ u.A n + 2 := by
  have h := u.off_nonneg (fun x => aeval x (2+P n)) (fun x hx => by
    rw [map_add,map_ofNat]; linarith [(P_bounds hx n).1])
  have h' := u.splitE (2+P n)
  rw [map_add,map_ofNat,tr,P_laurent ht.pos.ne',E_add,E_ofNat] at h'
  have h1 := u.gain
  have h2 := mul_nonneg u.gain.le (inv_pos.mpr (pow_pos ht.pos n)).le
  unfold A tr at *
  linarith

lemma upperA (ht : Here t) : u.A 1 < 3 := by
  have h := u.off_nonneg (fun x => aeval x (2-P 1)) (fun x hx => by
    rw [map_sub,map_ofNat]; linarith [(P_bounds hx 1).2])
  have h' := u.splitE (2-P 1)
  rw [map_sub,map_ofNat,show aeval (tr t) (P 1) = tr t by simp,E_sub,E_ofNat] at h'
  have less : tr t < 3 := by unfold tr; linarith [ht.2,inv_lt_one_of_one_lt₀ ht.one]
  unfold A
  linarith [mul_lt_mul_of_pos_left less u.gain,u.le_one]

lemma eventually_big (ht : Here t) : ∃ n : ℕ, ∀ i ≥ n, 2 < u.A i := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < u.w (tr t) / 4 by
    exact div_pos u.gain (by norm_num)) (inv_lt_one_of_one_lt₀ ht.one)
  rw [inv_pow,inv_lt_iff_one_lt_mul₀ (pow_pos ht.pos _)] at hn
  refine ⟨n,fun i hi => ?_⟩
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht.one.le hi) u.gain.le
  linarith [u.lowerA ht i]
end Mass

structure Raw (a : ℕ → ℕ) : Prop where
  z : a 0 = 2
  o : a 1 ≤ 2
  add : ∀ i j, 1 ≤ i → 1 ≤ j → a i + a j ≤ a (i+j)+1
  big : ∃ n, ∀ i ≥ n, 2 ≤ a i

lemma raw_of {t : ℝ} (u : Mass t) (ht : Here t) (h : u.Best) {a : ℕ → ℕ}
    (ha : ∀ i, u.A i = (a i:ℝ)) : Raw a := by
  constructor
  · have h0 := ha 0
    rw [Mass.A0] at h0
    exact_mod_cast h0.symm
  · have h1 := u.upperA ht
    rw [ha] at h1
    exact Nat.le_of_lt_succ (by exact_mod_cast h1)
  · intro i j hi hj
    have hh := sub_le_iff_le_add.mp (u.addA ht h hi hj)
    simp only [ha] at hh
    exact_mod_cast hh
  · obtain ⟨n,hn⟩ := u.eventually_big ht
    refine ⟨n,fun i hi => ?_⟩
    have h' := (hn i hi).le
    rw [ha] at h'
    exact_mod_cast h'

-- The first departure from the pattern of multiples of m.
structure Initial (a : ℕ → ℕ) (m : ℕ) : Prop where
  mp : 1 ≤ m
  below : ∀ i, 1 ≤ i → i < m → a i = 0
  first : 1 ≤ a m

lemma Raw.initial {a : ℕ → ℕ} (ha : Raw a) : ∃ m, Initial a m := by
  obtain ⟨n,hn⟩ := ha.big
  have e : ∃ i, 1 ≤ i ∧ 1 ≤ a i := ⟨n+1,by omega,by have := hn (n+1) (by omega);omega⟩
  refine ⟨Nat.find e,(Nat.find_spec e).1,?_,(Nat.find_spec e).2⟩
  intro i hi him
  have h := Nat.find_min e him
  omega

lemma needed_div (m i : ℕ) : needed m i = if m ∣ i then 1 else 0 := by
  simp [needed,Nat.dvd_iff_mod_eq_zero]

lemma needed_move {m δ : ℕ} (hd : m ∣ δ) (i : ℕ) : needed m (i+δ) = needed m i := by
  simp [needed,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd]

lemma Initial.mult {a : ℕ → ℕ} {m : ℕ} (im : Initial a m) (ha : Raw a) {i : ℕ}
    (hi : 1 ≤ i) (dv : m ∣ i) : 1 ≤ a i := by
  obtain ⟨k,rfl⟩ := dv
  have hm := im.mp
  induction k with
  | zero => simp at hi
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases h : k = 0
    · simpa [h] using im.first
    · have ht := Nat.mul_pos hm (show 0 < k by omega)
      have := ha.add (m*k) m ht hm
      have hh := im.first
      have hn := ih ht
      omega

structure Cut (a : ℕ → ℕ) (m d δ : ℕ) : Prop extends Raw a, Initial a m where
  md : m ≤ d
  db : d ≤ 80+m
  mov : m ∣ δ
  late : δ = 0 ∨ 81 ≤ d
  agree : ∀ i, 1 ≤ i → i < d+δ → a i = needed m i
  diff : a (d+δ) ≠ needed m (d+δ)

lemma compressed {m j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) (hmb : m ≤ 66) :
    ∃ d δ, j = d+δ ∧ m ≤ d ∧ d ≤ 80+m ∧ m ∣ δ ∧ (δ = 0 ∨ 81 ≤ d) := by
  by_cases h : j ≤ 80
  · exact ⟨j,0,rfl,hmj,by omega,dvd_zero _,Or.inl rfl⟩
  have ht := Nat.mod_add_div (j-81) m
  have hs := Nat.mod_lt (j-81) hm
  exact ⟨81+(j-81)%m,m*((j-81)/m),by omega,by omega,by omega,dvd_mul_right _ _,by omega⟩

lemma Initial.cut {m : ℕ} {a : ℕ → ℕ} (im : Initial a m) (ha : Raw a) (hmb : m ≤ 66) :
    ∃ d δ, Cut a m d δ := by
  obtain ⟨n,hn⟩ := ha.big
  have e : ∃ i, 1 ≤ i ∧ a i ≠ needed m i := by
    have := hn (n+1) (by omega)
    refine ⟨n+1,by omega,?_⟩
    unfold needed
    split <;> omega
  obtain ⟨hj,hne⟩ := Nat.find_spec e
  have hm : m ≤ Nat.find e := by
    by_contra! hl
    have nd : ¬m ∣ Nat.find e := fun dv => hl.not_ge (Nat.le_of_dvd hj dv)
    rw [im.below _ hj hl,needed_div,if_neg nd] at hne
    contradiction
  obtain ⟨d,δ,he,md,db,mov,late⟩ := compressed im.mp hm hmb
  refine ⟨d,δ,ha,im,md,db,mov,late,?_,by rw [← he];exact hne⟩
  intro i hi hi'
  rw [← he] at hi'
  by_contra h
  exact Nat.find_min e hi' ⟨hi,h⟩

-- Deleting a multiple of m preserves the relevant differences.
def jump (d δ i : ℕ) := if i < d then i else i+δ

def short (a : ℕ → ℕ) (d δ i : ℕ) := a (jump d δ i)

namespace Cut
variable {m d δ : ℕ} {a : ℕ → ℕ} (h : Cut a m d δ)
include h

lemma dp : 1 ≤ d := h.mp.trans h.md

lemma head : short a d δ 0 = 2 ∧ short a d δ 1 ≤ 2 := by
  have hd := h.dp
  have hh := h.late
  constructor
  · rw [short,jump,if_pos (by omega),h.z]
  · rw [short,show jump d δ 1 = 1 by unfold jump;split <;> omega]
    exact h.o

lemma prior (i : ℕ) (hi : 1 ≤ i) (hid : i < d) :
    short a d δ i = needed m i := by
  rw [short,jump,if_pos hid]
  exact h.agree i hi (by omega)

lemma differs : short a d δ d ≠ needed m d := by
  rw [short,jump,if_neg (lt_irrefl _),← needed_move h.mov d]
  exact h.diff

lemma shifted {i : ℕ} (hi : 1 ≤ i) :
    short a d δ i = a (i+δ) := by
  by_cases hl : i < d
  · rw [h.prior i hi hl,h.agree (i+δ) (by omega) (by omega),needed_move h.mov]
  · rw [short,jump,if_neg hl]

lemma old_zero (i : ℕ) (hi : 1 ≤ i) (him : i < m) : short a d δ i = 0 := by
  rw [short,jump,if_pos (him.trans_le h.md)]
  exact h.below i hi him

lemma start : 1 ≤ short a d δ m := by
  rw [h.shifted h.mp]
  exact h.toInitial.mult h.toRaw (h.mp.trans (Nat.le_add_right _ _))
    (dvd_add (dvd_refl _) h.mov)

lemma last (i : ℕ) (hi : m < i) : short a d δ (i-m) ≤ short a d δ i := by
  rw [h.shifted (by omega),h.shifted (by omega)]
  have eq := h.add (i-m+δ) m (by omega) h.mp
  rw [show i-m+δ+m = i+δ by omega] at eq
  have hf := h.first
  omega

lemma twice (i : ℕ) (hi : 1 ≤ i) (ht : d ≤ 80 ∨ 2*i < 2*d) :
    2*short a d δ i ≤ short a d δ (2*i) + 1 := by
  have eq := h.add i i hi hi
  rw [← two_mul i] at eq
  have hd : jump d δ i = i := by
    have hh := h.late
    unfold jump
    split <;> omega
  rw [short,hd,h.shifted (by omega)]
  by_cases he : δ = 0
  · simpa [he,two_mul] using (show 2*a i ≤ a (2*i)+1 by omega)
  · have ha := h.toInitial.mult h.toRaw (by omega : 1 ≤ δ) h.mov
    have hh := h.add (2*i) δ (by omega) (by omega)
    omega

lemma rad_le {n i j : ℕ} (hi : i ≤ n+1) (hj : j ≤ i) (ht : d ≤ 80 ∨ n+1 < 2*d) :
    a (rad (jump d δ i) (jump d δ j)) = short a d δ (rad i j) := by
  have hl := h.late
  by_cases cross : d ≤ i ∧ j < d
  · rw [h.shifted (by unfold rad;omega)]
    congr 1
    simp only [jump, if_pos cross.2, if_neg (not_lt.mpr cross.1)]
    unfold rad
    omega
  · rw [short]
    congr 1
    unfold rad jump
    split_ifs <;> omega

lemma radial {n i j : ℕ} (hi : i ≤ n+1) (hj : j ≤ n+1) (ht : d ≤ 80 ∨ n+1 < 2*d) :
    a (rad (jump d δ i) (jump d δ j)) = short a d δ (rad i j) := by
  rcases le_total j i with hji|hij
  · exact h.rad_le hi hji ht
  · rw [show rad (jump d δ i) (jump d δ j) = rad (jump d δ j) (jump d δ i) by unfold rad;omega,
      show rad i j = rad j i by unfold rad; omega]
    exact h.rad_le hj hij ht
end Cut

-- Rank two contributions of individual atoms.
abbrev RF := (ℕ → ℝ) →ₗ[ℝ] ℝ
abbrev RK := ℕ → ℕ → ℝ

def tensor (u v : ℕ → ℝ) : RK := fun i j => u i * v j

def bil (L M : RF) : RK →ₗ[ℝ] ℝ where
  toFun K := L (fun i => M (K i))
  map_add' f g := by
    simp only [Pi.add_apply,map_add]
    exact map_add L (fun i => M (f i)) (fun i => M (g i))
  map_smul' r f := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    exact map_smul L r (fun i => M (f i))

lemma bil_tensor (L M : RF) (u v : ℕ → ℝ) :
    bil L M (tensor u v) = L u * M v := by
  change L (fun i => M (u i • v)) = _
  simp only [map_smul,smul_eq_mul]
  have eq : (fun i => u i * M v) = M v • u := by funext i;simp [mul_comm]
  rw [eq,map_smul,smul_eq_mul,mul_comm]

def ang (x : ℝ) := Real.arccos (x/2)

def cvec (s : ℕ → ℕ) (x : ℝ) (i : ℕ) := Real.cos ((s i:ℝ) * ang x)
def svec (s : ℕ → ℕ) (x : ℝ) (i : ℕ) := Real.sin ((s i:ℝ) * ang x)
def pvec (s : ℕ → ℕ) (z : ℝ) (i : ℕ) := z^(s i)

def atomK (s : ℕ → ℕ) (x : ℝ) : RK := fun i j => aeval x (P (rad (s i) (s j)))

lemma cosRad (i j : ℕ) (θ : ℝ) :
    Real.cos ((rad i j:ℝ)*θ) = Real.cos ((i:ℝ)*θ-(j:ℝ)*θ) := by
  rcases le_total j i with h|h
  · rw [show rad i j=i-j by unfold rad;omega,Nat.cast_sub h,sub_mul]
  · rw [show rad i j=j-i by unfold rad;omega,Nat.cast_sub h,sub_mul,←neg_sub,Real.cos_neg]

lemma atomInside {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) (s : ℕ → ℕ) :
    atomK s x = (2:ℝ) • (tensor (cvec s x) (cvec s x) + tensor (svec s x) (svec s x)) := by
  have eq : 2 * Real.cos (ang x) = x := by
    rw [ang,Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  funext i j
  simp only [atomK,Pi.smul_apply,Pi.add_apply,tensor,cvec,svec,smul_eq_mul]
  conv => lhs; arg 1; rw [← eq]
  rw [P_cos,cosRad,Real.cos_sub]

lemma powerRad {t : ℝ} (ht : t ≠ 0) (i j : ℕ) :
    t^rad i j + (t^rad i j)⁻¹ = t^i * t⁻¹^j + t⁻¹^i * t^j := by
  rcases le_total j i with h|h
  · rw [show rad i j = i-j by unfold rad;omega,pow_sub₀ _ ht h,mul_inv,inv_inv,inv_pow,inv_pow]
  · rw [show rad i j = j-i by unfold rad;omega,pow_sub₀ _ ht h,mul_inv,inv_inv,inv_pow,inv_pow]
    ring

lemma atomTop {t : ℝ} (ht : Here t) (s : ℕ → ℕ) :
    atomK s (tr t) = tensor (pvec s t) (pvec s t⁻¹) + tensor (pvec s t⁻¹) (pvec s t) := by
  funext i j
  simp only [atomK,tr,P_laurent ht.pos.ne',Pi.add_apply,tensor,pvec,powerRad ht.pos.ne']

-- Bilinear tests of the moment matrix.
def gram (a : ℕ → ℝ) (s : ℕ → ℕ) : RK := fun i j => a (rad (s i) (s j))

lemma Mass.psd {t : ℝ} (u : Mass t) (ht : Here t) (s : ℕ → ℕ) (L : RF) :
    2*u.w (tr t)*L (pvec s t)*L (pvec s t⁻¹) ≤ bil L L (gram u.A s) := by
  have eq : gram u.A s = ∑ x ∈ u.s, u.w x • atomK s x := by
    funext i j
    simp only [gram,Mass.A,Mass.E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atomK]
  rw [eq,map_sum,← sum_erase_add _ _ u.key]
  have pos : 0 ≤ ∑ x ∈ u.s.erase (tr t), bil L L (u.w x • atomK s x) := by
    apply sum_nonneg
    intro x hx
    obtain ⟨hne,hxs⟩ := mem_erase.mp hx
    rw [map_smul,smul_eq_mul,atomInside (u.inside x hxs hne),map_smul,smul_eq_mul,
       map_add,bil_tensor,bil_tensor]
    exact mul_nonneg (u.pos x hxs) (mul_nonneg (by norm_num)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
  apply le_add_of_nonneg_of_le pos
  rw [map_smul,smul_eq_mul,atomTop ht,map_add,bil_tensor,bil_tensor]
  exact le_of_eq (by ring)

def row (n : ℕ) (p : ℕ → ℝ) : RF where
  toFun f := ∑ i ∈ range n, p i * f i
  map_add' f g := by simp only [Pi.add_apply, mul_add,sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => by ring

def filt (z : ℝ) (L : RF) : RF where
  toFun f := L (fun i => z*f i-f (i+1))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

def mir (n : ℕ) (e : ℝ) (L : RF) : RF where
  toFun f := L (fun i => f i + e*f (n-i))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

lemma bil_row (n m : ℕ) (p q : ℕ → ℝ) (K : RK) :
    bil (row n p) (row m q) K =
      ∑ i ∈ range n, ∑ j ∈ range m, p i * q j * K i j := by
  change ∑ i ∈ range n, p i * (∑ j ∈ range m, q j * K i j) = _
  simp only [mul_sum,mul_assoc]

-- Apply the filter and reflection.
def diffK (z : ℝ) (K : RK) : RK := fun i j =>
  z*(z*K i j-K i (j+1)) - (z*K (i+1) j-K (i+1) (j+1))

def mirrorK (n : ℕ) (e : ℝ) (K : RK) : RK := fun i j =>
  (K i j+e*K i (n-j)) + e*(K (n-i) j+e*K (n-i) (n-j))

lemma bil_filt (z : ℝ) (L M : RF) (K : RK) :
    bil (filt z L) (filt z M) K = bil L M (diffK z K) := by
  change L (fun i => z*M (fun j => z*K i j-K i (j+1)) -
    M (fun j => z*K (i+1) j-K (i+1) (j+1))) = L (fun i => M (diffK z K i))
  apply congrArg L
  funext i
  rw [← smul_eq_mul,← map_smul,← map_sub]
  rfl

lemma bil_mir (n : ℕ) (e : ℝ) (L M : RF) (K : RK) :
    bil (mir n e L) (mir n e M) K = bil L M (mirrorK n e K) := by
  change L (fun i => M (fun j => K i j+e*K i (n-j)) +
    e*M (fun j => K (n-i) j+e*K (n-i) (n-j))) = L (fun i => M (mirrorK n e K i))
  apply congrArg L
  funext i
  rw [← smul_eq_mul e,← map_smul,← map_add]
  rfl

def realB (t : ℝ) (a : ℕ → ℝ) (k : ℕ) := tr t * a k - (a (rad k 1)+a (k+1))

lemma diff_gram {n i j : ℕ} {a : ℕ → ℝ} {K : RK} {t : ℝ}
    (ht : Here t) (hs : ∀ i j, i ≤ n+1 → j ≤ n+1 → K i j = a (rad i j))
    (hi : i ≤ n) (hj : j ≤ n) :
    diffK t⁻¹ K i j = t⁻¹ * realB t a (rad i j) := by
  have ht0 := ht.pos
  rw [diffK,hs i j (by omega) (by omega),hs i (j+1) (by omega) (by omega),
    hs (i+1) j (by omega) (by omega),hs (i+1) (j+1) (by omega) (by omega),realB,tr,
    show rad (i+1) (j+1) = rad i j by unfold rad;omega]
  rcases le_total j i with h|h
  · rw [show rad i (j+1) = rad (rad i j) 1 by unfold rad;omega,
      show rad (i+1) j = rad i j+1 by unfold rad;omega]
    field_simp
    ring
  · rw [show rad i (j+1) = rad i j+1 by unfold rad;omega,
      show rad (i+1) j = rad (rad i j) 1 by unfold rad;omega]
    field_simp
    ring

def testF (n : ℕ) (t e : ℝ) (p : ℕ → ℝ) : RF :=
  filt t⁻¹ (mir n e (row n p))

lemma bil_test {n : ℕ} {a : ℕ → ℝ} {K : RK} {t e : ℝ} (ht : Here t) (he : e*e=1)
    (hs : ∀ i j, i ≤ n+1 → j ≤ n+1 → K i j = a (rad i j)) (p : ℕ → ℝ) :
    bil (testF n t e p) (testF n t e p) K =
      2*t⁻¹*(Uq n p (realB t a) + e*Rq n p (realB t a)) := by
  rw [testF,bil_filt,bil_mir,bil_row,Uq,Rq]
  simp only [mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have z := fun i j (h : i ≤ n) (g : j ≤ n) => diff_gram ht hs h g
  rw [mirrorK,z i j (by omega) (by omega),z i (n-j) (by omega) (by omega),
    z (n-i) j (by omega) (by omega),z (n-i) (n-j) (by omega) (by omega),
    show rad (n-i) (n-j) = rad i j by unfold rad;omega,
    show rad (n-i) j = rad n (i+j) by unfold rad;omega,
    show rad i (n-j) = rad n (i+j) by unfold rad;omega, mul_add e (t⁻¹ * _),
    ← mul_assoc e e, he]
  ring

-- Bound the contribution of the splice at the exceptional root.
def oneNorm (n : ℕ) (p : ℕ → ℝ) := ∑ i ∈ range n, |p i|

lemma oneNorm_nonneg (n : ℕ) (p : ℕ → ℝ) : 0 ≤ oneNorm n p :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma oneNorm_sq (n : ℕ) (p : ℕ → ℝ) : oneNorm n p ^ 2 ≤ n * normP n p := by
  simpa [oneNorm,normP,sq_abs,←sq] using
    sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => |p i|)

lemma test_bound {n : ℕ} {t e C : ℝ} {f : ℕ → ℝ} (he : |e|=1)
    (h : ∀ i ≤ n, |t⁻¹*f i-f (i+1)| ≤ C) (p : ℕ → ℝ) :
    |testF n t e p f| ≤ (2*C)*oneNorm n p := by
  change |∑ i ∈ range n, p i * ((t⁻¹*f i-f (i+1))+
    e*(t⁻¹*f (n-i)-f (n-i+1)))| ≤ _
  rw [oneNorm,mul_comm (2*C),sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le ..).trans
  rw [abs_mul,he,one_mul,two_mul]
  exact add_le_add (h _ (by omega)) (h _ (by omega))

def tiny (d n : ℕ) : ℝ := if 81 ≤ d ∧ 81 ≤ n+1 then 1/2^27 else 0

lemma tiny_pos (d n : ℕ) : 0 ≤ tiny d n := by unfold tiny;split <;> norm_num

lemma tiny_inv {t : ℝ} (ht : Here t) : t⁻¹ ^ (81:ℕ) ≤ 1 / 2^27 := by
  have hi := (inv_le_inv₀ ht.pos (by norm_num : (0:ℝ) < 128/100)).mpr ht.1.le
  apply (pow_le_pow_left₀ (inv_pos.mpr ht.pos).le hi 81).trans
  norm_num

lemma jump_bottom {d δ n : ℕ} (h : δ = 0 ∨ 81 ≤ d) {t : ℝ} (ht : Here t) (i : ℕ) (hi : i ≤ n) :
    |t⁻¹ * pvec (jump d δ) t⁻¹ i - pvec (jump d δ) t⁻¹ (i+1)| ≤ tiny d n := by
  by_cases eq : jump d δ (i+1) = jump d δ i + 1
  · simpa [pvec,eq,pow_succ',sub_self] using tiny_pos d n
  have hd : i+1 = d ∧ 81 ≤ d := by unfold jump at eq;split_ifs at eq <;> omega
  have hh : d ≤ jump d δ (i+1) := by unfold jump;split <;> omega
  have hq := inv_pos.mpr ht.pos
  have hu := (inv_lt_one_of_one_lt₀ ht.one).le
  rw [pvec,pvec,←pow_succ',show jump d δ i+1=d by unfold jump;split <;> omega,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hq.le hu hh)),
    tiny,if_pos (by omega)]
  exact (sub_le_self _ (pow_nonneg hq.le _)).trans
    ((pow_le_pow_of_le_one hq.le hu hd.2).trans (tiny_inv ht))

lemma jump_top {d δ n : ℕ} {t : ℝ} (ht : Here t) (i : ℕ) (hi : i ≤ n) :
    |t⁻¹ * pvec (jump d δ) t i - pvec (jump d δ) t (i+1)| ≤ t^(n+1+δ) := by
  have ht0 := ht.pos
  rw [pvec,pvec,abs_sub_le_iff]
  constructor
  · apply (sub_le_self _ (pow_nonneg ht0.le _)).trans
    apply (mul_le_of_le_one_left (pow_nonneg ht0.le _) (inv_lt_one_of_one_lt₀ ht.one).le).trans
    exact pow_le_pow_right₀ ht.one.le (by unfold jump;split <;> omega)
  · apply (sub_le_self _ (by positivity)).trans
    exact pow_le_pow_right₀ ht.one.le (by unfold jump;split <;> omega)

-- Two inequalities with a certified splice error.
lemma loss_bound {t w e : ℝ} {n d δ peak : ℕ} (ht : Here t)
    (hw : 0 ≤ w) (hs : w*t^(n+δ) ≤ (peak:ℝ)+2) (hd : δ = 0 ∨ 81 ≤ d)
    (he : |e| = 1) (p : ℕ → ℝ) :
    |w*t*testF n t e p (pvec (jump d δ) t)*testF n t e p (pvec (jump d δ) t⁻¹)| ≤
      8*tiny d n*((peak:ℝ)+2)*normP n p*n := by
  have ht0 := ht.pos
  have hn := oneNorm_nonneg n p
  have htin := tiny_pos d n
  have a : |testF n t e p (pvec (jump d δ) t)| ≤ 2*t^(n+1+δ)*oneNorm n p :=
    test_bound he (jump_top ht) p
  have b := test_bound he (jump_bottom (n:=n) hd ht) p
  have hwt : w*t*t^(n+1+δ) ≤ 2*((peak:ℝ)+2) := by
    rw [show n+1+δ=n+δ+1 by omega,pow_succ,show w*t*(t^(n+δ)*t) = t^2*(w*t^(n+δ)) by ring]
    exact mul_le_mul (by nlinarith [ht.2] : t^2 ≤ 2) hs (by positivity) (by norm_num)
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hw ht0.le)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left a (mul_nonneg hw ht0.le)) b
    (abs_nonneg _) (by positivity)).trans
  calc
    _ = 4*tiny d n*(w*t*t^(n+1+δ))*oneNorm n p^2 := by ring
    _ ≤ 4*tiny d n*(2*((peak:ℝ)+2))*(n * normP n p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hwt (by positivity)) (oneNorm_sq n p)
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

abbrev realSeq (a : ℕ → ℕ) := fun i => (a i:ℝ)

lemma margin {t e : ℝ} {n d δ peak m : ℕ} {a : ℕ → ℕ} (ht : Here t) (u : Mass t)
    (ha : ∀ i, u.A i = (a i:ℝ)) (h : Cut a m d δ)
    (hn : 1 ≤ n) (hnd : d ≤ 80 ∨ n+1 < 2*d)
    (hp : ∀ i ≤ n, short a d δ i ≤ peak) (he : |e| = 1) (p : ℕ → ℝ) :
    let b := realB t (realSeq (short a d δ))
    0 ≤ Uq n p b + e*Rq n p b + 8*tiny d n*((peak:ℝ)+2)*normP n p*n := by
  have eq : e*e=1 := by rw [←sq, ←sq_abs,he];norm_num
  have hb (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) :
      gram u.A (jump d δ) i j = realSeq (short a d δ) (rad i j) := by
    rw [gram,ha,h.radial hi hj hnd]
  have psd := u.psd ht (jump d δ) (testF n t e p)
  rw [bil_test ht eq hb] at psd
  have hw : u.w (tr t) * t^(n+δ) ≤ (peak:ℝ) + 2 := by
    have pp := hp n le_rfl
    rw [h.shifted hn] at pp
    have le := u.lowerA ht (n+δ)
    rw [ha] at le
    exact le.trans (by gcongr)
  have hbnd := (abs_le.mp (loss_bound (d:=d) ht u.gain.le hw h.late he p)).1
  have ht0 := ht.pos
  have pos := mul_le_mul_of_nonneg_left psd ht0.le
  rw [←mul_assoc t (2*t⁻¹),show t*(2*t⁻¹) = 2 by field_simp] at pos
  dsimp only
  linarith only [pos,hbnd]

-- Integer approximation and its full error allowance.
def goodLam (t : ℝ) (lam : ℕ) := 2*Q ≤ lam ∧ lam ≤ 3*Q ∧ |(Q:ℝ)*tr t - lam| ≤ 1

lemma approx_sum {n peak lam : ℕ} {t : ℝ} {a : ℕ → ℕ} (hl : goodLam t lam)
    (hp : ∀ i ≤ n, a i ≤ peak) (p : ℕ → ℝ) (k : ℕ → ℕ → ℕ)
    (hk : ∀ i < n, ∀ j < n, k i j ≤ n) :
    |(Q:ℝ)*(∑ i ∈ range n, ∑ j ∈ range n, p i*p j * realB t (realSeq a) (k i j)) -
    ∑ i ∈ range n, ∑ j ∈ range n, p i*p j * (form lam a (k i j) : ℝ)| ≤
    peak * normP n p * n := by
  have local_ (l : ℕ) (hle : l ≤ n) :
      |(Q:ℝ)*realB t (realSeq a) l - (form lam a l:ℝ)| ≤ peak := by
    have eq : (Q:ℝ)*realB t (realSeq a) l - (form lam a l:ℝ) =
        ((Q:ℝ)*tr t-lam)*a l := by
      simp only [realB,form,realSeq,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add]
      ring
    rw [eq,abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hl.2.2 (by positivity : 0 ≤ (a l:ℝ))).trans
      (by rw [one_mul];exact_mod_cast hp _ hle)
  calc
    _ ≤ oneNorm n p ^ 2 * peak := by
      rw [oneNorm,sq,sum_mul_sum]
      simp only [mul_sum,sum_mul,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro i hi
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro j hj
      rw [mul_left_comm (Q:ℝ),←mul_sub,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (local_ _ (hk i (mem_range.mp hi) j (mem_range.mp hj)))
        (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (oneNorm_sq n p) (Nat.cast_nonneg peak)).trans_eq
      (by ring)

lemma extra_le (d n peak : ℕ) :
    (Q:ℝ)*(8*tiny d n*((peak:ℝ)+2)) ≤ extra (deviation d n) n peak := by
  unfold tiny
  split
  next h =>
    have he : (decide (81 ≤ n+1) &&
        (deviation d n == 0 || decide (81 ≤ deviation d n))) = true := by
      rw [Bool.and_eq_true_iff,Bool.or_eq_true_iff]
      refine ⟨decide_eq_true h.2,?_⟩
      rw [deviation]
      split
      · exact Or.inr (decide_eq_true h.1)
      · exact Or.inl rfl
    rw [extra,if_pos he]
    unfold Q
    push_cast
    norm_num
    linarith
  · simp

def liftZ (p : ℕ → ℤ) (i : ℕ) := (p i:ℝ)

lemma margin_int {n d δ peak m lam : ℕ} {a : ℕ → ℕ} {t e : ℝ} (ht : Here t) (u : Mass t)
    (ha : ∀ i, u.A i = (a i:ℝ)) (h : Cut a m d δ) (hl : goodLam t lam)
    (hn : 1 ≤ n) (hnd : d ≤ 80 ∨ n+1 < 2*d) (hp : ∀ i ≤ n, short a d δ i ≤ peak)
    (he : |e| = 1) (p : ℕ → ℝ) :
    let b := liftZ (form lam (short a d δ))
    0 ≤ Uq n p b + e*Rq n p b + (delta (deviation d n) n peak:ℝ) * normP n p * n := by
  let c := realB t (realSeq (short a d δ))
  let b := liftZ (form lam (short a d δ))
  have h1 : |Q * Uq n p c - Uq n p b| ≤ peak * normP n p * n :=
    approx_sum hl hp p rad (by intro i hi j hj;unfold rad;omega)
  have h2 : |e*(Q * Rq n p c - Rq n p b)| ≤ peak * normP n p * n := by
    rw [abs_mul,he,one_mul]
    exact approx_sum hl hp p (fun i j => rad n (i+j)) (by intro i hi j hj;unfold rad;omega)
  have hx := mul_le_mul_of_nonneg_left (margin ht u ha h hn hnd hp he p) (Nat.cast_nonneg Q)
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (extra_le d n peak)
    (norm_nonneg n p)) (Nat.cast_nonneg (α:=ℝ) n)
  change 0 ≤ Uq n p b + e*Rq n p b + (delta (deviation d n) n peak:ℝ) * normP n p * n
  rw [delta,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [c] at h1 h2
  linarith only [hz,hx,(abs_le.mp h1).2,(abs_le.mp h2).2]

-- The first search forces a long initial string of zeros.
lemma possible_of {m d δ lam : ℕ} {a : ℕ → ℕ} {t : ℝ} (ht : Here t) (u : Mass t)
    (ha : ∀ i, u.A i = (a i:ℝ)) (h : Cut a m d δ) (hl : goodLam t lam)
    (hm : m ≤ 66) : Possible lam m d (short a d δ) := by
  refine ⟨hl.1,hl.2.1,h.mp,hm,h.dp,h.db,h.head.1,h.head.2,h.old_zero,h.start,h.prior,
    h.differs,h.last,h.twice,?_⟩
  intro n peak hn hnd hp p
  let b := form lam (short a d δ)
  let g := delta (deviation d n) n peak
  have tw (e : ℝ) (he : |e|=1) : 0 ≤ ((Uq n p b:ℤ):ℝ) + e * ((Rq n p b:ℤ):ℝ) +
      (g:ℝ)*((normP n p:ℤ):ℝ)*n := by
    have z := margin_int ht u ha h hl hn hnd hp he (liftZ p)
    simpa only [Uq,Rq,b,g,normP,liftZ,Int.cast_sum,Int.cast_mul] using z
  have hw : |((Rq n p b:ℤ):ℝ)| ≤ ((Uq n p b:ℤ):ℝ)+(g:ℝ)*((normP n p:ℤ):ℝ)*n := by
    rw [abs_le]
    constructor <;> linarith [tw 1 (by norm_num),tw (-1) (by norm_num)]
  change |Rq n p b| ≤ Uq n p b + (g:ℤ)*normP n p*n
  exact_mod_cast hw

def Early (lam : ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 2*horizon lam → Complete lam m 0 (2^40)

theorem initial_band {t : ℝ} (u : Mass t) (ht : Here t) (hu : u.Best) {lam : ℕ}
    (hl : goodLam t lam) (he : Early lam) :
    ∃ a : ℕ → ℕ, (∀ i, u.A i = (a i:ℝ)) ∧ Raw a ∧ ∀ i, 1 ≤ i → i ≤ 2*horizon lam → a i = 0 := by
  obtain ⟨a,ha⟩ := u.convert_nat ht hu
  have hh := raw_of u ht hu ha
  obtain ⟨m,hm⟩ := hh.initial
  refine ⟨a,ha,hh,fun i hi hle => hm.below i hi ?_⟩
  by_contra! hsmall
  have mb := hsmall.trans hle
  have mc : m ≤ 66 := by have := span_hor lam;omega
  obtain ⟨d,δ,h⟩ := hm.cut hh mc
  exact (possible_of ht u ha h hl mc).no_way (he m hm.mp mb)

-- Reverse blocks of 64 digits by swapping halves at six scales.
def lane (x i : ℕ) := (x >>> (i*K)) % B

def stripe (j : ℕ) := block 64 / ((1 <<< (j*K))+1)

def flipI (j i : ℕ) := if i%(2*j) < j then i+j else i-j

def stripeOK (j i : ℕ) : Bool :=
  if i%(2*j) < j then decide (lane (stripe j) i = B-1 ∧
    (i < j ∨ lane (stripe j) (i-j) = 0) ∧ i+j < 64)
  else decide (lane (stripe j) i = 0 ∧ j ≤ i ∧ lane (stripe j) (i-j) = B-1)

def iperm (i : ℕ) := flipI 1 (flipI 2 (flipI 4 (flipI 8 (flipI 16 (flipI 32 i)))))

lemma stripes : ∀ i : Fin 64, stripeOK 1 i = true ∧ stripeOK 2 i = true ∧
    stripeOK 4 i = true ∧ stripeOK 8 i = true ∧ stripeOK 16 i = true ∧
    stripeOK 32 i = true ∧ iperm i = 63-i.val := by decide +kernel

lemma bit_lane (x i : ℕ) {k : ℕ} (hk : k < K) :
    (lane x i).testBit k = x.testBit (i*K+k) := by
  rw [lane,B,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight]

lemma flip_bounds {j i : ℕ} (hi : i < 64) (h : stripeOK j i = true) : flipI j i < 64 := by
  unfold flipI stripeOK at *
  split
  next h1 => rw [if_pos h1,decide_eq_true_eq] at h;omega
  · omega

lemma flip_lane {j i : ℕ} (h : stripeOK j i = true) (x : ℕ) :
    lane (flipHalf j x) i = lane x (flipI j i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < K
  · rw [bit_lane _ _ hk,bit_lane _ _ hk,flipHalf,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight]
    change ((_ && (_ && (stripe j).testBit _)) || (_ && (stripe j).testBit _)) = _
    rw [← bit_lane (stripe j) i hk, flipI]
    unfold stripeOK at h
    split
    next h1 =>
      rw [if_pos h1,decide_eq_true_eq] at h
      rw [h.1, B,Nat.testBit_two_pow_sub_one,decide_eq_true hk,Bool.and_true]
      have eq : j*K+(i*K+k)=(i+j)*K+k := by ring
      rw [eq]
      rcases h.2.1 with h'|h'
      · rw [decide_eq_false (by unfold K at *;omega : ¬i*K+k ≥ j*K)]
        simp
      · by_cases hij : i < j
        · rw [decide_eq_false (by unfold K at *;omega : ¬i*K+k ≥ j*K)]
          simp
        · rw [show i*K+k-j*K=(i-j)*K+k by unfold K;omega,←bit_lane (stripe j) _ hk,h']
          simp
    next h1 =>
      rw [if_neg h1,decide_eq_true_eq] at h
      obtain ⟨h0,h1,h2⟩ := h
      rw [h0,decide_eq_true (by unfold K;omega : i*K+k ≥ j*K),
        show i*K+k-j*K=(i-j)*K+k by unfold K;omega,←bit_lane (stripe j) _ hk,h2]
      simp [B,Nat.testBit_two_pow_sub_one,hk]
  · simp only [lane,B,Nat.testBit_mod_two_pow,decide_eq_false hk,Bool.false_and]

-- The two vectors used for the second search have the required form.
lemma reflect_lane (x : ℕ) {i : ℕ} (hi : i < 64) :
    lane (reflect64 x) i = lane x (63-i) := by
  have h32 := (stripes ⟨i,hi⟩).2.2.2.2.2.1
  have a32 := flip_bounds hi h32
  have h16 := (stripes ⟨_,a32⟩).2.2.2.2.1
  have a16 := flip_bounds a32 h16
  have h8 := (stripes ⟨_,a16⟩).2.2.2.1
  have a8 := flip_bounds a16 h8
  have h4 := (stripes ⟨_,a8⟩).2.2.1
  have a4 := flip_bounds a8 h4
  have h2 := (stripes ⟨_,a4⟩).2.1
  have a2 := flip_bounds a4 h2
  have h1 := (stripes ⟨_,a2⟩).1
  rw [reflect64,flip_lane h32,flip_lane h16,flip_lane h8,flip_lane h4,flip_lane h2,flip_lane h1]
  exact congrArg (lane x) (stripes ⟨i,hi⟩).2.2.2.2.2.2

lemma block_id (l : ℕ) : block l = B^l-1 := by
  rw [block,Nat.shiftLeft_eq,one_mul,mul_comm l K,pow_mul,B]

lemma unmask (x l : ℕ) : x &&& block l = x % B^l := by
  rw [block_id,B,←pow_mul,Nat.and_two_pow_sub_one_eq_mod]

lemma lane_mod {i l : ℕ} (x : ℕ) (hi : i < l) : lane (x % B^l) i = lane x i := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < K
  · rw [bit_lane _ _ hk,bit_lane _ _ hk,B,←pow_mul,Nat.testBit_mod_two_pow,
      decide_eq_true (by unfold K at *;omega), Bool.true_and]
  · simp only [lane,B,Nat.testBit_mod_two_pow,decide_eq_false hk,Bool.false_and]

lemma rev_lane {i l : ℕ} (x : ℕ) (hi : i < l) (hl : l ≤ 64) :
    lane (revD l x) i = lane x (l-1-i) := by
  rw [revD,unmask,lane_mod _ hi,lane,←Nat.shiftRight_add,←add_mul]
  change lane (reflect64 x) (64-l+i) = _
  rw [reflect_lane _ (by omega), show 63-(64-l+i) = l-1-i by omega]

lemma repeat_eq (l : ℕ) : repeat1 l = unitBox l := by
  have eq : block l = unitBox l * (B-1) := by
    rw [block_id]
    induction l with
    | zero => simp [unitBox,box]
    | succ l ih =>
      have h : 1 ≤ B^l := Nat.one_le_pow _ _ (by decide)
      have b : 0 < B := by decide
      have hx : B ≤ B^l * B := Nat.le_mul_of_pos_left _ h
      rw [← plusUnit,add_mul,mul_right_comm _ B,← ih,pow_succ,one_mul,Nat.sub_mul]
      omega
  rw [repeat1,eq,Nat.mul_div_cancel _ (by decide : 0 < B-1)]

lemma clean_spec {l : ℕ} (hl : 1 ≤ l) (ht : l ≤ 64) (x : ℕ) :
    validP l (clean l x) (revD l (clean l x)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let g := fun i => lane (x >>> K) i &&& (2*H-1)
  let p := fun i => if i = 0 then S+H else g (i-1)
  have mask (i : ℕ) (_ : i < m) : (fun _ : ℕ => (2*H-1)*1) i < 2^K := by dsimp;decide
  have hp (i) (_ : i < m+1) : p i < 2*H := by
    unfold p
    split
    · decide
    · exact Nat.and_le_right.trans_lt (by decide : 2*H-1 < 2*H)
  have eq : clean (m+1) x = box K (m+1) p := by
    rw [clean,Nat.add_sub_cancel,repeat_eq,unitBox,box_scale,box_cons,add_comm]
    have hh : (x >>> K) &&& box K m (fun _ => (2*H-1)*1) = box K m g := by
      apply of_boxDigits (Nat.and_le_right.trans_lt (box_lt mask))
      intro i hi
      rw [←Nat.shiftRight_eq_div_pow,and_shift,Nat.and_mod_two_pow]
      have h := box_read mask hi
      rw [← Nat.shiftRight_eq_div_pow] at h
      rw [h,mul_one,mul_comm K i]
      rfl
    rw [hh,Nat.shiftLeft_eq,mul_comm]
    simp [p]
  refine ⟨p,by simp [p],hp,eq,?_⟩
  apply of_boxDigits (by rw [revD,unmask];exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < B)))
  intro i hi
  rw [← Nat.shiftRight_eq_div_pow,mul_comm K i]
  change lane (revD _ _) i = _
  rw [rev_lane _ hi (by omega),eq,lane,Nat.shiftRight_eq_div_pow,mul_comm _ K]
  exact box_read (fun i hi => (hp i hi).trans (by decide : 2*H < 2^K)) (by omega)

-- Terms within and across the two blocks.
lemma unc_enc (l : ℕ) (p : ℕ → ℕ) :
    (unc l (box K l p) : ℤ) = enc l (coeff p) + bb^(2*l) := by
  rw [unc,repeat_eq]; exact adjEnc _ _

def adjP {R : Type} [CommRing R] (l : ℕ) (p : ℕ → R) :=
  ∑ i ∈ range l, if 0 < i then p i * p (i-1) else 0

lemma align_adj {p : ℕ → ℤ} {l : ℕ} {P : ℤ} (hp : ∀ i < l, |p i| ≤ P) (hP : 0 ≤ P) :
    Align l (enc l p * enc l (revP l p)) (adjP l p) (l*(P*(2*P))) := by
  convert encTwo l hP hp (revBound hp) using 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  by_cases h : 0 < i
  · rw [if_pos h,pick,if_pos (by omega),revP,show l-1-(l-i) = i-1 by omega]
  · rw [if_neg h,pick,if_neg (by omega),mul_zero]

def strip (n w : ℕ) (b : ℕ → ℤ) := (w:ℤ) = enc n b + bb^(n+1)

def hankPart (n l : ℕ) (p b : ℕ → ℤ) :=
  ∑ i ∈ range l, ∑ j ∈ range l, p i * p j * pick (i+j) n n b

lemma align_strip {n l w : ℕ} {p b : ℕ → ℤ} (hn : n < 2*l) (hw : strip n w b)
    (hp : ∀ i < l, |p i| ≤ H) (hb : ∀ i < n, |b i| ≤ 8*Q) :
    Align n ((enc l p + bb^(2*l))*(enc l p + bb^(2*l))*w)
      (hankPart n l p b) (l*(l*(H*(H:ℤ)*(2*(8*(Q:ℤ)))))) := by
  apply (encThree n (by positivity) hp hp hb).congr
  rw [hw]
  let x := enc l p
  let z := enc n b
  rw [show (x+bb^(2*l))*(x+bb^(2*l))*(z+bb^(n+1)) - x*x*z =
      bb^(2*l)*((x+x+bb^(2*l))*z)+bb^(n+1)*((x+bb^(2*l))*(x+bb^(2*l))) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _) (dvd_mul_right _ _)

lemma side_outputs {l n w : ℕ} {b : ℕ → ℤ} {p : ℕ → ℕ}
    (hl : 1 < l) (hm : l ≤ 64) (hn : n < 2*l)
    (hw : strip n w b) (hp : ∀ i < l, p i < 2*H) (hb : ∀ i < n, |b i| ≤ 8*Q) :
    let u := unc l (box K l p)
    let v := unc l (box K l (revP l p))
    (boundN (u*v) ((l-1)*K):ℤ) = normP l (coeff p) ∧
    (digit (u*v) (l*K):ℤ) = adjP l (coeff p) + (B/2:ℕ) ∧
    ((if n == 0 then B/2 else digit (u*u*w) (n*K):ℕ):ℤ) =
      hankPart n l (coeff p) b + (B/2:ℕ) := by
  let u := unc l (box K l p)
  let v := unc l (box K l (revP l p))
  have he : ((u*v:ℕ):ℤ) = (enc l (coeff p)+bb^(2*l)) *
       (enc l (revP l (coeff p))+bb^(2*l)) := by
    rw [Nat.cast_mul,show u = _ from rfl,unc_enc,show v = _ from rfl,unc_enc];rfl
  have e : (l:ℤ)*(H*(2*(H:ℤ)))*2 < bb := by unfold H bb B K;omega
  refine ⟨?_,?_,?_⟩
  · apply Align.decodeN _ e (by omega) (norm_nonneg ..)
    rw [he]
    exact (alignNorm (signedBound hp) (Nat.cast_nonneg H)).pair (by omega)
  · apply Align.decode _ e (by omega)
    rw [he]
    exact (align_adj (signedBound hp) (Nat.cast_nonneg H)).pair (by omega)
  · by_cases h0 : n = 0
    · subst n
      have eq (i : ℕ) : pick i 0 0 b = 0 := if_neg (by omega)
      simp [hankPart,eq]
    · rw [if_neg (mt beq_iff_eq.mp h0)]
      apply Align.decode _ (tinyErr (by omega : l ≤ 230)) (by omega)
      rw [Nat.cast_mul,Nat.cast_mul,unc_enc]
      exact align_strip hn hw (signedBound hp) hb

-- Extract both sides of the next-moment tests.
def angleSign {R : Type} [CommRing R] (e : Bool) : R := if e then 1 else -1

def tally (v : ℕ × ℕ) : ℤ := (v.1:ℤ) - v.2

def price (lam peak l : ℕ) (p : ℕ → ℤ) : ℤ :=
  2*(lam:ℤ)*normP l p - 4*Q*adjP l p + ((peak:ℤ)+2)*l*normP l p

lemma side_cost {l n w x : ℕ} {b : ℕ → ℤ} (lam peak : ℕ) (e : Bool)
    (hl : 1 < l) (hm : l ≤ 64) (hn : n < 2*l) (hw : strip n w b)
    (hp : validP l x (revD l x)) (hb : ∀ i < n, |b i| ≤ 8*Q) :
    ∃ p : ℕ → ℤ, p 0 = S ∧ tally (side l n lam peak w x e) =
      price lam peak l p + angleSign e * hankPart n l p b := by
  obtain ⟨p,hp,hq,rfl,hv⟩ := hp
  have pc : coeff p 0 = S := by simp [coeff,hp]
  refine ⟨coeff p,pc,?_⟩
  obtain ⟨h1,h2,h3⟩ := side_outputs hl hm hn hw hq hb
  change revD l (box K l p) = box K l (revP l p) at hv
  cases e <;> simp only [tally,side,hv,price,angleSign,if_true,Bool.false_eq_true,if_false,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h1,h2,h3] <;> ring

def hank {R : Type} [CommRing R] (n l : ℕ) (p b : ℕ → R) :=
  ∑ i ∈ range l, ∑ j ∈ range l, p i*p j * (if i+j ≤ n then b (n-(i+j)) else 0)

lemma hank_total (n : ℕ) {l : ℕ} (hl : 0 < l) (p b : ℕ → ℤ) :
    hank n l p b = hankPart n l p b + p 0*p 0*b n := by
  rw [← sub_eq_iff_eq_add',hank,hankPart,← sum_sub_distrib,sum_eq_single_of_mem 0 (mem_range.mpr hl)]
  · rw [← sum_sub_distrib,sum_eq_single_of_mem 0 (mem_range.mpr hl)]
    · simp [pick]
    · intro j _ hj
      simp only [pick,show (0+j ≤ n ∧ n < 0+j+n) ↔ (0+j ≤ n) by omega, sub_self]
  · intro i _ hi
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro j _
    simp only [pick,show (i+j ≤ n ∧ n < i+j+n) ↔ (i+j ≤ n) by omega]

def prev (a : ℕ → ℕ) (n : ℕ) := if 0 < n then a (n-1) else 0
def bal (lam : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  (prev a n:ℤ)*lam - (Q:ℤ)*((prev (prev a) n:ℤ) + a n)

lemma next_strip {n w y : ℕ} {b : ℕ → ℤ} (hw : strip n w b) (hy : (y:ℤ) = b n + 8*Q) :
    strip (n+1) (tailStep n w y) b := by
  have h : B + 8*Q ≤ B*B := by decide
  rw [strip,tailStep,Nat.shiftLeft_eq,mul_comm n K,pow_mul]
  change ((w+(B*B+y-B-8*Q)*B^n : ℕ):ℤ) = _
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),hw,enc_end]
  push_cast
  rw [hy,pow_succ,pow_succ]
  unfold bb
  ring

-- Constraints after the last gap.
structure TailOK (lam : ℕ) (a : ℕ → ℕ) : Prop where
  lam_le : 3*lam ≤ 7*Q
  first : 1 ≤ a 0
  often : ∀ i, ∃ j, i ≤ j ∧ j < i+horizon lam ∧ 1 ≤ a j
  pay : ∀ n peak l, n ≤ 3*horizon lam → 1 ≤ l → 2*l ≤ n+horizon lam → (∀ i < n, a i ≤ peak) →
    ∀ (p : ℕ → ℤ) (e : Bool), 0 ≤ price lam peak l p + angleSign e * hank n l p (bal lam a)

def Silent (a : ℕ → ℕ) (n g : ℕ) : Prop :=
  g ≤ n ∧ ∀ i < n, n ≤ i+g → a i = 0

lemma next_silent {a : ℕ → ℕ} {n g : ℕ} (hs : Silent a n g) :
    Silent a (n+1) (if a n == 0 then g+1 else 0) := by
  obtain ⟨hg,hi⟩ := hs
  simp only [Silent,beq_iff_eq]
  split
  · refine ⟨by omega,fun i hl hu => ?_⟩
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with rfl|h
    · assumption
    · exact hi _ h (by omega)
  · exact ⟨by omega,by intro i hi;omega⟩

namespace TailOK
variable {a : ℕ → ℕ} {lam n g w peak l : ℕ}

lemma end_gap (h : TailOK lam a) (hs : Silent a n g) :
    (if n == 0 || g == horizon lam - 1 then 1 else 0) ≤ a n := by
  have hspan := span_hor lam
  simp only [Bool.or_eq_true_iff,beq_iff_eq]
  split
  next h' =>
    rcases h' with rfl | rfl
    · exact h.first
    · obtain ⟨hg,hz⟩ := hs
      obtain ⟨j,hj,ht,hp⟩ := h.often (n-(horizon lam-1))
      by_cases hjn : j = n
      · subst j;exact hp
      · rw [hz _ (by omega) (by omega)] at hp
        omega
  · omega

lemma cap (h : TailOK lam a) (hn : n ≤ 3*horizon lam) (hp : ∀ i < n, a i ≤ peak)
    (hs : peak < 2^32) : |bal lam a n| ≤ 5*Q := by
  have hspan := span_hor lam
  have ha := h.pay n peak 1 hn le_rfl (by omega) hp (fun _ => 1) true
  have hb := h.pay n peak 1 hn le_rfl (by omega) hp (fun _ => 1) false
  have hle := h.lam_le
  simp [price,normP,adjP,hank,angleSign] at ha hb
  rw [abs_le]
  unfold Q at *
  omega

lemma priced (h : TailOK lam a) (hn : n ≤ 3*horizon lam) (hl : 1 < l) (hlt : n < 2*l) (hm : 2*l ≤ n+horizon lam)
    (hp : ∀ i < n, a i ≤ peak) (hw : strip n w (bal lam a))
    (hb : ∀ i < n, |bal lam a i| ≤ 8*Q) (r ar x : ℕ) (e : Bool) :
    0 ≤ tally (side l n lam peak w (tryVec l r ar x e) e)
      + angleSign e*((S:ℤ)*S*bal lam a n) := by
  have hspan := span_hor lam
  have hv : validP l (tryVec l r ar x e) (revD l (tryVec l r ar x e)) := by
    rw [tryVec,smooth]
    exact clean_spec (by omega) (by omega) _
  obtain ⟨p,h0,eq⟩ := side_cost lam peak e hl (by omega) (by omega) hw hv hb
  have hgood := h.pay n peak l hn (by omega) hm hp p e
  rw [hank_total n (by omega),h0] at hgood
  rw [eq,add_assoc,←mul_add]
  exact hgood
end TailOK

-- Arithmetic bounds for the second search.
def minFar (lam g n h a : ℕ) (v : ℕ × ℕ) :=
  max (if n == 0 || g == horizon lam - 1 then 1 else 0)
    (max (((h <<< 34)+v.2+D-1-v.1-(a <<< 82)) >>> 82) ((h+Q-1-5*Q-(a <<< 48)) >>> 48))

def maxFar (h a : ℕ) (v : ℕ × ℕ) :=
  min (((h <<< 34)+v.1+D-v.2-(a <<< 82)) >>> 82) ((h+6*Q-(a <<< 48)) >>> 48)

def testSide (l n lam peak w r ar x : ℕ) (e : Bool) :=
  side l n lam peak w (tryVec l r ar x e) e

lemma tally_bounds (a b z : ℕ) (p q : ℕ × ℕ)
    (xp : 0 ≤ tally p + angleSign true*((S:ℤ)*S*((b:ℤ)-Q*((a:ℤ)+z))))
    (yq : 0 ≤ tally q + angleSign false*((S:ℤ)*S*((b:ℤ)-Q*((a:ℤ)+z))))
    (ha : -(5*(Q:ℤ)) ≤ (b:ℤ)-Q*((a:ℤ)+z) ∧ (b:ℤ)-Q*((a:ℤ)+z) ≤ 5*Q) :
    max (((b <<< 34)+q.2+D-1-q.1-(a <<< 82)) >>> 82) ((b+Q-1-5*Q-(a <<< 48)) >>> 48) ≤ z ∧
    z < maxFar b a p := by
  simp only [maxFar,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,tally,angleSign,if_true,
      Bool.false_eq_true,if_false,Q,S,D] at xp yq ha ⊢
  constructor <;> omega

lemma TailOK.cuts {lam n peak g w : ℕ} {a : ℕ → ℕ} (h : TailOK lam a)
    (hn : n ≤ 3*horizon lam) (hp : ∀ i < n, a i ≤ peak) (hc : peak < 2^32) (hs : Silent a n g)
    (hw : strip n w (bal lam a)) (hb : ∀ i < n, |bal lam a i| ≤ 8*Q) (r ar x y : ℕ) :
    let l := (n+horizon lam)/2
    let b := prev a n * lam
    let c := prev (prev a) n
    minFar lam g n b c (testSide l n lam peak w r ar y false) ≤ a n ∧
      a n < maxFar b c (testSide l n lam peak w r ar x true) := by
  have hspan := span_hor lam
  let l := (n+horizon lam)/2
  let p := testSide l n lam peak w r ar x true
  let q := testSide l n lam peak w r ar y false
  have xp : 0 ≤ tally p + angleSign true*((S:ℤ)*S*bal lam a n) :=
    h.priced hn (by unfold l;omega) (by unfold l;omega) (by unfold l;omega) hp hw hb r ar x true
  have yq : 0 ≤ tally q + angleSign false*((S:ℤ)*S*bal lam a n) :=
    h.priced hn (by unfold l;omega) (by unfold l;omega) (by unfold l;omega) hp hw hb r ar y false
  have hc' := abs_le.mp (h.cap hn hp hc)
  let b := prev a n * lam
  have be : (prev a n:ℤ)*lam = (b:ℤ) := by simp [b]
  change minFar lam g n b _ q ≤ a n ∧ a n < maxFar b _ p
  rw [bal,be] at xp yq hc'
  have t := tally_bounds (prev (prev a) n) b (a n) p q xp yq hc'
  exact ⟨max_le (h.end_gap hs) t.1,t.2⟩

lemma TailOK.new_strip {lam n peak w : ℕ} {a : ℕ → ℕ} (h : TailOK lam a)
    (hn : n ≤ 3*horizon lam) (hp : ∀ i < n, a i ≤ peak) (hc : peak < 2^32) (hw : strip n w (bal lam a)) :
    strip (n+1) (tailStep n w (prev a n * lam + 8*Q - ((prev (prev a) n+a n) <<< 48)))
      (bal lam a) := by
  apply next_strip hw
  have hh := abs_le.mp (h.cap hn hp hc)
  have he : (prev a n:ℤ)*lam = ((prev a n * lam:ℕ):ℤ) := by rw [Nat.cast_mul]
  rw [bal,he] at hh ⊢
  rw [Nat.shiftLeft_eq]
  unfold Q at *
  omega

-- Intervals for the second search are selected by the initial residues modulo four.
def pastTag (a : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => newTag n (pastTag a n) (a n)

lemma tag_one (a : ℕ → ℕ) (n : ℕ) :
    pastTag a n ≤ pastTag a (n+1) ∧ pastTag a (n+1) + (1 <<< ntag (n+1))
      ≤ pastTag a n + (1 <<< ntag n) := by
  rw [pastTag,newTag]
  split
  · have h : ntag n = ntag (n+1)+2 := by unfold ntag;omega
    rw [h]
    simp only [Nat.shiftLeft_eq,one_mul,pow_add]
    have ht := Nat.mul_le_mul_right (2 ^ ntag (n+1)) (show a n % 4 ≤ 3 by omega)
    omega
  · rw [show ntag (n+1) = ntag n by unfold ntag; omega]
    exact ⟨le_rfl,le_rfl⟩

lemma tag_chain {n j : ℕ} (a : ℕ → ℕ) (hj : n ≤ j) :
    pastTag a n ≤ pastTag a j ∧ pastTag a j + (1 <<< ntag j)
      ≤ pastTag a n + (1 <<< ntag n) := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j _ ih =>
    have h := tag_one a j
    exact ⟨ih.1.trans h.1,h.2.trans ih.2⟩

lemma tag_kept {n l r : ℕ} {a : ℕ → ℕ} (hn : n ≤ 93) (hl : l ≤ pastTag a 93)
    (hr : pastTag a 93 < r) : offPart n (pastTag a n) l r = false := by
  obtain ⟨lo,hi⟩ := tag_chain a hn
  have hh : 1 <<< ntag 93 = 1 := by decide
  rw [hh] at hi
  rw [offPart,Bool.or_eq_false_iff]
  exact ⟨decide_eq_false (by omega),decide_eq_false (by omega)⟩

lemma tag_all (a : ℕ → ℕ) : pastTag a 93 < 2^126 := by
  have h := (tag_chain a (by decide : 0 ≤ 93)).2
  rw [show 1 <<< ntag 93 = 1 by decide, show pastTag a 0 = 0 by rfl, show 1 <<< ntag 0 = 2^126 by decide] at h
  omega

-- An admissible continuation must be inspected.
def proposal (p q : ℕ × ℕ) (h a z : ℕ) :=
  let den := p.1+q.1-p.2-q.2
  min (2*S) (((q.1+D*(z+a)-q.2-(h <<< 34))*(2*S)+den/2)/den)

def descend (lam r lo hi fuel n g a b peak w ar x y tag z : ℕ) :=
  let l := (n+horizon lam)/2
  let p := tryVec l r ar x true
  let q := tryVec l r ar y false
  let h := b*lam
  let d := proposal (side l n lam peak w p true) (side l n lam peak w q false) h a z
  (z < 2^32 && search lam r lo hi fuel (n+1) (newTag n tag z)
     (if z == 0 then g+1 else 0) b z (max peak z)
     (tailStep n w (h+8*Q-((a+z) <<< 48))) (ar*B+z) (mix l p q d true) (mix l p q d false))

lemma tail_go {lam r lo hi fuel n g w peak ar x y : ℕ} {a : ℕ → ℕ}
    (h : TailOK lam a) (hl : lo ≤ pastTag a 93) (hr : pastTag a 93 < hi)
    (hn : n ≤ 3*horizon lam) (hp : ∀ i < n, a i ≤ peak) (hc : peak < 2^32) (hs : Silent a n g)
    (hw : strip n w (bal lam a)) (hb : ∀ i < n, |bal lam a i| ≤ 8*Q)
    (liveH : search lam r lo hi (fuel+1) n (pastTag a n) g (prev (prev a) n)
       (prev a n) peak w ar x y = true) :
    a n < 2^32 ∧ ∃ u v, search lam r lo hi fuel (n+1) (pastTag a (n+1))
      (if a n == 0 then g+1 else 0) (prev a n) (a n) (max peak (a n))
      (tailStep n w (prev a n*lam+8*Q-((prev (prev a) n+a n) <<< 48)))
      (ar*B+a n) u v = true := by
  have hspan := span_hor lam
  simp only [search,tag_kept (n:=n) (by omega) hl hr,Bool.false_eq_true,if_false] at liveH
  let l := (n+horizon lam)/2
  let left := minFar lam g n (prev a n*lam) (prev (prev a) n) (testSide l n lam peak w r ar y false)
  let right := maxFar (prev a n*lam) (prev (prev a) n) (testSide l n lam peak w r ar x true)
  let f := descend lam r lo hi fuel n g (prev (prev a) n) (prev a n) peak w ar x y (pastTag a n)
  have valid : left ≤ a n ∧ a n < right := h.cuts hn hp hc hs hw hb r ar x y
  change (decide (right-left ≤ 11) && upto (fun i => f (left+i)) (right-left)) = true at liveH
  have hz := upto_at (Bool.and_eq_true_iff.mp liveH).2
    (show a n-left < right-left from Nat.sub_lt_sub_right valid.1 valid.2)
  rw [Nat.add_sub_of_le valid.1] at hz
  simp only [f,descend,Bool.and_eq_true_iff,decide_eq_true_eq] at hz
  exact ⟨hz.1,_,_,hz.2⟩

-- A successful second search precludes such a continuation.
lemma tail_stop {lam r lo hi fuel n g w peak ar x y : ℕ} {a : ℕ → ℕ}
    (h : TailOK lam a) (hl : lo ≤ pastTag a 93) (hr : pastTag a 93 < hi)
    (hn : n+fuel ≤ 3*horizon lam+1) (hp : ∀ i < n, a i ≤ peak) (hc : peak < 2^32) (hs : Silent a n g)
    (hw : strip n w (bal lam a)) (hb : ∀ i < n, |bal lam a i| ≤ 8*Q)
    (liveH : search lam r lo hi fuel n (pastTag a n) g (prev (prev a) n)
       (prev a n) peak w ar x y = true) : False := by
  induction fuel generalizing n g w peak ar x y with
  | zero => simp [search] at liveH
  | succ k ih =>
    obtain ⟨safe,u,v,h'⟩ := tail_go h hl hr (by omega) hp hc hs hw hb liveH
    have np (i) (hi : i < n+1) : a i ≤ max peak (a n) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hh
      · exact le_max_right _ _
      · exact (hp _ hh).trans (le_max_left _ _)
    have nb (i) (hi : i < n+1) : |bal lam a i| ≤ 8*Q := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hh
      · exact (h.cap (by omega) hp hc).trans (by omega)
      · exact hb _ hh
    apply ih (ar:=ar*B+a n) (x:=u) (y:=v) (by omega) np (by omega) (next_silent hs)
      (h.new_strip (by omega) hp hc hw) nb
    have prev1 (b : ℕ → ℕ) : prev b (n+1) = b n := by simp [prev]
    rw [prev1,prev1]
    exact h'

theorem far_done {lam r : ℕ} {a : ℕ → ℕ} (h : TailOK lam a)
    (allparts : Checked lam r 0 (2^126)) : False := by
  obtain ⟨lo,hi,hl,hr,ok⟩ := allparts (pastTag a 93) (by omega) (tag_all a)
  let x := (r+(H*2^31+2^30)*repeat1 (horizon lam/2)) >>> 31
  apply tail_stop (r:=r) (fuel:=3*horizon lam+1) (n:=0) (g:=0) (w:=B) (peak:=0) (ar:=0)
    (x:=x) (y:=x) h hl hr (by omega) (by intro i hi;omega) (by decide) ⟨le_rfl,by simp⟩
    (by simp [strip,enc,bb]) (by intro i hi;omega)
  exact ok

-- Existence of the last gap and the indices in the off-diagonal block.
def post (a : ℕ → ℕ) (j i : ℕ) := a (j+i)

structure LastGap (a : ℕ → ℕ) (j G : ℕ) : Prop where
  wide : 20 ≤ G
  large : (2*G+1) ≤ j
  prior : ∀ i, j ≤ i+G → i < j → a i = 0
  first : 1 ≤ post a j 0
  often : ∀ i, ∃ k, i ≤ k ∧ k < i+G ∧ 1 ≤ post a j k

lemma choose_gap {G : ℕ} (hG : 20 ≤ G) {a : ℕ → ℕ} (ha : Raw a) (hz : ∀ i, 1 ≤ i → i ≤ 2*G → a i = 0) :
    ∃ j, LastGap a j G := by
  classical
  obtain ⟨n,hn⟩ := ha.big
  let gap := fun j => ∀ i, j ≤ i+G → i < j → a i = 0
  have st : gap (2*G+1) := fun i hi hl => hz _ (by omega) (by omega)
  have end_ (j : ℕ) (h : gap j) : j ≤ n+(2*G+1) := by
    by_contra! h'
    have := hn (j-1) (by omega)
    rw [h (j-1) (by omega) (by omega)] at this
    omega
  let j := Nat.findGreatest gap (n+(2*G+1))
  have hj : gap j := Nat.findGreatest_spec (by omega : (2*G+1) ≤ n+(2*G+1)) st
  have hl : (2*G+1) ≤ j := Nat.le_findGreatest (by omega : (2*G+1) ≤ n+(2*G+1)) st
  have maxj (i : ℕ) (h : gap i) : i ≤ j := Nat.le_findGreatest (end_ i h) h
  refine ⟨j,hG,hl,hj,?_,?_⟩
  · simp only [post,add_zero]
    by_contra! h
    have hs : gap (j+1) := by
      intro i hi hle
      by_cases eq : i = j
      · rw [eq];omega
      · exact hj _ (by omega) (by omega)
    have := maxj _ hs
    omega
  · intro i
    by_contra! h
    have hs : gap (j+i+G) := by
      intro k hk hle
      have hc := h (k-j) (by omega) (by omega)
      rw [post,show j+(k-j)=k by omega] at hc
      omega
    have := maxj _ hs
    omega

def rb (t : ℝ) (a : ℕ → ℕ) (n : ℕ) :=
  tr t * (prev a n:ℝ) - ((prev (prev a) n:ℝ) + a n)

lemma LastGap.prev1 {a : ℕ → ℕ} {j G : ℕ} (h : LastGap a j G) (k : ℕ) :
    a (j+k-1) = prev (post a j) k := by
  have hg := h.wide
  unfold prev
  split
  · rw [post,show j+(k-1)=j+k-1 by omega]
  · exact h.prior _ (by omega) (by have := h.large;omega)

lemma LastGap.prev2 {a : ℕ → ℕ} {j G : ℕ} (h : LastGap a j G) (k : ℕ) :
    a (j+k-2) = prev (prev (post a j)) k := by
  have hg := h.wide
  rw [prev]
  split
  · rw [← h.prev1,show j+(k-1)-1=j+k-2 by omega]
  · exact h.prior _ (by omega) (by have := h.large;omega)

lemma LastGap.entry {a : ℕ → ℕ} {j n l G : ℕ} (h : LastGap a j G)
    (t : ℝ) (hw : 2*l ≤ n+G) {x y : ℕ} (hx : x < l) (hy : y < l) :
    realB t (realSeq a) (rad (j+n-1) (x+y)) =
      if x+y ≤ n then rb t (post a j) (n-(x+y)) else 0 := by
  have hg := h.wide
  have hj := h.large
  rw [realB,realSeq,realSeq,realSeq]
  split
  · let k := n-(x+y)
    rw [show rad (j+n-1) (x+y) = j+k-1 by unfold k rad;omega,
      show rad (j+k-1) 1 = j+k-2 by unfold rad;omega, Nat.sub_add_cancel (by omega),
      h.prev1,h.prev2]
    rfl
  · rw [h.prior (rad (j+n-1) (x+y)) (by unfold rad;omega) (by unfold rad;omega),
        h.prior (rad (rad (j+n-1) (x+y)) 1) (by unfold rad;omega) (by unfold rad;omega),
        h.prior (rad (j+n-1) (x+y)+1) (by unfold rad;omega) (by unfold rad;omega)]
    simp

-- Use reflected test vectors supported on the two blocks.
lemma mirror_pos {t e : ℝ} (u : Mass t) (ht : Here t) (he : e*e=1)
    (n : ℕ) (p : ℕ → ℝ) :
    0 ≤ Uq n p (realB t u.A) + e * Rq n p (realB t u.A) := by
  have eq : testF n t e p (pvec id t⁻¹) = 0 := by
    change mir n e (row n p) (fun i => t⁻¹ * t⁻¹^i - t⁻¹^(i+1)) = 0
    simp only [pow_succ',sub_self]
    exact map_zero _
  have ps := u.psd ht id (testF n t e p)
  have hb (i j : ℕ) (_ : i ≤ n+1) (_ : j ≤ n+1) :
      gram u.A id i j = u.A (rad i j) := rfl
  rw [eq,mul_zero,bil_test ht he hb] at ps
  exact nonneg_of_mul_nonneg_right ps (mul_pos (by norm_num) (inv_pos.mpr ht.pos))

def blank (l : ℕ) (p : ℕ → ℝ) (i : ℕ) := if i < l then p i else 0

lemma restrict_sum {l n : ℕ} (hl : l ≤ n) (p : ℕ → ℝ) (f : RK) :
    (∑ i ∈ range n, ∑ j ∈ range n, blank l p i * blank l p j * f i j) =
      ∑ i ∈ range l, ∑ j ∈ range l, p i*p j*f i j := by
  rw [← sum_subset (range_mono hl)]
  · apply sum_congr rfl
    intro i hi
    rw [← sum_subset (range_mono hl)]
    · apply sum_congr rfl
      intro j hj
      simp only [blank, if_pos (mem_range.mp hi),if_pos (mem_range.mp hj)]
    · intro j _ hj
      simp [blank,show ¬ j < l by simpa using hj]
  · intro i _ hi
    simp [blank,show ¬ i < l by simpa using hi]

lemma two_blocks {t e : ℝ} (u : Mass t) (ht : Here t) (he : e*e=1)
    {a : ℕ → ℕ} {j n l G : ℕ} (ha : ∀ i, u.A i = (a i:ℝ)) (h : LastGap a j G)
    (hw : 2*l ≤ n+G) (p : ℕ → ℝ) :
    0 ≤ Uq l p (realB t (realSeq a)) + e * hank n l p (rb t (post a j)) := by
  have hl : l ≤ j+n-1 := by have := h.large;omega
  have hp := mirror_pos u ht he (j+n-1) (blank l p)
  have hh : u.A = realSeq a := funext ha
  rw [hh,Uq,Rq,restrict_sum hl p (fun i k => realB t (realSeq a) (rad i k)),
    restrict_sum hl p (fun i k => realB t (realSeq a) (rad (j+n-1) (i+k)))] at hp
  apply hp.trans_eq
  unfold hank Uq
  congr 2
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  rw [h.entry t hw (mem_range.mp hi) (mem_range.mp hk)]

-- The diagonal blocks are tridiagonal because the first 2G moments vanish.
def linkTerm (p : ℕ → ℝ) (i j : ℕ) := if i=j+1 then p i*p j else 0

lemma adjacent (l : ℕ) (p : ℕ → ℝ) :
    ∑ i ∈ range l, ∑ j ∈ range l, linkTerm p i j = adjP l p := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  by_cases he : 0 < i
  · rw [if_pos he,sum_eq_single_of_mem (i-1) (mem_range.mpr (by omega))]
    · rw [linkTerm,if_pos (by omega)]
    · intro j _ hj
      rw [linkTerm,if_neg (by omega)]
  · simp [linkTerm,show i=0 by omega]

lemma onBand {a : ℕ → ℕ} {G : ℕ} (hg : 20 ≤ G) (h0 : a 0 = 2) (hz : ∀ i, 1 ≤ i → i ≤ 2*G → a i = 0)
    (t : ℝ) (p : ℕ → ℝ) {i j : ℕ} (hi : i < 2*G) (hj : j < 2*G) :
    p i*p j*realB t (realSeq a) (rad i j) =
      2*tr t*(if i=j then p i*p i else 0) - 2*linkTerm p i j - 2*linkTerm p j i := by
  have h1 := hz 1 le_rfl (by omega)
  have h2 := hz 2 (by decide) (by omega)
  simp only [linkTerm,realB,realSeq]
  by_cases e : i=j
  · subst i
    rw [show rad j j=0 by unfold rad;omega,show rad 0 1 = 1 by decide,zero_add,h0,h1,
      if_pos rfl,if_neg (by omega : ¬j=j+1)]
    push_cast
    ring
  by_cases b : rad i j = 1
  · rw [b,show rad 1 1=0 by decide,show 1+1=2 by decide,h0,h1,h2,if_neg e]
    push_cast
    unfold rad at b
    split_ifs <;> first | omega | ring
  · rw [hz (rad i j) (by unfold rad;omega) (by unfold rad;omega),
      hz (rad (rad i j) 1) (by unfold rad at *;omega) (by unfold rad;omega),
      hz (rad i j+1) (by omega) (by unfold rad;omega), if_neg e,
      if_neg (by unfold rad at b;omega : ¬ i=j+1),
      if_neg (by unfold rad at b;omega : ¬ j=i+1)]
    simp

lemma band_sum {a : ℕ → ℕ} {G : ℕ} (hg : 20 ≤ G) (h0 : a 0 = 2) (hz : ∀ i, 1 ≤ i → i ≤ 2*G → a i = 0)
    (t : ℝ) (p : ℕ → ℝ) {l : ℕ} (hl : l ≤ 2*G) :
    Uq l p (realB t (realSeq a)) = 2*tr t*normP l p - 4*adjP l p := by
  have hdiag : (∑ i ∈ range l, ∑ j ∈ range l, if i=j then p i*p i else 0) = normP l p := by
    apply sum_congr rfl
    intro i hi
    rw [sum_ite_eq,if_pos hi]
  have hrev : (∑ i ∈ range l, ∑ j ∈ range l, linkTerm p j i) = adjP l p := by
    rw [sum_comm,adjacent]
  unfold Uq
  rw [show (4:ℝ)*adjP l p = 2*adjP l p+2*adjP l p by ring,←sub_sub,← hdiag]
  conv => rhs; arg 2; rw [← hrev]
  conv => rhs; arg 1; arg 2; rw [← adjacent]
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact onBand hg h0 hz _ _ ((mem_range.mp hi).trans_le hl) ((mem_range.mp hj).trans_le hl)

-- Approximation error across the two blocks.
lemma approx_hank {a : ℕ → ℕ} {t : ℝ} {n peak lam : ℕ} (hl : goodLam t lam)
    (hp : ∀ i < n, a i ≤ peak) (l : ℕ) (p : ℕ → ℝ) :
    |(Q:ℝ)*hank n l p (rb t a) - hank n l p (liftZ (bal lam a))| ≤
      (peak:ℝ)*l*normP l p := by
  have small (k) (hk : k ≤ n) : prev a k ≤ peak := by
    unfold prev
    split
    · exact hp _ (by omega)
    · omega
  have local_ (i j : ℕ) :
      |(Q:ℝ)*(if i+j ≤ n then rb t a (n-(i+j)) else 0) -
         (if i+j ≤ n then liftZ (bal lam a) (n-(i+j)) else 0)| ≤ peak := by
    split
    · let k := n-(i+j)
      have eq : (Q:ℝ)*rb t a k - liftZ (bal lam a) k =
          ((Q:ℝ)*tr t-lam)*(prev a k:ℝ) := by
        simp only [rb,bal,liftZ,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add]
        ring
      change |(Q:ℝ)*rb t a k - liftZ (bal lam a) k| ≤ peak
      rw [eq,abs_mul,Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right hl.2.2 (by positivity : 0 ≤ (prev a k:ℝ))).trans
        (by rw [one_mul];exact_mod_cast small k (Nat.sub_le ..))
    · simp
  calc
    _ ≤ oneNorm l p ^ 2 * peak := by
      rw [oneNorm,sq,sum_mul_sum,hank,hank]
      simp only [mul_sum,sum_mul,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro j _
      rw [mul_left_comm (Q:ℝ),←mul_sub,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (local_ i j) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (oneNorm_sq l p) (Nat.cast_nonneg peak)).trans_eq
      (by ring)

lemma two_blocks_int {t : ℝ} {u : Mass t} {a : ℕ → ℕ} {j lam peak n l : ℕ}
    (ht : Here t) (ha : ∀ i, u.A i = (a i:ℝ)) (h0 : a 0 = 2) (h : LastGap a j (horizon lam))
    (hz : ∀ i, 1 ≤ i → i ≤ 2*horizon lam → a i = 0) (hl : goodLam t lam) (hn : n ≤ 3*horizon lam)
    (h1 : 1 ≤ l) (hw : 2*l ≤ n+horizon lam) (hp : ∀ i < n, post a j i ≤ peak)
    (p : ℕ → ℤ) (e : Bool) :
    0 ≤ price lam peak l p + angleSign e * hank n l p (bal lam (post a j)) := by
  let y := liftZ p
  let s := (angleSign e:ℝ)
  have sq1 : s*s=1 := by cases e <;> simp [s,angleSign]
  have sa : |s|=1 := by cases e <;> simp [s,angleSign]
  have ps := two_blocks u ht sq1 ha h hw y
  rw [band_sum h.wide h0 hz _ y (by omega)] at ps
  have ps' := mul_le_mul_of_nonneg_left ps (Nat.cast_nonneg Q)
  have ds := approx_hank hl hp l y
  have ds' : |s*((Q:ℝ)*hank n l y (rb t (post a j)) -
        hank n l y (liftZ (bal lam (post a j))))| ≤ (peak:ℝ)*l*normP l y := by
    simpa only [abs_mul s,sa,one_mul] using ds
  have d1 : (Q:ℝ)*tr t - lam ≤ l :=
    (abs_le.mp hl.2.2).2.trans (by exact_mod_cast h1)
  have de := mul_le_mul_of_nonneg_right d1 (norm_nonneg l y)
  have ae : (0:ℝ) ≤ 2*(lam:ℝ)*normP l y - 4*Q*adjP l y + ((peak:ℝ)+2)*l*normP l y +
      s*hank n l y (liftZ (bal lam (post a j))) := by
    linarith only [ps',(abs_le.mp ds').2,de]
  have aim : (0:ℝ) ≤ ((price lam peak l p + angleSign e * hank n l p
      (bal lam (post a j)):ℤ):ℝ) := by
    simpa only [y,price,s,angleSign,adjP,hank,normP,liftZ,Int.cast_add,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_ofNat,Int.cast_sum,Int.cast_neg,Int.cast_one,Int.cast_zero,apply_ite]
      using ae
  exact_mod_cast aim

-- Return from the finite searches to the interlacer question.
lemma late_impossible {lam r : ℕ} {t : ℝ} (ht : Here t) (hl : goodLam t lam)
    (ll : 3*lam ≤ 7*Q) (he : Early lam) (hf : Checked lam r 0 (2^126))
    (u : Mass t) (hu : u.Best) : False := by
  obtain ⟨a,ha,h,hz⟩ := initial_band u ht hu hl he
  have hspan := span_hor lam
  obtain ⟨j,hj⟩ := choose_gap (G:=horizon lam) (by omega) h hz
  have tail : TailOK lam (post a j) := by
    refine ⟨ll,hj.first,hj.often,?_⟩
    intro n peak l hn hw hb hp p e
    exact two_blocks_int ht ha h.z hj hz hl hn hw hb hp p e
  exact far_done tail hf

lemma lam_cut {t : ℝ} {lam : ℕ} {v : ℤ}
    (ht : t ∈ Set.Ioo (cut v) (cut (v+1))) (hx : 1 ≤ cut v)
    (lo : 2*Q ≤ lam) (hi : lam ≤ 3*Q)
    (l : (lam:ℝ) ≤ (Q:ℝ) * tr (cut v)) (u : (Q:ℝ)*tr (cut (v+1)) ≤ (lam:ℝ)+1) :
    goodLam t lam := by
  have ht1 := hx.trans ht.1.le
  have low := mul_le_mul_of_nonneg_left (tr_mono hx ht.1.le) (Nat.cast_nonneg (α:=ℝ) Q)
  have high := mul_le_mul_of_nonneg_left (tr_mono ht1 ht.2.le) (Nat.cast_nonneg (α:=ℝ) Q)
  exact ⟨lo,hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma forbid {M R : ℤ[X]} {n v} {c grid : List ℤ} {lam r : ℕ}
    (hc : checkRoot c grid v = true) (hid : IsTrace M (mon c) n)
    (hv : 128*scale < 100*v ∧ 10*(v+1) < 13*scale)
    (bounds : ∀ t ∈ Set.Ioo (cut v) (cut (v+1)), goodLam t lam)
    (ll : 3*lam ≤ 7*Q) (he : Early lam) (hf : Checked lam r 0 (2^126))
    (ht : IsTrace M R n) {J : Finset ℕ} (hj : ∀ j ∈ J, 1 ≤ j)
    {p : ℤ[X]} (hp : IsStrictInterlacer (R * ∏ j ∈ J, Psi j) p) : False := by
  have eq := eq_trace ht hid
  subst R
  obtain ⟨t,ht,root⟩ := good_if hc
  obtain ⟨u,hu⟩ := best_of_good root hj hp
  exact late_impossible (fromCut hv ht) (bounds t ht) ll he hf u hu

lemma exact44 (t : ℝ) (ht : t ∈ Set.Ioo (cut tau44) (cut (tau44+1))) :
    goodLam t 580764135829005 := by
  apply lam_cut ht _ (by decide) (by decide) <;> norm_num [tr,cut,tau44,scale,Q]

lemma exact40 (t : ℝ) (ht : t ∈ Set.Ioo (cut tau40) (cut (tau40+1))) :
    goodLam t 581572828541668 := by
  apply lam_cut ht _ (by decide) (by decide) <;> norm_num [tr,cut,tau40,scale,Q]

lemma exact46 (t : ℝ) (ht : t ∈ Set.Ioo (cut tau46) (cut (tau46+1))) :
    goodLam t 581627313765387 := by
  apply lam_cut ht _ (by decide) (by decide) <;> norm_num [tr,cut,tau46,scale,Q]

end
end SInter

-- Use primitive operations and direct recursion during reduction.
-- Prove equality with each specification on all inputs.
namespace SInter.Quick
noncomputable section

def upto (f : Nat → Bool) : Nat → Bool := Nat.rec (motive:=fun _ => Bool) true (fun i prev => f i && prev)

def digit (v off : Nat) : Nat :=
  Nat.land (Nat.add (Nat.shiftRight (Nat.add (Nat.shiftRight v (Nat.sub off 1)) 1) 1) (B/2)) (B-1)

def boundN (v off : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight v (Nat.sub off 1)) 1) 1) (B-1)

def fixp (old aux m y : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul S old) (Nat.mul y aux)) (Nat.mul (Nat.sub (3*S*H+S/2) (Nat.mul y H)) m)) (Nat.mul S aux)) 17) (Nat.mul (2*H-1) m)

def lowerN (x y : Nat) := bif Nat.ble x y then x else y
def upperN (x y : Nat) := bif Nat.ble x y then y else x
def slot (d n : Nat) := Nat.mul 5 (Nat.sub (Nat.add d 5) n)

def tagNext (d n x tag : Nat) :=
  bif Nat.beq n d then Nat.add (Nat.shiftLeft d 30) (Nat.shiftLeft (lowerN x 31) 25)
  else bif Nat.ble (Nat.add n 1) (Nat.add d 6) then Nat.add tag (Nat.shiftLeft (lowerN x 31) (slot d n)) else tag

def skipped (l r d n tag : Nat) : Bool :=
  bif Nat.beq d 0 then Nat.ble r (Nat.shiftLeft (Nat.add n 1) 30)
  else Nat.ble r tag || Nat.ble (Nat.add tag (Nat.shiftLeft 1 (slot d n))) l

abbrev Gate := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
def step (lam m l rgt : Nat) (go : Gate) : Gate :=
  fun n top a b w u v t dev peak tag =>
  bif skipped l rgt dev n tag then true
  else bif (Nat.beq dev 0 && Nat.ble (Nat.add 80 m) n) then true
  else bif Nat.ble 81 dev && Nat.ble (Nat.mul 2 dev) (Nat.add n 1) then false
  else
  let k := Nat.mul n K
  let a1 := Nat.sub (Nat.add u (Nat.shiftLeft 1 (Nat.mul 2 k))) (Nat.mul H w)
  let a2 := Nat.sub (Nat.add v (Nat.shiftLeft 1 (Nat.mul 2 k))) (Nat.mul H w)
  let prod := Nat.mul a1 a2
  let size := bif Nat.beq n 1 then S*S else boundN prod (Nat.sub k K)
  let xx := bif Nat.beq n 1 then S*S*(2*lam-2*Q*b) + B/2 else digit (Nat.mul prod t) (Nat.sub (Nat.mul 2 k) (2*K))
  let yy := digit (Nat.mul (Nat.mul a1 a1) t) (Nat.sub (Nat.mul 2 k) K)
  let eps := bif Nat.ble 81 (Nat.add n 1) && (Nat.beq dev 0 || Nat.ble 81 dev) then Nat.mul (2^24) (Nat.add peak 2) else 0
  let e := Nat.mul (Nat.mul (Nat.add (Nat.mul 2 peak) eps) size) n
  let h := Nat.mul b lam
  let guess := Nat.add (Nat.shiftLeft h 34) yy
  let up := Nat.shiftRight (Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.add guess xx) e) D) B) (Nat.shiftLeft a 82)) 82
  let low := Nat.shiftRight (Nat.sub (Nat.sub (Nat.sub (Nat.sub (Nat.add guess D) 1) xx) e) (Nat.shiftLeft a 82)) 82
  let last := bif Nat.ble (Nat.add n 2) m then 0 else bif Nat.beq (Nat.add n 1) m then 1 else Nat.land (Nat.shiftRight top (Nat.mul (Nat.sub (Nat.add n 1) m) 32)) (2^32-1)
  let half := bif Nat.beq (Nat.mod n 2) 1 then Nat.sub (Nat.mul 2 (Nat.land (Nat.shiftRight top (Nat.mul (Nat.add n 1) 16)) (2^32-1))) 1 else 0
  let lo := upperN last (upperN low half)
  let hi := bif Nat.ble (Nat.add n 2) m then lowerN 1 up else up
  let f := fun i =>
    let x := Nat.add lo i
    let y := Nat.sub (Nat.add h (8*Q)) (Nat.shiftLeft (Nat.add a x) 48)
    let U := Nat.sub xx (B/2)
    let r := lowerN (2*S) (Nat.div (Nat.add (Nat.shiftLeft (Nat.sub (Nat.add (Nat.add (Nat.mul D (Nat.add a x)) (B/2)) U) guess) 17) (Nat.div U 2)) U)
    let ma := Nat.add (Nat.mul w B) 1
    let ul := Nat.add u (Nat.shiftLeft H k)
    let vr := Nat.add (Nat.mul v B) H
    let uu := fixp ul vr ma r
    let vv := fixp vr ul ma r
    let tt := Nat.sub (Nat.add (Nat.add (Nat.mul B t) (Nat.shiftLeft (Nat.sub (Nat.sub (Nat.add (B*B) y) B) (8*Q)) (Nat.mul 2 k))) y) (8*Q)
    let d := bif Nat.beq dev 0 && !(Nat.beq x (bif Nat.beq (Nat.mod (Nat.add n 1) m) 0 then 1 else 0)) then Nat.add n 1 else dev
    Nat.ble (Nat.mul (Nat.add a x) Q) (Nat.add h (8*Q)) && Nat.ble y (16*Q) && Nat.ble (Nat.add x 1) (2^32) &&
    go (Nat.add n 1) (Nat.add top (Nat.shiftLeft x (Nat.mul (Nat.add n 1) 32))) b x ma uu vv tt d (upperN peak x) (tagNext d (Nat.add n 1) x tag)
  (Nat.ble (Nat.sub hi lo) 11 && upto f (Nat.sub hi lo))

def probe (lam m l rgt : Nat) : Nat → Gate :=
  Nat.rec (motive := fun _ => Gate)
    (fun _ _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ go => step lam m l rgt go)

def runM (lam m l r a : Nat) : Bool :=
 probe lam m l r 230 1 (2 + (a <<< 32)) 2 a 1 (S+H) (S+H) (B*B+2*lam-2*Q*a) (bif Nat.ble 2 a then 1 else 0) 2 (tagNext 1 1 a 0)
def part (lam m l r : Nat) : Bool :=
 bif m == 1 then runM lam m l r 1 && runM lam m l r 2
 else runM lam m l r 0

theorem test_eq (n m : Nat) : Nat.beq n m = (n == m) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq_true_eq,Nat.beq_eq]

theorem test_le (n m : Nat) : Nat.ble n m = decide (n ≤ m) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.ble_eq,decide_eq_true_eq]

theorem choose_min (n m : Nat) : lowerN n m = min n m := by
  simp only [lowerN,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]

theorem choose_max (n m : Nat) : upperN n m = max n m := by
  simp only [upperN,Bool.cond_eq_ite,Nat.ble_eq,Nat.max_def]

theorem skip_eq (l r d n tag : Nat) : skipped l r d n tag = SInter.skipped l r d n tag := by
  simp only [skipped,SInter.skipped,Bool.cond_eq_ite,test_eq,test_le]
  rfl

theorem tag_eq (d n x tag : Nat) : tagNext d n x tag = SInter.tagNext d n x tag := by
  simp only [tagNext,SInter.tagNext,Bool.cond_eq_ite,test_eq,Nat.ble_eq,choose_min]
  rfl

theorem forall_eq (f : Nat → Bool) (j : Nat) : upto f j = SInter.upto f j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    change (f k && upto f k) = (f k && SInter.upto f k)
    rw [ih]

set_option maxHeartbeats 4000000 in
theorem probe_eq (lam m l r fuel : Nat) :
    probe lam m l r fuel = SInter.probe lam m l r fuel := by
  induction fuel with
  | zero =>
    funext n top a b w u v t dev peak tag
    rw [SInter.probe]
    rfl
  | succ k ih =>
    change step lam m l r (probe lam m l r k) = _
    rw [ih]
    funext n top a b w u v t dev peak tag
    rw [SInter.probe]
    simp (config := {zeta := false}) only [step,skip_eq,tag_eq,choose_min,choose_max,forall_eq,
      Bool.cond_eq_ite,test_eq,test_le,decide_eq_true_eq]
    rfl

theorem start_eq (lam m l r a : Nat) : runM lam m l r a = SInter.runM lam m l r a := by
  simp only [runM,SInter.runM,Bool.cond_eq_ite,Nat.ble_eq,tag_eq,probe_eq]

theorem part_eq (lam m l r : Nat) : part lam m l r = SInter.part lam m l r := by
  simp only [part,SInter.part,Bool.cond_eq_ite,start_eq]

theorem cover {lam m l r : Nat} (h : part lam m l r = true) : Complete lam m l r :=
  leaf ((part_eq _ _ _ _).symm.trans h)

end
end SInter.Quick

namespace SInter.Quick
noncomputable section

def mask (l : Nat) := Nat.sub (Nat.shiftLeft 1 (Nat.mul l K)) 1

def unitVec (l : Nat) := Nat.div (mask l) (B-1)

def flip (j x : Nat) :=
  let k := Nat.mul j K
  let m := Nat.div (mask 64) (Nat.add (Nat.shiftLeft 1 k) 1)
  Nat.lor (Nat.shiftLeft (Nat.land x m) k) (Nat.land (Nat.shiftRight x k) m)

def mirror (l x : Nat) :=
  let v := flip 32 (flip 16 (flip 8 (flip 4 (flip 2 (flip 1 x)))))
  Nat.land (Nat.shiftRight v (Nat.mul (Nat.sub 64 l) K)) (mask l)

def clip (l x : Nat) :=
  Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight x K) (Nat.mul (2*H-1) (unitVec (Nat.sub l 1)))) K) (S+H)

def readVec (l x : Nat) :=
  Nat.sub (Nat.add x (Nat.shiftLeft 1 (Nat.mul 2 (Nat.mul l K)))) (Nat.mul H (unitVec l))

def move (l r a x : Nat) (plus : Bool) :=
  let C := 2^56
  let k := Nat.mul l K
  let w := unitVec l
  let V := mirror l x
  let z := Nat.add
    (Nat.shiftRight (Nat.add (Nat.mul a (readVec l V)) (Nat.shiftLeft 1 (Nat.sub (Nat.sub k K) 1))) (Nat.sub k K))
    (Nat.mul C (unitVec (Nat.add l 1)))
  let z0 := Nat.land z (B-1)
  let zl := Nat.land (Nat.shiftRight z k) (B-1)
  let af := Nat.land r (mask l)
  let ar := Nat.land (mirror (Nat.add l 1) r) (mask l)
  let rl := Nat.land ar (B-1)
  let deltaL := Nat.sub (Nat.add (Nat.add C zl) (Nat.shiftRight (Nat.mul rl C) 48)) (Nat.shiftRight (Nat.mul rl z0) 48)
  let lhs := Nat.add (Nat.add (Nat.mul af z0) (Nat.mul ar deltaL)) (Nat.mul (Q*C) w)
  let rhs := Nat.add (Nat.add (Nat.mul af C) (Nat.mul ar (2*C))) (Nat.mul Q (Nat.land z (mask l)))
  let base := Nat.add (Nat.add (Nat.mul (2*Q) x) (Nat.mul (6*S) af)) (Nat.mul (6*Q*H+4*Q+2^110) w)
  let res := if plus then Nat.sub (Nat.add base (Nat.mul 3 lhs)) (Nat.mul 3 rhs)
             else Nat.sub (Nat.add base (Nat.mul 3 rhs)) (Nat.mul 3 lhs)
  clip l (Nat.shiftRight res 51)

def trial (l r a x : Nat) (plus : Bool) :=
  move l r a (move l r a (clip l x) plus) plus

def score (l n lam peak t x : Nat) (plus : Bool) :=
  let p := readVec l x
  let q := readVec l (mirror l x)
  let size := boundN (Nat.mul p q) (Nat.mul (Nat.sub l 1) K)
  let adj := digit (Nat.mul p q) (Nat.mul l K)
  let h := if n == 0 then B/2 else digit (Nat.mul (Nat.mul p p) t) (Nat.mul n K)
  let u := Nat.add (Nat.add (Nat.mul (Nat.mul 2 lam) size) (4*Q*(B/2))) (Nat.mul (Nat.mul (Nat.add peak 2) l) size)
  let v := Nat.mul (4*Q) adj
  if plus then (Nat.add u h,Nat.add v (B/2)) else (Nat.add u (B/2),Nat.add v h)

def blend (l x y d : Nat) (plus : Bool) :=
  let w := unitVec l
  let w' := unitVec (Nat.add l 1)
  let u := Nat.mul d x
  let v := Nat.mul (Nat.sub (2*S) d) y
  let core := Nat.add (Nat.add (Nat.add u v) (Nat.shiftLeft (2*S*H) (Nat.mul l K))) (Nat.mul (S+2^46) w')
  let a := Nat.mul B (Nat.add u (Nat.mul (Nat.mul (Nat.sub (2*S) d) H) w))
  let b := Nat.mul B (Nat.add v (Nat.mul (Nat.mul d H) w))
  Nat.shiftRight (if plus then Nat.sub (Nat.add core a) b else Nat.sub (Nat.add core b) a) 18

abbrev Test := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def stage (lam r lo hi : Nat) (go : Test) : Test :=
  fun n tag gap a b peak t ar x y =>
  bif offPart n tag lo hi then true else
  let l := Nat.div (Nat.add n (horizon lam)) 2
  let p := trial l r ar x true
  let q := trial l r ar y false
  let h := Nat.mul b lam
  let c := Nat.shiftLeft h 34
  let P := score l n lam peak t p true
  let R := score l n lam peak t q false
  let low := Nat.shiftRight (Nat.sub (Nat.sub (Nat.sub (Nat.add (Nat.add c R.2) D) 1) R.1) (Nat.shiftLeft a 82)) 82
  let high := Nat.shiftRight (Nat.sub (Nat.sub (Nat.add (Nat.add c P.1) D) P.2) (Nat.shiftLeft a 82)) 82
  let lowerB := Nat.shiftRight (Nat.sub (Nat.sub (Nat.sub (Nat.add h Q) 1) (5*Q)) (Nat.shiftLeft a 48)) 48
  let upperB := Nat.shiftRight (Nat.sub (Nat.add h (6*Q)) (Nat.shiftLeft a 48)) 48
  let left := upperN (bif Nat.beq n 0 || Nat.beq gap (Nat.sub (horizon lam) 1) then 1 else 0) (upperN low lowerB)
  let right := lowerN high upperB
  let den := Nat.sub (Nat.sub (Nat.add P.1 R.1) P.2) R.2
  let f := fun i =>
    let z := Nat.add left i
    let g := Nat.sub (Nat.add h (8*Q)) (Nat.shiftLeft (Nat.add a z) 48)
    let d := lowerN (2*S) (Nat.div (Nat.add (Nat.mul (Nat.sub (Nat.sub (Nat.add R.1 (Nat.mul D (Nat.add z a))) R.2) c) (2*S)) (Nat.div den 2)) den)
    Nat.ble (Nat.add z 1) (2^32) &&
      go (Nat.add n 1) (newTag n tag z) (bif Nat.beq z 0 then Nat.add gap 1 else 0)
        b z (upperN peak z) (tailStep n t g) (Nat.add (Nat.mul ar B) z) (blend l p q d true) (blend l p q d false)
  (Nat.ble (Nat.sub right left) 11 && upto f (Nat.sub right left))

def inspect (lam r lo hi : Nat) : Nat → Test :=
  Nat.rec (motive := fun _ => Test)
    (fun _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ go => stage lam r lo hi go)

def away (lam r lo hi : Nat) :=
  let x := (r+(H*2^31+2^30)*repeat1 (horizon lam/2)) >>> 31
  inspect lam r lo hi (3*horizon lam+1) 0 0 0 0 0 0 B 0 x x

theorem trial_eq (l r a x : Nat) (plus : Bool) : trial l r a x plus = tryVec l r a x plus := rfl
theorem score_eq (l n lam peak t x : Nat) (plus : Bool) :
    score l n lam peak t x plus = side l n lam peak t x plus := rfl
theorem blend_eq (l x y d : Nat) (plus : Bool) : blend l x y d plus = mix l x y d plus := rfl

set_option maxHeartbeats 4000000 in
theorem inspect_eq (lam r lo hi fuel : Nat) :
    inspect lam r lo hi fuel = search lam r lo hi fuel := by
  induction fuel with
  | zero => rw [search];rfl
  | succ k ih =>
    change stage lam r lo hi (inspect lam r lo hi k) = _
    rw [ih,search]
    funext n tag gap a b peak t ar x y
    simp (config := {zeta := false}) only [stage,trial_eq,score_eq,blend_eq,choose_min,choose_max,
      forall_eq,Bool.cond_eq_ite,test_eq,test_le]
    rfl

theorem away_eq (lam r lo hi : Nat) : away lam r lo hi = far lam r lo hi := by
  simp only [away,far,inspect_eq]

theorem close {lam r l h : Nat} (a : away lam r l h = true) : Checked lam r l h :=
  bud ((away_eq _ _ _ _).symm.trans a)

end
end SInter.Quick

namespace SInter

-- Each certificate stores a proof of coverage. Group the kernel computations
-- in one declaration per range to bound peak memory during elaboration.
structure Certificate (P : Prop) : Type where
  proved : P

-- Degree 44. Check the blocks after the last long gap.
set_option maxHeartbeats 15000000 in
def ranges44 : Certificate (Checked 580764135829005 rho44 0 85070591730234615865843651857942052864) :=
  ⟨(link (z := 23177439620838495253579786145576779776)
    (link (z := 21267647932662226937305058131362971648)
      (link (z := 21267647932558729524324638970525777920)
        (link (z := 21267647932558658788825321960265220096)
          (link (z := 21267647932558655245464066839290052608)
            (Quick.close (by decide +kernel))
            (link (z := 21267647932558655560374893083451457536)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 21267647932558672855926844443066368000)
            (Quick.close (by decide +kernel))
            (link (z := 21267647932558677978285031817249554432)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))
        (link (z := 21267647932559862892304567315889913856)
          (link (z := 21267647932558755111728583767513628672)
            (Quick.close (by decide +kernel))
            (link (z := 21267647932558981871748341959351074816)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 21267647932563489669740567749835358208)
            (Quick.close (by decide +kernel))
            (link (z := 21267647932577996780727668535887659008)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))))
      (link (z := 21272840229417188886323163829362491392)
        (link (z := 21267647939187310340129847962882801664)
          (link (z := 21267647933801429709024751756083462144)
            (Quick.close (by decide +kernel))
            (link (z := 21267647939187310339844675328567934976)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 21267648011786816480729754157656834048)
            (Quick.close (by decide +kernel))
            (link (z := 21267654716470069250344819411686260736)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))
        (link (z := 23048319165249195561785848451271318296)
          (link (z := 21711162115711104815391966011653619712)
            (Quick.close (by decide +kernel))
            (link (z := 23046932456243798580236897557176909824)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 23048319165249195561785848451271401920)
            (link (z := 23048319165249195561785848451271322760)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))
            (link (z := 23048319165249195561786991926178742272)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))))
    (link (z := 28385120284052681868461700469484540880)
      (link (z := 28384700993957764428778664762985820160)
        (link (z := 28384700993957764428778664556924070664)
          (link (z := 28365213502031708559605742237760094208)
            (Quick.close (by decide +kernel))
            (link (z := 28384700993957764428778664556918474400)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 28384700993957764428778664556924087689)
            (Quick.close (by decide +kernel))
            (link (z := 28384700993957764428778664557274988544)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))
        (link (z := 28385120284052681868461700468046828989)
          (link (z := 28385113497959072910744981935650504704)
            (Quick.close (by decide +kernel))
            (link (z := 28385120284052681868461700399306375168)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 28385120284052681868461700468048248832)
            (Quick.close (by decide +kernel))
            (link (z := 28385120284052681868461700468048562032)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))))
      (link (z := 28490719440639061873527793596344827904)
        (link (z := 28464669961314627325080657048864030720)
          (link (z := 28385135495859884607214519253069649920)
            (Quick.close (by decide +kernel))
            (link (z := 28385135495859884679199562222425604096)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 28469862261623339190654582613048557568)
            (Quick.close (by decide +kernel))
            (link (z := 28469867388196684951325046727164035072)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))
        (link (z := 28490719440639061873528543842732605440)
          (link (z := 28490719440639061873528543841299207858)
            (Quick.close (by decide +kernel))
            (link (z := 28490719440639061873528543841321678374)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))
          (link (z := 28490719440639061873528754672586719232)
            (link (z := 28490719440639061873528543864195907584)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))
            (link (z := 28823030586906534520873882587194458112)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))))))⟩

theorem f44 : Checked 580764135829005 rho44 0 85070591730234615865843651857942052864 := ranges44.proved

-- Degree 40. Check the blocks after the last long gap.
set_option maxHeartbeats 15000000 in
def ranges40 : Certificate (Checked 581572828541668 rho40 0 85070591730234615865843651857942052864) :=
  ⟨(link (z := 23067783940152210776358960691104710656)
    (link (z := 21267647932971710545173853598161829888)
      (link (z := 21267647932565202818861496887242915840)
        (link (z := 21267647932560273471695554500536303616)
          (link (z := 21267647932560165123735431250953895936)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21267647932563894243730396079070380032)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 21267647932636025218921966692131143680)
          (link (z := 21267647932584451009401604860893200384)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21267647932662226728482150609447813120)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))))
      (link (z := 21267648281657745044938150486038544384)
        (link (z := 21267647937510815524753477983925174272)
          (link (z := 21267647933798199610350468918757294080)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21267647959072977078448903488842760192)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 21269055024724907301096574305043480576)
          (link (z := 21267668214968257642775034072708153344)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21380182532721363355168675830287040512)
            (Quick.close (by decide +kernel))
            (link (z := 22930906932106109199576707306195255296)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))))
    (link (z := 28469862343035831583700511651805528064)
      (link (z := 28385118593701086242548801610478256128)
        (link (z := 28369411960819664455383499318776299520)
          (link (z := 27034600281053393289023449655052075008)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28385113518319148499225810975223447552)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 28390679830115709174204519468102582272)
          (link (z := 28385140911706062982418879808305889280)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28469537422706853668925054014996873216)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))))
      (link (z := 28469950041739287918309860916991098880)
        (link (z := 28469862362844075235128107092309704704)
          (link (z := 28469862362790104425302752540506456064)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28469869123672563150745187734964404224)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 28473492569076462600957710359586668544)
          (link (z := 28469970623662165165031686057630892032)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28802257257655872757267208133079465984)
            (Quick.close (by decide +kernel))
            (link (z := 28823048022054047816169674266460028928)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))))))⟩

theorem f40 : Checked 581572828541668 rho40 0 85070591730234615865843651857942052864 := ranges40.proved

-- Degree 46. Check the blocks after the last long gap.
set_option maxHeartbeats 15000000 in
def ranges46 : Certificate (Checked 581627313765387 rho46 0 85070591730234615865843651857942052864) :=
  ⟨(link (z := 23048418142747266065095451693333610496)
    (link (z := 21267647932952381271970169634177417216)
      (link (z := 21267647932565184999306721683816054784)
        (link (z := 21267647932560272516067742369536016384)
          (link (z := 21267647932560165123735431250953895936)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21267647932563893070320890867408175104)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 21267647932636025218917470239329353728)
          (link (z := 21267647932584140578368960439703830528)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21267647932662226722378682398826037248)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))))
      (link (z := 21267648249471380761973609970396037120)
        (link (z := 21267647937510418919755893228565430272)
          (link (z := 21267647933796614075803845435376795648)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21267647958994376461181518922303668224)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 21268946006773289149107571485331947520)
          (link (z := 21267668214968257619284258416343646208)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 21380170938087912749284767824510713856)
            (Quick.close (by decide +kernel))
            (link (z := 21739944122589286763952948657931681792)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel)))))))
    (link (z := 28469862362790186491897709899867488256)
      (link (z := 28385115214828001161081970492096643072)
        (link (z := 28365231234691030358783315295516753920)
          (link (z := 27028014519272557580225323907724345344)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28385113518304440444395554488553832448)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 28390410304512956605539876452991762432)
          (link (z := 28385140891786558860639658162228559872)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28468217663080454644473035803886354432)
            (Quick.close (by decide +kernel))
            (link (z := 28469862343037062940760919911794999296)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))))
      (link (z := 28469950258691618516176142932228702208)
        (link (z := 28469869127734553904650341761977155584)
          (link (z := 28469862362849024275202154480493658112)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28469869129077388842057042450406440960)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel))))
        (link (z := 28718740972025758088012748814488174592)
          (link (z := 28473406157006531600527195876901257216)
            (Quick.close (by decide +kernel))
            (Quick.close (by decide +kernel)))
          (link (z := 28809101023876233991845793901033029632)
            (Quick.close (by decide +kernel))
            (link (z := 51403738899494793522451913659278950400)
              (Quick.close (by decide +kernel))
              (Quick.close (by decide +kernel))))))))⟩

theorem f46 : Checked 581627313765387 rho46 0 85070591730234615865843651857942052864 := ranges46.proved

-- Degree 44. Exclude each possible first nonzero index up to 54.
def c44_1 : Certificate (Complete 580764135829005 1 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c44_2 : Certificate (Complete 580764135829005 2 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c44_3 : Certificate (Complete 580764135829005 3 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c44_4 : Certificate (Complete 580764135829005 4 0 (2^40)) :=
  ⟨(join (b := 45131826242)
    (Quick.cover (by decide +kernel))
    (Quick.cover (by decide +kernel)))⟩

def c44_5 : Certificate (Complete 580764135829005 5 0 (2^40)) :=
  ⟨(join (b := 17215520768)
    (Quick.cover (by decide +kernel))
    (Quick.cover (by decide +kernel)))⟩

set_option maxHeartbeats 8000000 in
def c44_6 : Certificate (Complete 580764135829005 6 0 (2^40)) :=
  ⟨(join (b := 11845796897)
    (Quick.cover (by decide +kernel))
    (join (b := 71974256640)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c44_7 : Certificate (Complete 580764135829005 7 0 (2^40)) :=
  ⟨(join (b := 10772055106)
    (Quick.cover (by decide +kernel))
    (join (b := 30132962304)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c44_8 : Certificate (Complete 580764135829005 8 0 (2^40)) :=
  ⟨(join (b := 17246978048)
    (join (b := 10772055074)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 89154125825)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c44_9 : Certificate (Complete 580764135829005 9 0 (2^40)) :=
  ⟨(join (b := 13993280578)
    (join (b := 10772056130)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 32246891554)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c44_10 : Certificate (Complete 580764135829005 10 0 (2^40)) :=
  ⟨(join (b := 12919538722)
    (join (b := 11845796930)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 17214507107)
      (Quick.cover (by decide +kernel))
      (join (b := 55869211714)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_11 : Certificate (Complete 580764135829005 11 0 (2^40)) :=
  ⟨(join (b := 15067022370)
    (join (b := 12919538754)
      (Quick.cover (by decide +kernel))
      (join (b := 12919539779)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 24730698784)
      (Quick.cover (by decide +kernel))
      (join (b := 90227867648)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_12 : Certificate (Complete 580764135829005 12 0 (2^40)) :=
  ⟨(join (b := 16139681793)
    (join (b := 13993280578)
      (Quick.cover (by decide +kernel))
      (join (b := 13993281603)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 23655908385)
      (Quick.cover (by decide +kernel))
      (join (b := 69826772992)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_13 : Certificate (Complete 580764135829005 13 0 (2^40)) :=
  ⟨(join (b := 16140764194)
    (join (b := 15067022402)
      (Quick.cover (by decide +kernel))
      (join (b := 15067023426)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 18288248899)
      (Quick.cover (by decide +kernel))
      (join (b := 32245809152)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_14 : Certificate (Complete 580764135829005 14 0 (2^40)) :=
  ⟨(join (b := 17214472193)
    (join (b := 16140764226)
      (Quick.cover (by decide +kernel))
      (join (b := 16140765250)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 29025667136)
      (join (b := 18288281699)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 80564191232)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_15 : Certificate (Complete 580764135829005 15 0 (2^40)) :=
  ⟨(join (b := 17215554659)
    (join (b := 17214506050)
      (Quick.cover (by decide +kernel))
      (join (b := 17214507074)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 27951924224)
      (join (b := 19361989698)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 62311662624)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_16 : Certificate (Complete 580764135829005 16 0 (2^40)) :=
  ⟨(join (b := 18288281667)
    (join (b := 18288247874)
      (Quick.cover (by decide +kernel))
      (join (b := 18288248898)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 24731748352)
      (join (b := 19362023491)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 46205534208)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_17 : Certificate (Complete 580764135829005 17 0 (2^40)) :=
  ⟨(join (b := 20435732547)
    (join (b := 19361990690)
      (join (b := 19361989698)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 19362023459)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 39763085379)
      (join (b := 24730699843)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 97744060416)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_18 : Certificate (Complete 580764135829005 18 0 (2^40)) :=
  ⟨(join (b := 21509474370)
    (join (b := 20435732514)
      (join (b := 20435731522)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 20435733600)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 39763084354)
      (join (b := 25803392033)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 84860240896)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c44_19 : Certificate (Complete 580764135829005 19 0 (2^40)) :=
  ⟨(join (b := 21509507140)
    (join (b := 21509473347)
      (join (b := 21509473346)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 21509474371)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 29025666114)
      (join (b := 23655874560)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 45131793474)
        (Quick.cover (by decide +kernel))
        (join (b := 98817803264)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_20 : Certificate (Complete 580764135829005 20 0 (2^40)) :=
  ⟨(join (b := 22583248963)
    (join (b := 22583215171)
      (join (b := 22583215170)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 22583216195)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 26878183523)
      (join (b := 23656958018)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 40835776512)
        (Quick.cover (by decide +kernel))
        (join (b := 74121740288)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_21 : Certificate (Complete 580764135829005 21 0 (2^40)) :=
  ⟨(join (b := 23656990787)
    (join (b := 23656956995)
      (join (b := 23656956994)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 23656958019)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 27951925315)
      (join (b := 24730699842)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 40836826146)
        (Quick.cover (by decide +kernel))
        (join (b := 70900514816)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_22 : Certificate (Complete 580764135829005 22 0 (2^40)) :=
  ⟨(join (b := 24730732611)
    (join (b := 24730698819)
      (join (b := 24730698818)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 24730699843)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 29025667138)
      (join (b := 25804441666)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 40836827170)
        (Quick.cover (by decide +kernel))
        (join (b := 68753063936)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_23 : Certificate (Complete 580764135829005 23 0 (2^40)) :=
  ⟨(join (b := 25804474435)
    (join (b := 25804440643)
      (join (b := 25804440642)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 25804441667)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 30099407939)
      (join (b := 26878183490)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 41910567970)
        (Quick.cover (by decide +kernel))
        (join (b := 65532887040)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_24 : Certificate (Complete 580764135829005 24 0 (2^40)) :=
  ⟨(join (b := 27951925314)
    (join (b := 26878182467)
      (join (b := 26878182466)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 26878183491)
        (Quick.cover (by decide +kernel))
        (join (b := 26878216259)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 42983227392)
      (join (b := 31173149762)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 63384322048)
        (Quick.cover (by decide +kernel))
        (join (b := 110628962304)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_25 : Certificate (Complete 580764135829005 25 0 (2^40)) :=
  ⟨(join (b := 29025667138)
    (join (b := 27951924291)
      (join (b := 27951924290)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 27951925315)
        (Quick.cover (by decide +kernel))
        (join (b := 27951958083)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 44056969216)
      (join (b := 32246891586)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 62310580224)
        (Quick.cover (by decide +kernel))
        (join (b := 107441291264)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_26 : Certificate (Complete 580764135829005 26 0 (2^40)) :=
  ⟨(join (b := 30099408962)
    (join (b := 29025666115)
      (join (b := 29025666114)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 29025667139)
        (Quick.cover (by decide +kernel))
        (join (b := 29025699907)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 44058051651)
      (join (b := 33320633410)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 61237921858)
        (Quick.cover (by decide +kernel))
        (join (b := 104186511360)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_27 : Certificate (Complete 580764135829005 27 0 (2^40)) :=
  ⟨(join (b := 31173150786)
    (join (b := 30099407939)
      (join (b := 30099407938)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 30099408963)
        (Quick.cover (by decide +kernel))
        (join (b := 30099441731)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 45131793474)
      (join (b := 34394375234)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 61237920834)
        (Quick.cover (by decide +kernel))
        (join (b := 99891544064)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_28 : Certificate (Complete 580764135829005 28 0 (2^40)) :=
  ⟨(join (b := 32246892610)
    (join (b := 31173149763)
      (join (b := 31173149762)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 31173150787)
        (Quick.cover (by decide +kernel))
        (join (b := 31173183555)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 46205535266)
      (join (b := 35468117058)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 62311662625)
        (Quick.cover (by decide +kernel))
        (join (b := 96670318592)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_29 : Certificate (Complete 580764135829005 29 0 (2^40)) :=
  ⟨(join (b := 33320634434)
    (join (b := 32246891587)
      (join (b := 32246891586)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 32246892611)
        (Quick.cover (by decide +kernel))
        (join (b := 32246925379)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 47279244321)
      (join (b := 36541858850)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 63385404482)
        (Quick.cover (by decide +kernel))
        (join (b := 95596576768)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_30 : Certificate (Complete 580764135829005 30 0 (2^40)) :=
  ⟨(join (b := 34394376258)
    (join (b := 33320633411)
      (join (b := 33320633410)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 33320634435)
        (Quick.cover (by decide +kernel))
        (join (b := 33320667203)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 48351937570)
      (join (b := 37615600672)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 63385404482)
        (Quick.cover (by decide +kernel))
        (join (b := 93449094144)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_31 : Certificate (Complete 580764135829005 31 0 (2^40)) :=
  ⟨(join (b := 35468118082)
    (join (b := 34394375235)
      (join (b := 34394375234)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 34394376259)
        (Quick.cover (by decide +kernel))
        (join (b := 34394409027)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 49425678337)
      (join (b := 38689342497)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 64459146274)
        (Quick.cover (by decide +kernel))
        (join (b := 92375351296)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_32 : Certificate (Complete 580764135829005 32 0 (2^40)) :=
  ⟨(join (b := 36541859906)
    (join (b := 35468117059)
      (join (b := 35468117058)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 35468118083)
        (Quick.cover (by decide +kernel))
        (join (b := 35468150851)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 50499420160)
      (join (b := 39763050496)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 64459179008)
        (Quick.cover (by decide +kernel))
        (join (b := 90227867648)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_33 : Certificate (Complete 580764135829005 33 0 (2^40)) :=
  ⟨(join (b := 37615601697)
    (join (b := 36541858883)
      (join (b := 36541858882)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 36541859907)
        (Quick.cover (by decide +kernel))
        (join (b := 36541892675)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 50500503618)
      (join (b := 40835777569)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 66605547520)
        (Quick.cover (by decide +kernel))
        (join (b := 88081466434)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_34 : Certificate (Complete 580764135829005 34 0 (2^40)) :=
  ⟨(join (b := 38689342532)
    (join (b := 37615600707)
      (join (b := 37615600706)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 37615601731)
        (Quick.cover (by decide +kernel))
        (join (b := 37615634499)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 66606596096)
      (join (b := 41909486625)
        (Quick.cover (by decide +kernel))
        (join (b := 51574244418)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 87006642176)
        (Quick.cover (by decide +kernel))
        (join (b := 121366380544)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_35 : Certificate (Complete 580764135829005 35 0 (2^40)) :=
  ⟨(join (b := 39763084355)
    (join (b := 38689342531)
      (join (b := 38689342530)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 38689343555)
        (Quick.cover (by decide +kernel))
        (join (b := 38689376323)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 65531805696)
      (join (b := 41910569026)
        (Quick.cover (by decide +kernel))
        (join (b := 51573161984)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 81637933056)
        (Quick.cover (by decide +kernel))
        (join (b := 113851236352)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_36 : Certificate (Complete 580764135829005 36 0 (2^40)) :=
  ⟨(join (b := 40836826179)
    (join (b := 39763084355)
      (join (b := 39763084354)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 39763085379)
        (Quick.cover (by decide +kernel))
        (join (b := 39763118147)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 66605547520)
      (join (b := 42984310850)
        (Quick.cover (by decide +kernel))
        (join (b := 52646903808)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 81637933056)
        (Quick.cover (by decide +kernel))
        (join (b := 112776446976)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_37 : Certificate (Complete 580764135829005 37 0 (2^40)) :=
  ⟨(join (b := 41910568003)
    (join (b := 40836826179)
      (join (b := 40836826178)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 40836827203)
        (Quick.cover (by decide +kernel))
        (join (b := 40836859971)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 66606630912)
      (join (b := 44058052674)
        (Quick.cover (by decide +kernel))
        (join (b := 52647987266)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 81639016514)
        (Quick.cover (by decide +kernel))
        (join (b := 111703752704)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_38 : Certificate (Complete 580764135829005 38 0 (2^40)) :=
  ⟨(join (b := 42984309827)
    (join (b := 41910568003)
      (join (b := 41910568002)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 41910569027)
        (Quick.cover (by decide +kernel))
        (join (b := 41910601795)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 67679289377)
      (join (b := 45131794498)
        (Quick.cover (by decide +kernel))
        (join (b := 53721728066)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 82712757314)
        (Quick.cover (by decide +kernel))
        (join (b := 109555220480)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_39 : Certificate (Complete 580764135829005 39 0 (2^40)) :=
  ⟨(join (b := 44058051651)
    (join (b := 42984309827)
      (join (b := 42984309826)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 42984310851)
        (Quick.cover (by decide +kernel))
        (join (b := 42984343619)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 68753031168)
      (join (b := 46205536322)
        (Quick.cover (by decide +kernel))
        (join (b := 54795469890)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 82712757282)
        (Quick.cover (by decide +kernel))
        (join (b := 107407736832)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_40 : Certificate (Complete 580764135829005 40 0 (2^40)) :=
  ⟨(join (b := 45131793475)
    (join (b := 44058051651)
      (join (b := 44058051650)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 44058052675)
        (Quick.cover (by decide +kernel))
        (join (b := 44058085443)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 69826772992)
      (join (b := 47279278146)
        (Quick.cover (by decide +kernel))
        (join (b := 55869211714)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 83786499105)
        (Quick.cover (by decide +kernel))
        (join (b := 107407736832)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_41 : Certificate (Complete 580764135829005 41 0 (2^40)) :=
  ⟨(join (b := 46205535299)
    (join (b := 45131793475)
      (join (b := 45131793474)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 45131794499)
        (Quick.cover (by decide +kernel))
        (join (b := 45131827267)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 70900514816)
      (join (b := 48353019970)
        (Quick.cover (by decide +kernel))
        (join (b := 56942953537)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 84859159585)
        (Quick.cover (by decide +kernel))
        (join (b := 106333995008)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_42 : Certificate (Complete 580764135829005 42 0 (2^40)) :=
  ⟨(join (b := 47279277123)
    (join (b := 46205535299)
      (join (b := 46205535298)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 46205536323)
        (Quick.cover (by decide +kernel))
        (join (b := 46205569091)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 70901597218)
      (join (b := 49426761794)
        (Quick.cover (by decide +kernel))
        (join (b := 58016695330)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 85932900384)
        (Quick.cover (by decide +kernel))
        (join (b := 104186511360)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_43 : Certificate (Complete 580764135829005 43 0 (2^40)) :=
  ⟨(join (b := 50500503618)
    (join (b := 47279278147)
      (join (b := 47279277122)
        (Quick.cover (by decide +kernel))
        (join (b := 47279277123)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 47279310915)
        (Quick.cover (by decide +kernel))
        (join (b := 48353018947)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 85933982786)
      (join (b := 59090437120)
        (Quick.cover (by decide +kernel))
        (join (b := 71975306272)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 104186511360)
        (Quick.cover (by decide +kernel))
        (join (b := 133177540609)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_44 : Certificate (Complete 580764135829005 44 0 (2^40)) :=
  ⟨(join (b := 51574245442)
    (join (b := 48353019971)
      (join (b := 48353018946)
        (Quick.cover (by decide +kernel))
        (join (b := 48353018947)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 48353052739)
        (Quick.cover (by decide +kernel))
        (join (b := 49426760771)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 87006642176)
      (join (b := 60164146176)
        (Quick.cover (by decide +kernel))
        (join (b := 73047998464)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 102039027712)
        (Quick.cover (by decide +kernel))
        (join (b := 129956315136)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_45 : Certificate (Complete 580764135829005 45 0 (2^40)) :=
  ⟨(join (b := 52647987266)
    (join (b := 49426761795)
      (join (b := 49426760770)
        (Quick.cover (by decide +kernel))
        (join (b := 49426760771)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 49426794563)
        (Quick.cover (by decide +kernel))
        (join (b := 50500502595)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 87007724610)
      (join (b := 61236872225)
        (Quick.cover (by decide +kernel))
        (join (b := 74121740288)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 102039027712)
        (Quick.cover (by decide +kernel))
        (join (b := 128882573312)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_46 : Certificate (Complete 580764135829005 46 0 (2^40)) :=
  ⟨(join (b := 53721729088)
    (join (b := 50500503619)
      (join (b := 50500502594)
        (Quick.cover (by decide +kernel))
        (join (b := 50500502595)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 50500536387)
        (Quick.cover (by decide +kernel))
        (join (b := 51574244419)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 88081433600)
      (join (b := 62310581281)
        (Quick.cover (by decide +kernel))
        (join (b := 75195482112)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 102040110114)
        (Quick.cover (by decide +kernel))
        (join (b := 127809913922)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_47 : Certificate (Complete 580764135829005 47 0 (2^40)) :=
  ⟨(join (b := 54795470882)
    (join (b := 51574245443)
      (join (b := 51574244418)
        (Quick.cover (by decide +kernel))
        (join (b := 51574244419)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 51574278211)
        (Quick.cover (by decide +kernel))
        (join (b := 52647986243)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 89154125824)
      (join (b := 63384322048)
        (Quick.cover (by decide +kernel))
        (join (b := 75195483170)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 102040111170)
        (Quick.cover (by decide +kernel))
        (join (b := 126735089664)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_48 : Certificate (Complete 580764135829005 48 0 (2^40)) :=
  ⟨(join (b := 55869212706)
    (join (b := 52647987267)
      (join (b := 52647986242)
        (Quick.cover (by decide +kernel))
        (join (b := 52647986243)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 52648020035)
        (Quick.cover (by decide +kernel))
        (join (b := 53721728067)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 89154125824)
      (join (b := 64458063872)
        (Quick.cover (by decide +kernel))
        (join (b := 76269223936)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 102040110146)
        (Quick.cover (by decide +kernel))
        (join (b := 123513864192)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_49 : Certificate (Complete 580764135829005 49 0 (2^40)) :=
  ⟨(join (b := 56942954530)
    (join (b := 53721729091)
      (join (b := 53721728066)
        (Quick.cover (by decide +kernel))
        (join (b := 53721728067)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 53721761859)
        (Quick.cover (by decide +kernel))
        (join (b := 54795469891)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 89155239936)
      (join (b := 65531805696)
        (Quick.cover (by decide +kernel))
        (join (b := 77342965760)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 103113851938)
        (Quick.cover (by decide +kernel))
        (join (b := 123513864192)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_50 : Certificate (Complete 580764135829005 50 0 (2^40)) :=
  ⟨(join (b := 58016696320)
    (join (b := 54795470915)
      (join (b := 54795469890)
        (Quick.cover (by decide +kernel))
        (join (b := 54795469891)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 54795503683)
        (Quick.cover (by decide +kernel))
        (join (b := 55869211715)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 90228950050)
      (join (b := 66605547520)
        (Quick.cover (by decide +kernel))
        (join (b := 78416707584)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 104186512384)
        (Quick.cover (by decide +kernel))
        (join (b := 121367429120)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_51 : Certificate (Complete 580764135829005 51 0 (2^40)) :=
  ⟨(join (b := 59090437187)
    (join (b := 55869212739)
      (join (b := 55869211714)
        (Quick.cover (by decide +kernel))
        (join (b := 55869211715)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 55869245507)
        (Quick.cover (by decide +kernel))
        (join (b := 56942953539)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 91301644288)
      (join (b := 67679289344)
        (Quick.cover (by decide +kernel))
        (join (b := 79490449408)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 105260253216)
        (Quick.cover (by decide +kernel))
        (join (b := 121366380544)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_52 : Certificate (Complete 580764135829005 52 0 (2^40)) :=
  ⟨(join (b := 60164179010)
    (join (b := 56942954563)
      (join (b := 56942953538)
        (Quick.cover (by decide +kernel))
        (join (b := 56942953539)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 56942987331)
        (Quick.cover (by decide +kernel))
        (join (b := 58016695363)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 92375351296)
      (join (b := 67680371778)
        (Quick.cover (by decide +kernel))
        (join (b := 79491531842)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 105260253184)
        (Quick.cover (by decide +kernel))
        (join (b := 119218929664)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_53 : Certificate (Complete 580764135829005 53 0 (2^40)) :=
  ⟨(join (b := 61237920834)
    (join (b := 58016696387)
      (join (b := 58016695362)
        (Quick.cover (by decide +kernel))
        (join (b := 58016695363)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 58016729155)
        (Quick.cover (by decide +kernel))
        (join (b := 59090437187)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 93449093120)
      (join (b := 68754113602)
        (Quick.cover (by decide +kernel))
        (join (b := 80565273634)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 119219980355)
        (join (b := 106333995008)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))
        (join (b := 143914958848)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c44_54 : Certificate (Complete 580764135829005 54 0 (2^40)) :=
  ⟨(join (b := 62311662658)
    (join (b := 59090438211)
      (join (b := 59090437186)
        (Quick.cover (by decide +kernel))
        (join (b := 59090437187)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 59090470979)
        (Quick.cover (by decide +kernel))
        (join (b := 60164179011)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 93450175554)
      (join (b := 69827855426)
        (Quick.cover (by decide +kernel))
        (join (b := 81639015456)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 120292638720)
        (join (b := 106335077442)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))
        (join (b := 142842265600)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 2000000 in
theorem e44 : Early 580764135829005 := by
  intro m hm h
  change m ≤ 54 at h
  interval_cases m
  · exact c44_1.proved
  · exact c44_2.proved
  · exact c44_3.proved
  · exact c44_4.proved
  · exact c44_5.proved
  · exact c44_6.proved
  · exact c44_7.proved
  · exact c44_8.proved
  · exact c44_9.proved
  · exact c44_10.proved
  · exact c44_11.proved
  · exact c44_12.proved
  · exact c44_13.proved
  · exact c44_14.proved
  · exact c44_15.proved
  · exact c44_16.proved
  · exact c44_17.proved
  · exact c44_18.proved
  · exact c44_19.proved
  · exact c44_20.proved
  · exact c44_21.proved
  · exact c44_22.proved
  · exact c44_23.proved
  · exact c44_24.proved
  · exact c44_25.proved
  · exact c44_26.proved
  · exact c44_27.proved
  · exact c44_28.proved
  · exact c44_29.proved
  · exact c44_30.proved
  · exact c44_31.proved
  · exact c44_32.proved
  · exact c44_33.proved
  · exact c44_34.proved
  · exact c44_35.proved
  · exact c44_36.proved
  · exact c44_37.proved
  · exact c44_38.proved
  · exact c44_39.proved
  · exact c44_40.proved
  · exact c44_41.proved
  · exact c44_42.proved
  · exact c44_43.proved
  · exact c44_44.proved
  · exact c44_45.proved
  · exact c44_46.proved
  · exact c44_47.proved
  · exact c44_48.proved
  · exact c44_49.proved
  · exact c44_50.proved
  · exact c44_51.proved
  · exact c44_52.proved
  · exact c44_53.proved
  · exact c44_54.proved

-- Degree 40. Exclude each possible first nonzero index up to 44.
def c40_1 : Certificate (Complete 581572828541668 1 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c40_2 : Certificate (Complete 581572828541668 2 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c40_3 : Certificate (Complete 581572828541668 3 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c40_4 : Certificate (Complete 581572828541668 4 0 (2^40)) :=
  ⟨(join (b := 27951890432)
    (Quick.cover (by decide +kernel))
    (Quick.cover (by decide +kernel)))⟩

def c40_5 : Certificate (Complete 581572828541668 5 0 (2^40)) :=
  ⟨(join (b := 13993313347)
    (Quick.cover (by decide +kernel))
    (Quick.cover (by decide +kernel)))⟩

set_option maxHeartbeats 8000000 in
def c40_6 : Certificate (Complete 581572828541668 6 0 (2^40)) :=
  ⟨(join (b := 10772055072)
    (Quick.cover (by decide +kernel))
    (join (b := 49426726912)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c40_7 : Certificate (Complete 581572828541668 7 0 (2^40)) :=
  ⟨(join (b := 9698313283)
    (Quick.cover (by decide +kernel))
    (join (b := 18288247904)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c40_8 : Certificate (Complete 581572828541668 8 0 (2^40)) :=
  ⟨(join (b := 13993314371)
    (join (b := 10770972673)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 52647986242)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c40_9 : Certificate (Complete 581572828541668 9 0 (2^40)) :=
  ⟨(join (b := 12919539746)
    (join (b := 10772056130)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 23656923136)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c40_10 : Certificate (Complete 581572828541668 10 0 (2^40)) :=
  ⟨(join (b := 11845829699)
    (join (b := 11845796930)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 15067022370)
      (Quick.cover (by decide +kernel))
      (join (b := 29025667138)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c40_11 : Certificate (Complete 581572828541668 11 0 (2^40)) :=
  ⟨(join (b := 13993314371)
    (join (b := 12919538754)
      (Quick.cover (by decide +kernel))
      (join (b := 12919539779)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 20435732546)
      (Quick.cover (by decide +kernel))
      (join (b := 56942952448)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c40_12 : Certificate (Complete 581572828541668 12 0 (2^40)) :=
  ⟨(join (b := 15067022369)
    (join (b := 13993280578)
      (Quick.cover (by decide +kernel))
      (join (b := 13993281602)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 27951924290)
      (join (b := 17214506017)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 94522834944)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c40_13 : Certificate (Complete 581572828541668 13 0 (2^40)) :=
  ⟨(join (b := 15067056227)
    (join (b := 15067022402)
      (Quick.cover (by decide +kernel))
      (join (b := 15067023426)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 24729617408)
      (join (b := 17214506018)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 59089354752)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c40_14 : Certificate (Complete 581572828541668 14 0 (2^40)) :=
  ⟨(join (b := 16140796995)
    (join (b := 16140764226)
      (Quick.cover (by decide +kernel))
      (join (b := 16140765218)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 21509473379)
      (join (b := 17214507075)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 38689343552)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c40_15 : Certificate (Complete 581572828541668 15 0 (2^40)) :=
  ⟨(join (b := 17214539843)
    (join (b := 17214506051)
      (join (b := 17214506050)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 17214507075)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 22583215170)
      (join (b := 18288248899)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 37615600674)
        (Quick.cover (by decide +kernel))
        (join (b := 100965285888)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_16 : Certificate (Complete 581572828541668 16 0 (2^40)) :=
  ⟨(join (b := 18288281667)
    (join (b := 18288247875)
      (join (b := 18288247874)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 18288248899)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 22583216195)
      (join (b := 19361990722)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 35468118082)
        (Quick.cover (by decide +kernel))
        (join (b := 84860207104)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_17 : Certificate (Complete 581572828541668 17 0 (2^40)) :=
  ⟨(join (b := 19362022467)
    (join (b := 19361989699)
      (join (b := 19361989698)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 19361990723)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 22583216195)
      (join (b := 20435731523)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 33319552000)
        (Quick.cover (by decide +kernel))
        (join (b := 64459145216)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_18 : Certificate (Complete 581572828541668 18 0 (2^40)) :=
  ⟨(join (b := 20435764290)
    (join (b := 20435731523)
      (join (b := 20435731522)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 20435732547)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 23656958019)
      (join (b := 21509473347)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 34393292832)
        (Quick.cover (by decide +kernel))
        (join (b := 62310580224)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_19 : Certificate (Complete 581572828541668 19 0 (2^40)) :=
  ⟨(join (b := 21509474432)
    (join (b := 21509473347)
      (join (b := 21509473346)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 21509474371)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 24730699842)
      (join (b := 22583215171)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 34394341376)
        (Quick.cover (by decide +kernel))
        (join (b := 59089388577)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_20 : Certificate (Complete 581572828541668 20 0 (2^40)) :=
  ⟨(join (b := 23656956994)
    (join (b := 22583215171)
      (join (b := 22583215170)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 22583216195)
        (Quick.cover (by decide +kernel))
        (join (b := 22583216227)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 34393292800)
      (join (b := 25803359264)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 52647986242)
        (Quick.cover (by decide +kernel))
        (join (b := 106335043584)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_21 : Certificate (Complete 581572828541668 21 0 (2^40)) :=
  ⟨(join (b := 24730698787)
    (join (b := 23656956995)
      (join (b := 23656956994)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 23656958019)
        (Quick.cover (by decide +kernel))
        (join (b := 23656958051)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 34394375234)
      (join (b := 26877100032)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 51573161984)
        (Quick.cover (by decide +kernel))
        (join (b := 98817802240)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_22 : Certificate (Complete 581572828541668 22 0 (2^40)) :=
  ⟨(join (b := 25804440610)
    (join (b := 24730698819)
      (join (b := 24730698818)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 24730699843)
        (Quick.cover (by decide +kernel))
        (join (b := 24730699875)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 33320634435)
      (join (b := 26878183491)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 48353018946)
        (Quick.cover (by decide +kernel))
        (join (b := 84859158528)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_23 : Certificate (Complete 581572828541668 23 0 (2^40)) :=
  ⟨(join (b := 26878182434)
    (join (b := 25804440643)
      (join (b := 25804440642)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 25804441667)
        (Quick.cover (by decide +kernel))
        (join (b := 25804441699)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 34394406912)
      (join (b := 27951925315)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 50499420160)
        (Quick.cover (by decide +kernel))
        (join (b := 82711674880)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_24 : Certificate (Complete 581572828541668 24 0 (2^40)) :=
  ⟨(join (b := 27951924258)
    (join (b := 26878182467)
      (join (b := 26878182466)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 26878183491)
        (Quick.cover (by decide +kernel))
        (join (b := 26878183522)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 35468117059)
      (join (b := 29025667138)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 50500468736)
        (Quick.cover (by decide +kernel))
        (join (b := 79491531840)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_25 : Certificate (Complete 581572828541668 25 0 (2^40)) :=
  ⟨(join (b := 29025666082)
    (join (b := 27951924291)
      (join (b := 27951924290)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 27951925315)
        (Quick.cover (by decide +kernel))
        (join (b := 27951925316)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 36541858882)
      (join (b := 30099408963)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 50499455042)
        (Quick.cover (by decide +kernel))
        (join (b := 77344049184)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_26 : Certificate (Complete 581572828541668 26 0 (2^40)) :=
  ⟨(join (b := 30099407906)
    (join (b := 29025666115)
      (join (b := 29025666114)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 29025667139)
        (Quick.cover (by decide +kernel))
        (join (b := 29025667140)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 37615600706)
      (join (b := 31173150787)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 51573194752)
        (Quick.cover (by decide +kernel))
        (join (b := 76269224960)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_27 : Certificate (Complete 581572828541668 27 0 (2^40)) :=
  ⟨(join (b := 31173149730)
    (join (b := 30099407939)
      (join (b := 30099407938)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 30099408963)
        (Quick.cover (by decide +kernel))
        (join (b := 30099408964)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 38689342530)
      (join (b := 32246892611)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 52646903809)
        (Quick.cover (by decide +kernel))
        (join (b := 75195482112)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_28 : Certificate (Complete 581572828541668 28 0 (2^40)) :=
  ⟨(join (b := 32246891554)
    (join (b := 31173149763)
      (join (b := 31173149762)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 31173150787)
        (Quick.cover (by decide +kernel))
        (join (b := 31173150788)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 52647986242)
      (join (b := 33320634434)
        (Quick.cover (by decide +kernel))
        (join (b := 39763084354)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 73047998464)
        (Quick.cover (by decide +kernel))
        (join (b := 112776445952)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_29 : Certificate (Complete 581572828541668 29 0 (2^40)) :=
  ⟨(join (b := 33320633378)
    (join (b := 32246891587)
      (join (b := 32246891586)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 32246892611)
        (Quick.cover (by decide +kernel))
        (join (b := 32246892612)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 53721728034)
      (join (b := 34394376258)
        (Quick.cover (by decide +kernel))
        (join (b := 40836826146)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71974256640)
        (Quick.cover (by decide +kernel))
        (join (b := 109555220480)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_30 : Certificate (Complete 581572828541668 30 0 (2^40)) :=
  ⟨(join (b := 34394375202)
    (join (b := 33320633411)
      (join (b := 33320633410)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 33320634435)
        (Quick.cover (by decide +kernel))
        (join (b := 33320634436)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 54795437089)
      (join (b := 35468118080)
        (Quick.cover (by decide +kernel))
        (join (b := 41910567970)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 70901597250)
        (Quick.cover (by decide +kernel))
        (join (b := 106333995008)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_31 : Certificate (Complete 581572828541668 31 0 (2^40)) :=
  ⟨(join (b := 35468117026)
    (join (b := 34394375235)
      (join (b := 34394375234)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 34394376259)
        (Quick.cover (by decide +kernel))
        (join (b := 34394376260)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 55868130338)
      (join (b := 36541859906)
        (Quick.cover (by decide +kernel))
        (join (b := 42984309794)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 70901596160)
        (Quick.cover (by decide +kernel))
        (join (b := 104186511360)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_32 : Certificate (Complete 581572828541668 32 0 (2^40)) :=
  ⟨(join (b := 36541858850)
    (join (b := 35468117059)
      (join (b := 35468117058)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 35468118083)
        (Quick.cover (by decide +kernel))
        (join (b := 35468118084)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 56941871104)
      (join (b := 37615600707)
        (Quick.cover (by decide +kernel))
        (join (b := 44057003040)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 70901597250)
        (Quick.cover (by decide +kernel))
        (join (b := 102040076288)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_33 : Certificate (Complete 581572828541668 33 0 (2^40)) :=
  ⟨(join (b := 37615600674)
    (join (b := 36541858883)
      (join (b := 36541858882)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 36541859907)
        (Quick.cover (by decide +kernel))
        (join (b := 36541859908)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 56942954560)
      (join (b := 38689342531)
        (Quick.cover (by decide +kernel))
        (join (b := 45130712097)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975339074)
        (Quick.cover (by decide +kernel))
        (join (b := 99892592640)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_34 : Certificate (Complete 581572828541668 34 0 (2^40)) :=
  ⟨(join (b := 38689342498)
    (join (b := 37615600707)
      (join (b := 37615600706)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 37615601731)
        (Quick.cover (by decide +kernel))
        (join (b := 37615601732)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 58016695330)
      (join (b := 39763084355)
        (Quick.cover (by decide +kernel))
        (join (b := 46204452865)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975339074)
        (Quick.cover (by decide +kernel))
        (join (b := 98817802240)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_35 : Certificate (Complete 581572828541668 35 0 (2^40)) :=
  ⟨(join (b := 39763084322)
    (join (b := 38689342531)
      (join (b := 38689342530)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 38689343555)
        (Quick.cover (by decide +kernel))
        (join (b := 38689343556)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 59089354752)
      (join (b := 40836826179)
        (Quick.cover (by decide +kernel))
        (join (b := 47278194688)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975340098)
        (Quick.cover (by decide +kernel))
        (join (b := 95596576768)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_36 : Certificate (Complete 581572828541668 36 0 (2^40)) :=
  ⟨(join (b := 41910568003)
    (join (b := 39763085379)
      (join (b := 39763084354)
        (Quick.cover (by decide +kernel))
        (join (b := 39763084355)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 39763085380)
        (Quick.cover (by decide +kernel))
        (join (b := 40836826146)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 73049080898)
      (join (b := 48351936512)
        (Quick.cover (by decide +kernel))
        (join (b := 60163096576)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 94522834944)
        (Quick.cover (by decide +kernel))
        (join (b := 125662430240)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_37 : Certificate (Complete 581572828541668 37 0 (2^40)) :=
  ⟨(join (b := 42984309827)
    (join (b := 40836827203)
      (join (b := 40836826178)
        (Quick.cover (by decide +kernel))
        (join (b := 40836826179)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 40836827204)
        (Quick.cover (by decide +kernel))
        (join (b := 41910567970)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 74121774114)
      (join (b := 49425678336)
        (Quick.cover (by decide +kernel))
        (join (b := 61236838400)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 93449093120)
        (Quick.cover (by decide +kernel))
        (join (b := 123514946560)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_38 : Certificate (Complete 581572828541668 38 0 (2^40)) :=
  ⟨(join (b := 44058051651)
    (join (b := 41910569027)
      (join (b := 41910568002)
        (Quick.cover (by decide +kernel))
        (join (b := 41910568003)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 41910569028)
        (Quick.cover (by decide +kernel))
        (join (b := 42984309794)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 75195482112)
      (join (b := 50499420160)
        (Quick.cover (by decide +kernel))
        (join (b := 61237952512)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 91302691904)
        (Quick.cover (by decide +kernel))
        (join (b := 122473676800)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_39 : Certificate (Complete 581572828541668 39 0 (2^40)) :=
  ⟨(join (b := 45131793475)
    (join (b := 42984310851)
      (join (b := 42984309826)
        (Quick.cover (by decide +kernel))
        (join (b := 42984309827)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 42984310852)
        (Quick.cover (by decide +kernel))
        (join (b := 44058051618)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 76269223936)
      (join (b := 51573161984)
        (Quick.cover (by decide +kernel))
        (join (b := 62311663616)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 91301609472)
        (Quick.cover (by decide +kernel))
        (join (b := 120293721155)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_40 : Certificate (Complete 581572828541668 40 0 (2^40)) :=
  ⟨(join (b := 46205535298)
    (join (b := 44058052675)
      (join (b := 44058051650)
        (Quick.cover (by decide +kernel))
        (join (b := 44058051651)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 44058052676)
        (Quick.cover (by decide +kernel))
        (join (b := 45131793442)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 75196564546)
      (join (b := 51574244418)
        (Quick.cover (by decide +kernel))
        (join (b := 63384322048)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 89155208256)
        (Quick.cover (by decide +kernel))
        (join (b := 117072495650)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_41 : Certificate (Complete 581572828541668 41 0 (2^40)) :=
  ⟨(join (b := 47279277122)
    (join (b := 45131794499)
      (join (b := 45131793474)
        (Quick.cover (by decide +kernel))
        (join (b := 45131793475)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 45131794500)
        (Quick.cover (by decide +kernel))
        (join (b := 46205535266)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 76270306369)
      (join (b := 52647986242)
        (Quick.cover (by decide +kernel))
        (join (b := 64458063872)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 90228949024)
        (Quick.cover (by decide +kernel))
        (join (b := 115998752768)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_42 : Certificate (Complete 581572828541668 42 0 (2^40)) :=
  ⟨(join (b := 48353018946)
    (join (b := 46205536323)
      (join (b := 46205535298)
        (Quick.cover (by decide +kernel))
        (join (b := 46205535299)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 46205536324)
        (Quick.cover (by decide +kernel))
        (join (b := 47279277090)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 77344014336)
      (join (b := 53721728066)
        (Quick.cover (by decide +kernel))
        (join (b := 65531805696)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 91302659105)
        (Quick.cover (by decide +kernel))
        (join (b := 114923929600)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_43 : Certificate (Complete 581572828541668 43 0 (2^40)) :=
  ⟨(join (b := 49426760770)
    (join (b := 47279278147)
      (join (b := 47279277122)
        (Quick.cover (by decide +kernel))
        (join (b := 47279277123)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 47279278148)
        (Quick.cover (by decide +kernel))
        (join (b := 48353018914)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 78416708641)
      (join (b := 54795469890)
        (Quick.cover (by decide +kernel))
        (join (b := 66605547520)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 91302691874)
        (Quick.cover (by decide +kernel))
        (join (b := 112777528386)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c40_44 : Certificate (Complete 581572828541668 44 0 (2^40)) :=
  ⟨(join (b := 50500502594)
    (join (b := 48353019971)
      (join (b := 48353018946)
        (Quick.cover (by decide +kernel))
        (join (b := 48353018947)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 48353019972)
        (Quick.cover (by decide +kernel))
        (join (b := 49426760738)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 79490449408)
      (join (b := 55869211714)
        (Quick.cover (by decide +kernel))
        (join (b := 66606662656)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 92375384064)
        (Quick.cover (by decide +kernel))
        (join (b := 111702704128)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 2000000 in
theorem e40 : Early 581572828541668 := by
  intro m hm h
  change m ≤ 44 at h
  interval_cases m
  · exact c40_1.proved
  · exact c40_2.proved
  · exact c40_3.proved
  · exact c40_4.proved
  · exact c40_5.proved
  · exact c40_6.proved
  · exact c40_7.proved
  · exact c40_8.proved
  · exact c40_9.proved
  · exact c40_10.proved
  · exact c40_11.proved
  · exact c40_12.proved
  · exact c40_13.proved
  · exact c40_14.proved
  · exact c40_15.proved
  · exact c40_16.proved
  · exact c40_17.proved
  · exact c40_18.proved
  · exact c40_19.proved
  · exact c40_20.proved
  · exact c40_21.proved
  · exact c40_22.proved
  · exact c40_23.proved
  · exact c40_24.proved
  · exact c40_25.proved
  · exact c40_26.proved
  · exact c40_27.proved
  · exact c40_28.proved
  · exact c40_29.proved
  · exact c40_30.proved
  · exact c40_31.proved
  · exact c40_32.proved
  · exact c40_33.proved
  · exact c40_34.proved
  · exact c40_35.proved
  · exact c40_36.proved
  · exact c40_37.proved
  · exact c40_38.proved
  · exact c40_39.proved
  · exact c40_40.proved
  · exact c40_41.proved
  · exact c40_42.proved
  · exact c40_43.proved
  · exact c40_44.proved

-- Degree 46. Exclude each possible first nonzero index up to 44.
def c46_1 : Certificate (Complete 581627313765387 1 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c46_2 : Certificate (Complete 581627313765387 2 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c46_3 : Certificate (Complete 581627313765387 3 0 (2^40)) :=
  ⟨(Quick.cover (by decide +kernel))⟩

def c46_4 : Certificate (Complete 581627313765387 4 0 (2^40)) :=
  ⟨(join (b := 25837995104)
    (Quick.cover (by decide +kernel))
    (Quick.cover (by decide +kernel)))⟩

def c46_5 : Certificate (Complete 581627313765387 5 0 (2^40)) :=
  ⟨(join (b := 13993313347)
    (Quick.cover (by decide +kernel))
    (Quick.cover (by decide +kernel)))⟩

set_option maxHeartbeats 8000000 in
def c46_6 : Certificate (Complete 581627313765387 6 0 (2^40)) :=
  ⟨(join (b := 10771006498)
    (Quick.cover (by decide +kernel))
    (join (b := 45165314048)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c46_7 : Certificate (Complete 581627313765387 7 0 (2^40)) :=
  ⟨(join (b := 9698313282)
    (Quick.cover (by decide +kernel))
    (join (b := 18287199232)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c46_8 : Certificate (Complete 581627313765387 8 0 (2^40)) :=
  ⟨(join (b := 13993281602)
    (join (b := 9731833856)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 43017864258)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c46_9 : Certificate (Complete 581627313765387 9 0 (2^40)) :=
  ⟨(join (b := 12919538754)
    (join (b := 10772056130)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 22583215138)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
def c46_10 : Certificate (Complete 581627313765387 10 0 (2^40)) :=
  ⟨(join (b := 11845829698)
    (join (b := 11845796930)
      (Quick.cover (by decide +kernel))
      (Quick.cover (by decide +kernel)))
    (join (b := 15067022369)
      (Quick.cover (by decide +kernel))
      (join (b := 29024583680)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c46_11 : Certificate (Complete 581627313765387 11 0 (2^40)) :=
  ⟨(join (b := 13993314371)
    (join (b := 12919538754)
      (Quick.cover (by decide +kernel))
      (join (b := 12919539779)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 20435732546)
      (Quick.cover (by decide +kernel))
      (join (b := 56942952448)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c46_12 : Certificate (Complete 581627313765387 12 0 (2^40)) :=
  ⟨(join (b := 15067022369)
    (join (b := 13993280578)
      (Quick.cover (by decide +kernel))
      (join (b := 13993281602)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 27951924258)
      (join (b := 17214506017)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 92376433730)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c46_13 : Certificate (Complete 581627313765387 13 0 (2^40)) :=
  ⟨(join (b := 15067056195)
    (join (b := 15067022402)
      (Quick.cover (by decide +kernel))
      (join (b := 15067023426)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 21509474371)
      (join (b := 16140798018)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 45131793474)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c46_14 : Certificate (Complete 581627313765387 14 0 (2^40)) :=
  ⟨(join (b := 16140796995)
    (join (b := 16140764226)
      (Quick.cover (by decide +kernel))
      (join (b := 16140765218)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 21509473346)
      (join (b := 17214507075)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 37615566848)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
def c46_15 : Certificate (Complete 581627313765387 15 0 (2^40)) :=
  ⟨(join (b := 17214539843)
    (join (b := 17214506051)
      (join (b := 17214506050)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 17214507075)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 22583215170)
      (join (b := 18288248899)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 37614518272)
        (Quick.cover (by decide +kernel))
        (join (b := 98818884672)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_16 : Certificate (Complete 581627313765387 16 0 (2^40)) :=
  ⟨(join (b := 18288281667)
    (join (b := 18288247875)
      (join (b := 18288247874)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 18288248899)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 22583216194)
      (join (b := 19361990722)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 35468117058)
        (Quick.cover (by decide +kernel))
        (join (b := 81637933088)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_17 : Certificate (Complete 581627313765387 17 0 (2^40)) :=
  ⟨(join (b := 19362022466)
    (join (b := 19361989699)
      (join (b := 19361989698)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 19361990723)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 22583216195)
      (join (b := 20435731523)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 33319552000)
        (Quick.cover (by decide +kernel))
        (join (b := 64458063872)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_18 : Certificate (Complete 581627313765387 18 0 (2^40)) :=
  ⟨(join (b := 20435732579)
    (join (b := 20435731523)
      (join (b := 20435731522)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 20435732547)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 23655874560)
      (join (b := 21509473346)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 32245809184)
        (Quick.cover (by decide +kernel))
        (join (b := 56942919680)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_19 : Certificate (Complete 581627313765387 19 0 (2^40)) :=
  ⟨(join (b := 21509474403)
    (join (b := 21509473347)
      (join (b := 21509473346)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 21509474371)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel))))
    (join (b := 23658039395)
      (join (b := 22583215170)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 32246891587)
        (Quick.cover (by decide +kernel))
        (join (b := 53721728064)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_20 : Certificate (Complete 581627313765387 20 0 (2^40)) :=
  ⟨(join (b := 23656956994)
    (join (b := 22583215171)
      (join (b := 22583215170)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 22583216195)
        (Quick.cover (by decide +kernel))
        (join (b := 22583216227)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 33320633410)
      (join (b := 25803358208)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 51574244386)
        (Quick.cover (by decide +kernel))
        (join (b := 104186512384)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_21 : Certificate (Complete 581627313765387 21 0 (2^40)) :=
  ⟨(join (b := 24730698786)
    (join (b := 23656956995)
      (join (b := 23656956994)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 23656958019)
        (Quick.cover (by decide +kernel))
        (join (b := 23656958051)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 32246892578)
      (join (b := 25804441666)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 47279277123)
        (Quick.cover (by decide +kernel))
        (join (b := 90261422080)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_22 : Certificate (Complete 581627313765387 22 0 (2^40)) :=
  ⟨(join (b := 25804440610)
    (join (b := 24730698819)
      (join (b := 24730698818)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 24730699843)
        (Quick.cover (by decide +kernel))
        (join (b := 24730699875)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 33320634435)
      (join (b := 26878183491)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 48353018946)
        (Quick.cover (by decide +kernel))
        (join (b := 84859158528)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_23 : Certificate (Complete 581627313765387 23 0 (2^40)) :=
  ⟨(join (b := 26878182434)
    (join (b := 25804440643)
      (join (b := 25804440642)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 25804441667)
        (Quick.cover (by decide +kernel))
        (join (b := 25804441668)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 34394375235)
      (join (b := 27951925315)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 49460316160)
        (Quick.cover (by decide +kernel))
        (join (b := 82711674880)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_24 : Certificate (Complete 581627313765387 24 0 (2^40)) :=
  ⟨(join (b := 27951924258)
    (join (b := 26878182467)
      (join (b := 26878182466)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 26878183491)
        (Quick.cover (by decide +kernel))
        (join (b := 26878183492)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 35468117058)
      (join (b := 29025667139)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 49426760738)
        (Quick.cover (by decide +kernel))
        (join (b := 78417791040)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_25 : Certificate (Complete 581627313765387 25 0 (2^40)) :=
  ⟨(join (b := 29025666082)
    (join (b := 27951924291)
      (join (b := 27951924290)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 27951925315)
        (Quick.cover (by decide +kernel))
        (join (b := 27951925316)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 36541858880)
      (join (b := 30099407939)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 50499455009)
        (Quick.cover (by decide +kernel))
        (join (b := 77342966784)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_26 : Certificate (Complete 581627313765387 26 0 (2^40)) :=
  ⟨(join (b := 30099407906)
    (join (b := 29025666115)
      (join (b := 29025666114)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 29025667139)
        (Quick.cover (by decide +kernel))
        (join (b := 29025667140)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 37615600674)
      (join (b := 31173149763)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 51573162016)
        (Quick.cover (by decide +kernel))
        (join (b := 75196564514)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_27 : Certificate (Complete 581627313765387 27 0 (2^40)) :=
  ⟨(join (b := 31173149730)
    (join (b := 30099407939)
      (join (b := 30099407938)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 30099408963)
        (Quick.cover (by decide +kernel))
        (join (b := 30099408964)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 51574244418)
      (join (b := 32246891587)
        (Quick.cover (by decide +kernel))
        (join (b := 38689342498)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 74121740288)
        (Quick.cover (by decide +kernel))
        (join (b := 116031225856)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_28 : Certificate (Complete 581627313765387 28 0 (2^40)) :=
  ⟨(join (b := 32246891554)
    (join (b := 31173149763)
      (join (b := 31173149762)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 31173150787)
        (Quick.cover (by decide +kernel))
        (join (b := 31173150788)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 52647986176)
      (join (b := 33320633411)
        (Quick.cover (by decide +kernel))
        (join (b := 39763084288)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975339074)
        (Quick.cover (by decide +kernel))
        (join (b := 112776445952)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_29 : Certificate (Complete 581627313765387 29 0 (2^40)) :=
  ⟨(join (b := 33320633378)
    (join (b := 32246891587)
      (join (b := 32246891586)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 32246892611)
        (Quick.cover (by decide +kernel))
        (join (b := 32246892612)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 53721695266)
      (join (b := 34394375235)
        (Quick.cover (by decide +kernel))
        (join (b := 40836793376)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 70901597250)
        (Quick.cover (by decide +kernel))
        (join (b := 108481478656)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_30 : Certificate (Complete 581627313765387 30 0 (2^40)) :=
  ⟨(join (b := 34394375202)
    (join (b := 33320633411)
      (join (b := 33320633410)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 33320634435)
        (Quick.cover (by decide +kernel))
        (join (b := 33320634436)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 54794387457)
      (join (b := 35468117059)
        (Quick.cover (by decide +kernel))
        (join (b := 41909520384)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 70900514816)
        (Quick.cover (by decide +kernel))
        (join (b := 105260253184)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_31 : Certificate (Complete 581627313765387 31 0 (2^40)) :=
  ⟨(join (b := 35468117026)
    (join (b := 34394375235)
      (join (b := 34394375234)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 34394376259)
        (Quick.cover (by decide +kernel))
        (join (b := 34394376260)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 55868129280)
      (join (b := 36541858883)
        (Quick.cover (by decide +kernel))
        (join (b := 42983261216)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 69827856451)
        (Quick.cover (by decide +kernel))
        (join (b := 103112769536)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_32 : Certificate (Complete 581627313765387 32 0 (2^40)) :=
  ⟨(join (b := 36541858850)
    (join (b := 35468117059)
      (join (b := 35468117058)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 35468118083)
        (Quick.cover (by decide +kernel))
        (join (b := 35468118084)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 55869212738)
      (join (b := 37615600707)
        (Quick.cover (by decide +kernel))
        (join (b := 44056970274)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 70901597218)
        (Quick.cover (by decide +kernel))
        (join (b := 100966401090)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_33 : Certificate (Complete 581627313765387 33 0 (2^40)) :=
  ⟨(join (b := 37615600674)
    (join (b := 36541858883)
      (join (b := 36541858882)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 36541859907)
        (Quick.cover (by decide +kernel))
        (join (b := 36541859908)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 56942953538)
      (join (b := 38689342531)
        (Quick.cover (by decide +kernel))
        (join (b := 45130711073)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975339042)
        (Quick.cover (by decide +kernel))
        (join (b := 99891544064)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_34 : Certificate (Complete 581627313765387 34 0 (2^40)) :=
  ⟨(join (b := 38689342498)
    (join (b := 37615600707)
      (join (b := 37615600706)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 37615601731)
        (Quick.cover (by decide +kernel))
        (join (b := 37615601732)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 58015612928)
      (join (b := 39763084354)
        (Quick.cover (by decide +kernel))
        (join (b := 45131794496)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975305216)
        (Quick.cover (by decide +kernel))
        (join (b := 96670318592)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_35 : Certificate (Complete 581627313765387 35 0 (2^40)) :=
  ⟨(join (b := 39763084322)
    (join (b := 38689342531)
      (join (b := 38689342530)
        (Quick.cover (by decide +kernel))
        (Quick.cover (by decide +kernel)))
      (join (b := 38689343555)
        (Quick.cover (by decide +kernel))
        (join (b := 38689343556)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 58016728064)
      (join (b := 40836826178)
        (Quick.cover (by decide +kernel))
        (join (b := 46205536256)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 71975340098)
        (Quick.cover (by decide +kernel))
        (join (b := 94523917378)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_36 : Certificate (Complete 581627313765387 36 0 (2^40)) :=
  ⟨(join (b := 41910567970)
    (join (b := 39763085379)
      (join (b := 39763084354)
        (Quick.cover (by decide +kernel))
        (join (b := 39763084355)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 39763085380)
        (Quick.cover (by decide +kernel))
        (join (b := 40836826145)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 71974256641)
      (join (b := 47278194688)
        (Quick.cover (by decide +kernel))
        (join (b := 58016695362)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 90227867648)
        (Quick.cover (by decide +kernel))
        (join (b := 121366380544)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_37 : Certificate (Complete 581627313765387 37 0 (2^40)) :=
  ⟨(join (b := 42984309794)
    (join (b := 40836827203)
      (join (b := 40836826178)
        (Quick.cover (by decide +kernel))
        (join (b := 40836826179)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 40836827204)
        (Quick.cover (by decide +kernel))
        (join (b := 41910567969)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 73047998464)
      (join (b := 48351936512)
        (Quick.cover (by decide +kernel))
        (join (b := 59090437186)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 90227867648)
        (Quick.cover (by decide +kernel))
        (join (b := 120293722178)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_38 : Certificate (Complete 581627313765387 38 0 (2^40)) :=
  ⟨(join (b := 44058051618)
    (join (b := 41910569027)
      (join (b := 41910568002)
        (Quick.cover (by decide +kernel))
        (join (b := 41910568003)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 41910569028)
        (Quick.cover (by decide +kernel))
        (join (b := 42984309793)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 73049080896)
      (join (b := 49425678336)
        (Quick.cover (by decide +kernel))
        (join (b := 60164178978)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 89154125824)
        (Quick.cover (by decide +kernel))
        (join (b := 119218897920)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_39 : Certificate (Complete 581627313765387 39 0 (2^40)) :=
  ⟨(join (b := 45131793442)
    (join (b := 42984310851)
      (join (b := 42984309826)
        (Quick.cover (by decide +kernel))
        (join (b := 42984309827)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 42984310852)
        (Quick.cover (by decide +kernel))
        (join (b := 44058051617)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 74122821632)
      (join (b := 50499420160)
        (Quick.cover (by decide +kernel))
        (join (b := 61237919744)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 88081500224)
        (Quick.cover (by decide +kernel))
        (join (b := 118145155072)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_40 : Certificate (Complete 581627313765387 40 0 (2^40)) :=
  ⟨(join (b := 46205535266)
    (join (b := 44058052675)
      (join (b := 44058051650)
        (Quick.cover (by decide +kernel))
        (join (b := 44058051651)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 44058052676)
        (Quick.cover (by decide +kernel))
        (join (b := 45131793441)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 75195482112)
      (join (b := 50501552128)
        (Quick.cover (by decide +kernel))
        (join (b := 62310614049)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 88081466435)
        (Quick.cover (by decide +kernel))
        (join (b := 114925012992)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_41 : Certificate (Complete 581627313765387 41 0 (2^40)) :=
  ⟨(join (b := 47279277090)
    (join (b := 45131794499)
      (join (b := 45131793474)
        (Quick.cover (by decide +kernel))
        (join (b := 45131793475)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 45131794500)
        (Quick.cover (by decide +kernel))
        (join (b := 46205535265)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 76269223936)
      (join (b := 51574278211)
        (Quick.cover (by decide +kernel))
        (join (b := 63384322049)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 89155208258)
        (Quick.cover (by decide +kernel))
        (join (b := 113850187776)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_42 : Certificate (Complete 581627313765387 42 0 (2^40)) :=
  ⟨(join (b := 48353018914)
    (join (b := 46205536323)
      (join (b := 46205535298)
        (Quick.cover (by decide +kernel))
        (join (b := 46205535299)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 46205536324)
        (Quick.cover (by decide +kernel))
        (join (b := 47279277089)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 76269256704)
      (join (b := 52648019008)
        (Quick.cover (by decide +kernel))
        (join (b := 64458063872)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 89155208258)
        (Quick.cover (by decide +kernel))
        (join (b := 111703752704)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_43 : Certificate (Complete 581627313765387 43 0 (2^40)) :=
  ⟨(join (b := 49426760738)
    (join (b := 47279278147)
      (join (b := 47279277122)
        (Quick.cover (by decide +kernel))
        (join (b := 47279277123)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 47279278148)
        (Quick.cover (by decide +kernel))
        (join (b := 48353018913)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 77342965760)
      (join (b := 53721729123)
        (Quick.cover (by decide +kernel))
        (join (b := 65531805696)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 90227900416)
        (Quick.cover (by decide +kernel))
        (join (b := 109555220480)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
def c46_44 : Certificate (Complete 581627313765387 44 0 (2^40)) :=
  ⟨(join (b := 50500502562)
    (join (b := 48353019971)
      (join (b := 48353018946)
        (Quick.cover (by decide +kernel))
        (join (b := 48353018947)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 48353019972)
        (Quick.cover (by decide +kernel))
        (join (b := 49426760737)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel)))))
    (join (b := 77344049218)
      (join (b := 54795470915)
        (Quick.cover (by decide +kernel))
        (join (b := 65532888130)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))
      (join (b := 90228951104)
        (Quick.cover (by decide +kernel))
        (join (b := 109555220480)
          (Quick.cover (by decide +kernel))
          (Quick.cover (by decide +kernel))))))⟩

set_option maxHeartbeats 2000000 in
theorem e46 : Early 581627313765387 := by
  intro m hm h
  change m ≤ 44 at h
  interval_cases m
  · exact c46_1.proved
  · exact c46_2.proved
  · exact c46_3.proved
  · exact c46_4.proved
  · exact c46_5.proved
  · exact c46_6.proved
  · exact c46_7.proved
  · exact c46_8.proved
  · exact c46_9.proved
  · exact c46_10.proved
  · exact c46_11.proved
  · exact c46_12.proved
  · exact c46_13.proved
  · exact c46_14.proved
  · exact c46_15.proved
  · exact c46_16.proved
  · exact c46_17.proved
  · exact c46_18.proved
  · exact c46_19.proved
  · exact c46_20.proved
  · exact c46_21.proved
  · exact c46_22.proved
  · exact c46_23.proved
  · exact c46_24.proved
  · exact c46_25.proved
  · exact c46_26.proved
  · exact c46_27.proved
  · exact c46_28.proved
  · exact c46_29.proved
  · exact c46_30.proved
  · exact c46_31.proved
  · exact c46_32.proved
  · exact c46_33.proved
  · exact c46_34.proved
  · exact c46_35.proved
  · exact c46_36.proved
  · exact c46_37.proved
  · exact c46_38.proved
  · exact c46_39.proved
  · exact c46_40.proved
  · exact c46_41.proved
  · exact c46_42.proved
  · exact c46_43.proved
  · exact c46_44.proved

end SInter

open SInter

theorem OMA.disproof : ¬ (type_of% @OMA.S_three_small_salem_numbers_is_there_an_integral_interlacer_af_p_0126.main) := by
  rintro ⟨i,R,ht,J,hj,p,hp⟩
  fin_cases i
  · exact forbid verified44 identify44 (by decide) exact44 (by decide) e44 f44 ht hj hp
  · exact forbid verified40 identify40 (by decide) exact40 (by decide) e40 f40 ht hj hp
  · exact forbid verified46 identify46 (by decide) exact46 (by decide) e46 f46 ht hj hp
