import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
-- Credit: @yaosio; checker framework adapted with attribution from @pankajarm
-- proof of n=20..44, building on @zxcipo753 / PR #282398.
-- New generalized certificate for exponents 46..59.

/-!
The Selfridge bound is discretely convex. For a number of complexity at most 117,
removing each factor of three saves three units in the bound for its cofactor.
-/

namespace FastPrime

def fp {p : ℕ} (a : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | f+1, e =>
    let r := fp a f (e/2)
    if e % 2 = 0 then r*r else r*r*a

theorem fp_correct {p : ℕ} (a : ZMod p) (f e : ℕ) (he : e < 2^f) : fp a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have h : e = 0 := by simp at he; omega
    subst e
    simp [fp]
  | succ f ih =>
    rw [pow_succ] at he
    have hd : e/2 < 2^f := by omega
    rw [fp, ih (e/2) hd]
    by_cases h : e % 2 = 0
    · rw [if_pos h, ← pow_add]
      congr 1
      omega
    · rw [if_neg h, ← pow_add, ← pow_succ]
      congr 1
      omega

/-- Kernel-verifiable Lucas certificate using structural binary powering. -/
theorem lucas_fast (p a f : ℕ) (ps : List ℕ)
    (hsize : p-1 < 2^f) (hprod : ps.prod = p-1)
    (hprime : ∀ q ∈ ps, Nat.Prime q)
    (hpow : fp (a : ZMod p) f (p-1) = 1)
    (hnot : ps.all (fun q => decide (fp (a : ZMod p) f ((p-1)/q) ≠ 1)) = true) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · exact (fp_correct _ _ _ hsize).symm.trans hpow
  · intro q hq hqd
    have hm : q ∈ ps := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod.symm ▸ hqd)
    have hn := List.all_eq_true.mp hnot q hm
    have hsub : (p-1)/q < 2^f := (Nat.div_le_self _ _).trans_lt hsize
    rwa [decide_eq_true_eq, fp_correct _ _ _ hsub] at hn
end FastPrime
namespace FastPrime
structure PCert where
  p : ℕ
  a : ℕ
  f : ℕ
  ps : List ℕ

def checkP (known : List ℕ) (r : PCert) : Bool :=
  decide (r.p-1 < 2^r.f) && (r.ps.prod == r.p-1) &&
  r.ps.all (fun q => known.contains q) &&
  decide (fp (r.a : ZMod r.p) r.f (r.p-1) = 1) &&
  r.ps.all (fun q => decide (fp (r.a : ZMod r.p) r.f ((r.p-1)/q) ≠ 1))

def checkPs : List ℕ → List PCert → Bool
  | _, [] => true
  | known, r :: rs => checkP known r && checkPs (r.p::known) rs

lemma checkP_sound {known : List ℕ} (hp : ∀ q ∈ known, Nat.Prime q) {r : PCert}
    (hc : checkP known r = true) : Nat.Prime r.p := by
  simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hs,hprod⟩,hknown⟩,hpow⟩,hnot⟩ := hc
  exact lucas_fast r.p r.a r.f r.ps hs hprod
    (fun q hq => hp q (List.contains_iff_mem.mp (List.all_eq_true.mp hknown q hq))) hpow hnot

lemma checkPs_sound {known : List ℕ} {rs : List PCert}
    (hp : ∀ q ∈ known, Nat.Prime q) (hc : checkPs known rs = true) :
    ∀ q ∈ rs.map PCert.p, Nat.Prime q := by
  induction rs generalizing known with
  | nil => simp
  | cons r rs ih =>
    rw [checkPs, Bool.and_eq_true] at hc
    have hr := checkP_sound hp hc.1
    intro q hq
    rw [List.map_cons, List.mem_cons] at hq
    rcases hq with hq|hq
    · simpa [hq] using hr
    · apply ih (known:=r.p::known) _ hc.2 q hq
      intro s hs
      rcases List.mem_cons.mp hs with hs|hs
      · simpa [hs] using hr
      · exact hp s hs
end FastPrime

namespace PowerTwoRange46to59
open Mathoverflow75792 OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1

-- E and the positive-index values of G follow the bounds of the parent reduction by @zxcipo753
-- https://github.com/lefttosolve2/open-math-agents/pull/282398.
-- After removing factors of three the residual cost may be zero, with cofactor one.
def E (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
  else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)

def G (k : ℕ) : ℕ :=
  if k ≤ 6 then
    match k with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
  else
    max (if k % 2 = 0 then 2 ^ (k / 2) else 0)
      (if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
       else if k % 3 = 1 then 3 ^ (k / 3) + 1
       else 4 * 3 ^ (k / 3 - 1) + 4)

-- The forward differences of the Selfridge bound are nondecreasing.
private lemma slopeE (k : ℕ) (h : k ≤ 115) :
    E (k+1) + E (k+1) ≤ E k + E (k+2) := by
  have aux : ∀ j : Fin 116, E (j.val+1) + E (j.val+1) ≤ E j.val + E (j.val+2) := by
    decide
  exact aux ⟨k, by omega⟩

private lemma pushE (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 116) :
    E (a+1) + E b ≤ E a + E (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b h ih =>
    have hs := slopeE b (by omega)
    specialize ih (by omega)
    change E (a+1) + E (b+1) ≤ E a + E (b+2)
    omega

private lemma sumE (c a b : ℕ) (ha : c ≤ a) (hb : a ≤ b) (h : a + b ≤ 117) :
    E a + E b ≤ E c + E (a+b-c) := by
  induction a, ha using Nat.le_induction generalizing b with
  | base => rw [Nat.add_sub_cancel_left]
  | succ a hca ih =>
    have hx := pushE a b (by omega) (by omega)
    have hy := ih (b+1) (by omega) (by omega)
    rw [show a.succ + b - c = a + (b+1) - c by omega]
    exact hx.trans hy

private lemma pairE (c a b : ℕ) (ha : c ≤ a) (hb : c ≤ b) (h : a+b ≤ 117) :
    E a + E b ≤ E c + E (a+b-c) := by
  rcases le_total a b with hle|hle
  · exact sumE c a b ha hle h
  · rw [add_comm (E a), add_comm a]
    exact sumE c b a hb hle (by omega)

lemma fourSum (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h : a+b ≤ 117) :
    E a + E b ≤ 4 + E (a+b-4) :=
  pairE 4 a b ha hb h

set_option maxHeartbeats 3000000 in
private lemma multG : ∀ a b : Fin 118, a.val + b.val ≤ 117 →
    G a.val * G b.val ≤ G (a.val + b.val) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma sumG : ∀ k : Fin 118, ∀ t : Fin 41,
    3^t.val ≤ 1 + E (k.val-1) →
    3*t.val ≤ k.val ∧
    ((1 + E (k.val-1)) / 3^t.val ≤ G (k.val-3*t.val) ∨ (k.val = 3 ∧ t.val = 0)) := by
  decide +kernel

private lemma valuationLE {i j x y : ℕ} (he : 3^i * x = 3^j * y) (hx : ¬ 3 ∣ x) : j ≤ i := by
  by_contra! h
  have hd : 3^i * 3 ∣ 3^i * x := by
    rw [he, ← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 h) y
  exact hx ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^i)).mp hd)

private lemma addG {k t u : ℕ} (hk : k ≤ 117) (hs : 3^t*u ≤ 1 + E (k-1)) (hu : ¬ 3 ∣ u) :
    3*t ≤ k ∧ u ≤ G (k-3*t) := by
  have ht : 3^t ≤ 1 + E (k-1) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hs
  have h30 : t < 41 := by
    have hmax : ∀ i : Fin 118, 1 + E (i.val-1) < 3^41 := by decide
    exact Nat.lt_of_not_ge fun hn =>
      (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans ht))
        (hmax ⟨k, by omega⟩)
  have h := sumG ⟨k, by omega⟩ ⟨t, h30⟩ ht
  change 3*t ≤ k ∧ ((1 + E (k-1)) / 3^t ≤ G (k-3*t) ∨ (k = 3 ∧ t = 0)) at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with h'|⟨rfl,rfl⟩
  · exact le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^t)).2
      (by rwa [Nat.mul_comm])) h'
  · change 1*u ≤ 1+2 at hs
    change u ≤ 2
    omega

lemma gBound {m k t u : ℕ} (hr : Reachable m k) (hk : k ≤ 117)
    (he : m = 3^t*u) (hu : ¬ 3 ∣ u) : 3*t ≤ k ∧ u ≤ G (k-3*t) := by
  induction hr generalizing t u with
  | one =>
    apply addG hk _ hu
    rw [← he]
    decide
  | @add x y a b hx hy _ _ =>
    apply addG hk _ hu
    rw [← he]
    exact le_trans (Nat.add_le_add (reachable_le_E hx) (reachable_le_E hy))
      (pairE 1 a b (reachable_pos_snd hx) (reachable_pos_snd hy) hk)
  | @mul x y a b hx hy ihx ihy =>
    have hx0 : x ≠ 0 := by obtain ⟨_, _, h, _⟩ := hx.dec; omega
    have hy0 : y ≠ 0 := by obtain ⟨_, _, h, _⟩ := hy.dec; omega
    obtain ⟨i,v,hv,hx'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 3 (by decide)
    obtain ⟨j,w,hw,hy'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy0 3 (by decide)
    obtain ⟨hi,hv'⟩ := ihx (by omega) hx' hv
    obtain ⟨hj,hw'⟩ := ihy (by omega) hy' hw
    have hp : 3^t * u = 3^(i+j)*(v*w) := by
      rw [← he, hx', hy', pow_add, mul_mul_mul_comm]
    have hvw : ¬ 3 ∣ v*w := fun hd =>
      ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).elim hv hw
    have htt : t = i+j := le_antisymm (valuationLE hp.symm hvw) (valuationLE hp hu)
    rw [htt] at hp
    have huu := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(i+j)) hp
    refine ⟨by omega, ?_⟩
    rw [huu, show a+b-3*t = (a-3*i)+(b-3*j) by omega]
    exact (Nat.mul_le_mul hv' hw').trans (multG ⟨a-3*i, by omega⟩
      ⟨b-3*j, by omega⟩ (by dsimp; omega))

private def trialBlock (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => p % a != 0
  | k + 1, a => trialBlock p k a && trialBlock p k (a + 2^k)

private theorem trialBlock_sound {p : ℕ} (k a : ℕ)
    (h : trialBlock p k a = true) (m : ℕ) (lo : a ≤ m) (hi : m < a + 2^k) :
    ¬ m ∣ p := by
  induction k generalizing a with
  | zero =>
    have hm : m = a := by simp only [pow_zero] at hi; omega
    subst m
    simpa only [trialBlock, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    rw [trialBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hm : m < a + 2^k
    · exact ih a h.1 lo hm
    · exact ih (a + 2^k) h.2 (by omega) (by omega)

private theorem trialPrime (p k : ℕ) (hp : 2 ≤ p) (hs : p < (2 + 2^k)^2)
    (h : trialBlock p k 2 = true) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun m lo hi =>
    trialBlock_sound k 2 h m lo (lt_of_le_of_lt hi ?_)⟩
  exact Nat.sqrt_lt.mpr (by simpa only [pow_two] using hs)

/-
A finite certificate for the remaining near-extremal values.
A row (m,k) rules out an expression for m with k or fewer ones. The certificate
is checked by strong induction on m, so rows may point to each other only at
strictly smaller arguments. Trial division is unnecessary: a factored product
covers all possible last multiplications, and the additive estimate leaves
only summands of cost one, two, or three.
-/

def strip3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, m => if m % 3 = 0 then 1 + strip3 fuel (m/3) else 0

def v (m : ℕ) : ℕ := strip3 128 m

def cheap (m k : ℕ) : Bool :=
  decide (E k < m) ||
  let t := v m
  let u := m / 3^t
  (u % 3 != 0 && m == 3^t * u && (decide (k < 3*t) || decide (G (k-3*t) < u)))

lemma cheap_sound {m k : ℕ} (hk : k ≤ 117) (hc : cheap m k = true) : ¬ Reachable m k := by
  intro hr
  simp only [cheap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at hc
  rcases hc with h | ⟨⟨hu,he⟩,hlt⟩
  · exact (not_lt_of_ge (show m ≤ E k from reachable_le_E hr)) h
  · obtain ⟨h₁,h₂⟩ := gBound hr hk he (mt Nat.dvd_iff_mod_eq_zero.mp hu)
    exact hlt.elim (not_lt_of_ge h₁) (not_lt_of_ge h₂)

abbrev Factors := List (ℕ × ℕ)

def value : Factors → ℕ
  | [] => 1
  | (p,e) :: tail => p ^ e * value tail

def divs : Factors → List ℕ
  | [] => [1]
  | (p,e) :: tail => (List.range (e+1)).flatMap fun i =>
        (divs tail).map (fun x => p ^ i * x)

lemma mem_divs {L : Factors} (h : ∀ f ∈ L, Nat.Prime f.1) {x : ℕ}
    (hx : x ∣ value L) : x ∈ divs L := by
  induction L generalizing x with
  | nil =>
    rw [value, Nat.dvd_one] at hx
    simp [divs, hx]
  | cons f tail ih =>
    rcases f with ⟨p,e⟩
    rw [value] at hx
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hx
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (h (p,e) (by simp))).mp ha
    rw [divs]
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb,rfl⟩⟩

structure Row where
  m : ℕ
  k : ℕ
  fs : Factors
  c : ℕ
  addCode : ℕ
  code : ℕ

def blocked (L : List Row) (m k : ℕ) : Bool :=
  cheap m k || L.any (fun r => r.m == m && decide (k ≤ r.k))

def Below (L : List Row) (M : ℕ) : Prop :=
  ∀ r ∈ L, r.m < M → ¬ Reachable r.m r.k

lemma blocked_sound {L : List Row} {M m k n : ℕ} (ih : Below L M)
    (hm : m < M) (hk : k ≤ 117) (hc : blocked L m k = true)
    (hr : Reachable m n) : k < n := by
  by_contra! h
  simp only [blocked, Bool.or_eq_true] at hc
  rcases hc with hcheap | hw
  · exact cheap_sound hk hcheap (hr.le h)
  obtain ⟨r,hmem,hh⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨he,hle⟩ := hh
  subst m
  exact ih r hmem hm (hr.le (h.trans hle))

/-- Base-1000 digits give a proposed threshold for the smaller factor.
Each is checked on both sides of the split. -/
def splits (L : List Row) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    let y := m / x
    if 1 < x ∧ x ≤ y then
      let a := z % 1000
      decide (a < k) && blocked L x a && blocked L y (k-a-1) &&
        splits L m k xs (z / 1000)
    else splits L m k xs z

lemma splits_sound {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 117) (xs : List ℕ) (z : ℕ) (hs : splits L m k xs z = true)
    {x y a b : ℕ} (hmem : x ∈ xs) (hx : x < m) (hy : y < m) (hle : x ≤ y)
    (hmul : x * y = m) (hr : Reachable x a) (hr' : Reachable y b) :
    k < a + b := by
  induction xs generalizing z with
  | nil => simp at hmem
  | cons d ds step =>
    rw [splits] at hs
    rcases List.mem_cons.mp hmem with he | hmem
    · subst d
      have h1 : 1 < x := by
        by_contra! hn
        have hxy := Nat.mul_le_mul_right y hn
        rw [one_mul] at hxy
        omega
      have hd : m / x = y := by rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      change (if 1 < x ∧ x ≤ m / x then _ else _) = _ at hs
      rw [if_pos (show 1 < x ∧ x ≤ m / x by rw [hd]; exact ⟨h1,hle⟩)] at hs
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hzk,hx₀⟩,hy₀⟩,_⟩ := hs
      have ha := blocked_sound ih hx (by omega) hx₀ hr
      have hb := blocked_sound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hmem
      · exact step _ hs hmem


/-- Check all possible additive small-summand values with one cost threshold per value. -/
def sumSplits (L : List Row) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    if 0 < x ∧ x < m then
      let a := z % 1000
      decide (a < k) && blocked L x a && blocked L (m-x) (k-a-1) &&
        sumSplits L m k xs (z / 1000)
    else sumSplits L m k xs z

lemma sumSplits_sound {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 117) (xs : List ℕ) (z : ℕ) (hs : sumSplits L m k xs z = true)
    {x y a b : ℕ} (hm : x ∈ xs) (hx : x < m) (hy : y < m)
    (hadd : x+y=m) (hr : Reachable x a) (hr' : Reachable y b) : k < a+b := by
  induction xs generalizing z with
  | nil => simp at hm
  | cons d ds step =>
    rw [sumSplits] at hs
    rcases List.mem_cons.mp hm with he | hm
    · subst d
      have hpos : 0 < x := by
        obtain ⟨_, _, hv, _⟩ := hr.dec
        omega
      have hd : m-x=y := by omega
      rw [if_pos ⟨hpos,hx⟩] at hs
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hzk,hx₀⟩,hy₀⟩,_⟩ := hs
      have ha := blocked_sound ih hx (by omega) hx₀ hr
      have hb := blocked_sound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hm
      · exact step _ hs hm

lemma E_mono_small {a b : ℕ} (h : a ≤ b) (hb : b ≤ 117) : E a ≤ E b := by
  have h' : ∀ i j : Fin 118, i.val ≤ j.val → E i.val ≤ E j.val := by
    decide +kernel
  exact h' ⟨a,by omega⟩ ⟨b,by omega⟩ h

def checkRow (primes : List ℕ) (L : List Row) (r : Row) : Bool :=
  decide (2 ≤ r.m) && decide (r.k ≤ 117) && decide (2 ≤ r.c) &&
  decide (2*r.c ≤ r.k) && decide (E r.c + E (r.k-r.c) < r.m) &&
  r.fs.all (fun f => primes.contains f.1) && (r.m == value r.fs) &&
  sumSplits L r.m r.k (List.range (E (r.c-1)+1)) r.addCode &&
  splits L r.m r.k (divs r.fs) r.code

lemma row_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : List Row} (r : Row) (ih : Below L r.m)
    (hc : checkRow primes L r = true) : ¬ Reachable r.m r.k := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm,hk⟩,hc2⟩,hck⟩,hcut⟩,hf⟩,he⟩,haddCheck⟩,hs⟩ := hc
  have hpr : ∀ f ∈ r.fs, Nat.Prime f.1 :=
    fun f h => hp _ (List.contains_iff_mem.mp (List.all_eq_true.mp hf f h))
  intro hr
  obtain ⟨x,hx,y,hy,a,ha,b,hb,hab,hrx,hry,h⟩ :=
    (reachable_iff_of_two_le _ _ hm).mp hr
  rcases h with hadd | hmul
  · by_cases hac : a < r.c
    · have hxE : x ≤ E a := reachable_le_E hrx
      have hxB : x ≤ E (r.c-1) := hxE.trans (E_mono_small (by omega) (by omega))
      have hmem : x ∈ List.range (E (r.c-1)+1) := List.mem_range.mpr (by omega)
      have := sumSplits_sound ih hk _ _ haddCheck hmem hx hy hadd hrx hry
      omega
    by_cases hbc : b < r.c
    · have hyE : y ≤ E b := reachable_le_E hry
      have hyB : y ≤ E (r.c-1) := hyE.trans (E_mono_small (by omega) (by omega))
      have hmem : y ∈ List.range (E (r.c-1)+1) := List.mem_range.mpr (by omega)
      have := sumSplits_sound ih hk _ _ haddCheck hmem hy hx ((Nat.add_comm _ _).trans hadd) hry hrx
      omega
    have hsum := pairE r.c a b (by omega) (by omega) (by omega)
    rw [hab] at hsum
    have hxe : x ≤ E a := reachable_le_E hrx
    have hye : y ≤ E b := reachable_le_E hry
    omega
  · rcases le_total x y with hle | hle
    · have hmem : x ∈ divs r.fs := mem_divs hpr ⟨y,he.symm.trans hmul.symm⟩
      have := splits_sound ih hk _ _ hs hmem hx hy hle hmul hrx hry
      omega
    · have hmul' := (Nat.mul_comm _ _).trans hmul
      have hmem : y ∈ divs r.fs := mem_divs hpr ⟨x,he.symm.trans hmul'.symm⟩
      have := splits_sound ih hk _ _ hs hmem hy hx hle hmul' hry hrx
      omega
def pData : List FastPrime.PCert := [
  ⟨3,2,2,[2]⟩,
  ⟨5,2,3,[2, 2]⟩,
  ⟨7,3,3,[2, 3]⟩,
  ⟨11,2,4,[2, 5]⟩,
  ⟨13,2,4,[2, 2, 3]⟩,
  ⟨17,3,5,[2, 2, 2, 2]⟩,
  ⟨19,2,5,[2, 3, 3]⟩,
  ⟨23,5,5,[2, 11]⟩,
  ⟨29,2,5,[2, 2, 7]⟩,
  ⟨31,3,5,[2, 3, 5]⟩,
  ⟨37,2,6,[2, 2, 3, 3]⟩,
  ⟨41,6,6,[2, 2, 2, 5]⟩,
  ⟨43,3,6,[2, 3, 7]⟩,
  ⟨47,5,6,[2, 23]⟩,
  ⟨53,2,6,[2, 2, 13]⟩,
  ⟨59,2,6,[2, 29]⟩,
  ⟨61,2,6,[2, 2, 3, 5]⟩,
  ⟨67,2,7,[2, 3, 11]⟩,
  ⟨71,7,7,[2, 5, 7]⟩,
  ⟨73,5,7,[2, 2, 2, 3, 3]⟩,
  ⟨79,3,7,[2, 3, 13]⟩,
  ⟨83,2,7,[2, 41]⟩,
  ⟨89,3,7,[2, 2, 2, 11]⟩,
  ⟨97,5,7,[2, 2, 2, 2, 2, 3]⟩,
  ⟨101,2,7,[2, 2, 5, 5]⟩,
  ⟨103,5,7,[2, 3, 17]⟩,
  ⟨107,2,7,[2, 53]⟩,
  ⟨109,6,7,[2, 2, 3, 3, 3]⟩,
  ⟨113,3,7,[2, 2, 2, 2, 7]⟩,
  ⟨127,3,7,[2, 3, 3, 7]⟩,
  ⟨131,2,8,[2, 5, 13]⟩,
  ⟨137,3,8,[2, 2, 2, 17]⟩,
  ⟨139,2,8,[2, 3, 23]⟩,
  ⟨149,2,8,[2, 2, 37]⟩,
  ⟨151,6,8,[2, 3, 5, 5]⟩,
  ⟨157,5,8,[2, 2, 3, 13]⟩,
  ⟨163,2,8,[2, 3, 3, 3, 3]⟩,
  ⟨167,5,8,[2, 83]⟩,
  ⟨173,2,8,[2, 2, 43]⟩,
  ⟨179,2,8,[2, 89]⟩,
  ⟨181,2,8,[2, 2, 3, 3, 5]⟩,
  ⟨191,19,8,[2, 5, 19]⟩,
  ⟨193,5,8,[2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨197,2,8,[2, 2, 7, 7]⟩,
  ⟨199,3,8,[2, 3, 3, 11]⟩,
  ⟨211,2,8,[2, 3, 5, 7]⟩,
  ⟨223,3,8,[2, 3, 37]⟩,
  ⟨227,2,8,[2, 113]⟩,
  ⟨229,6,8,[2, 2, 3, 19]⟩,
  ⟨233,3,8,[2, 2, 2, 29]⟩,
  ⟨239,7,8,[2, 7, 17]⟩,
  ⟨241,7,8,[2, 2, 2, 2, 3, 5]⟩,
  ⟨251,6,8,[2, 5, 5, 5]⟩,
  ⟨257,3,9,[2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨263,5,9,[2, 131]⟩,
  ⟨269,2,9,[2, 2, 67]⟩,
  ⟨271,6,9,[2, 3, 3, 3, 5]⟩,
  ⟨277,5,9,[2, 2, 3, 23]⟩,
  ⟨281,3,9,[2, 2, 2, 5, 7]⟩,
  ⟨283,3,9,[2, 3, 47]⟩,
  ⟨293,2,9,[2, 2, 73]⟩,
  ⟨307,5,9,[2, 3, 3, 17]⟩,
  ⟨311,17,9,[2, 5, 31]⟩,
  ⟨313,10,9,[2, 2, 2, 3, 13]⟩,
  ⟨317,2,9,[2, 2, 79]⟩,
  ⟨331,3,9,[2, 3, 5, 11]⟩,
  ⟨337,10,9,[2, 2, 2, 2, 3, 7]⟩,
  ⟨347,2,9,[2, 173]⟩,
  ⟨349,2,9,[2, 2, 3, 29]⟩,
  ⟨359,7,9,[2, 179]⟩,
  ⟨367,6,9,[2, 3, 61]⟩,
  ⟨373,2,9,[2, 2, 3, 31]⟩,
  ⟨379,2,9,[2, 3, 3, 3, 7]⟩,
  ⟨383,5,9,[2, 191]⟩,
  ⟨389,2,9,[2, 2, 97]⟩,
  ⟨397,5,9,[2, 2, 3, 3, 11]⟩,
  ⟨401,3,9,[2, 2, 2, 2, 5, 5]⟩,
  ⟨419,2,9,[2, 11, 19]⟩,
  ⟨421,2,9,[2, 2, 3, 5, 7]⟩,
  ⟨431,7,9,[2, 5, 43]⟩,
  ⟨439,15,9,[2, 3, 73]⟩,
  ⟨443,2,9,[2, 13, 17]⟩,
  ⟨449,3,9,[2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨457,13,9,[2, 2, 2, 3, 19]⟩,
  ⟨461,2,9,[2, 2, 5, 23]⟩,
  ⟨467,2,9,[2, 233]⟩,
  ⟨479,13,9,[2, 239]⟩,
  ⟨487,3,9,[2, 3, 3, 3, 3, 3]⟩,
  ⟨491,2,9,[2, 5, 7, 7]⟩,
  ⟨499,7,9,[2, 3, 83]⟩,
  ⟨503,5,9,[2, 251]⟩,
  ⟨509,2,9,[2, 2, 127]⟩,
  ⟨521,3,10,[2, 2, 2, 5, 13]⟩,
  ⟨523,2,10,[2, 3, 3, 29]⟩,
  ⟨541,2,10,[2, 2, 3, 3, 3, 5]⟩,
  ⟨547,2,10,[2, 3, 7, 13]⟩,
  ⟨557,2,10,[2, 2, 139]⟩,
  ⟨563,2,10,[2, 281]⟩,
  ⟨569,3,10,[2, 2, 2, 71]⟩,
  ⟨577,5,10,[2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨601,7,10,[2, 2, 2, 3, 5, 5]⟩,
  ⟨607,3,10,[2, 3, 101]⟩,
  ⟨613,2,10,[2, 2, 3, 3, 17]⟩,
  ⟨617,3,10,[2, 2, 2, 7, 11]⟩,
  ⟨619,2,10,[2, 3, 103]⟩,
  ⟨631,3,10,[2, 3, 3, 5, 7]⟩,
  ⟨641,3,10,[2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨643,11,10,[2, 3, 107]⟩,
  ⟨647,5,10,[2, 17, 19]⟩,
  ⟨653,2,10,[2, 2, 163]⟩,
  ⟨659,2,10,[2, 7, 47]⟩,
  ⟨661,2,10,[2, 2, 3, 5, 11]⟩,
  ⟨673,5,10,[2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨683,5,10,[2, 11, 31]⟩,
  ⟨701,2,10,[2, 2, 5, 5, 7]⟩,
  ⟨709,2,10,[2, 2, 3, 59]⟩,
  ⟨719,11,10,[2, 359]⟩,
  ⟨727,5,10,[2, 3, 11, 11]⟩,
  ⟨733,6,10,[2, 2, 3, 61]⟩,
  ⟨739,3,10,[2, 3, 3, 41]⟩,
  ⟨743,5,10,[2, 7, 53]⟩,
  ⟨751,3,10,[2, 3, 5, 5, 5]⟩,
  ⟨787,2,10,[2, 3, 131]⟩,
  ⟨809,3,10,[2, 2, 2, 101]⟩,
  ⟨827,2,10,[2, 7, 59]⟩,
  ⟨829,2,10,[2, 2, 3, 3, 23]⟩,
  ⟨839,11,10,[2, 419]⟩,
  ⟨853,2,10,[2, 2, 3, 71]⟩,
  ⟨857,3,10,[2, 2, 2, 107]⟩,
  ⟨881,3,10,[2, 2, 2, 2, 5, 11]⟩,
  ⟨883,2,10,[2, 3, 3, 7, 7]⟩,
  ⟨887,5,10,[2, 443]⟩,
  ⟨911,17,10,[2, 5, 7, 13]⟩,
  ⟨953,3,10,[2, 2, 2, 7, 17]⟩,
  ⟨967,5,10,[2, 3, 7, 23]⟩,
  ⟨983,5,10,[2, 491]⟩,
  ⟨997,7,10,[2, 2, 3, 83]⟩,
  ⟨1009,11,10,[2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1031,14,11,[2, 5, 103]⟩,
  ⟨1033,5,11,[2, 2, 2, 3, 43]⟩,
  ⟨1039,3,11,[2, 3, 173]⟩,
  ⟨1049,3,11,[2, 2, 2, 131]⟩,
  ⟨1051,7,11,[2, 3, 5, 5, 7]⟩,
  ⟨1063,3,11,[2, 3, 3, 59]⟩,
  ⟨1093,5,11,[2, 2, 3, 7, 13]⟩,
  ⟨1097,3,11,[2, 2, 2, 137]⟩,
  ⟨1103,5,11,[2, 19, 29]⟩,
  ⟨1109,2,11,[2, 2, 277]⟩,
  ⟨1117,2,11,[2, 2, 3, 3, 31]⟩,
  ⟨1123,2,11,[2, 3, 11, 17]⟩,
  ⟨1153,5,11,[2, 2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨1217,3,11,[2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨1279,3,11,[2, 3, 3, 71]⟩,
  ⟨1361,3,11,[2, 2, 2, 2, 5, 17]⟩,
  ⟨1381,2,11,[2, 2, 3, 5, 23]⟩,
  ⟨1399,13,11,[2, 3, 233]⟩,
  ⟨1409,3,11,[2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨1439,7,11,[2, 719]⟩,
  ⟨1481,3,11,[2, 2, 2, 5, 37]⟩,
  ⟨1559,19,11,[2, 19, 41]⟩,
  ⟨1571,2,11,[2, 5, 157]⟩,
  ⟨1601,3,11,[2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨1607,5,11,[2, 11, 73]⟩,
  ⟨1613,3,11,[2, 2, 13, 31]⟩,
  ⟨1619,2,11,[2, 809]⟩,
  ⟨1663,3,11,[2, 3, 277]⟩,
  ⟨1693,2,11,[2, 2, 3, 3, 47]⟩,
  ⟨1741,2,11,[2, 2, 3, 5, 29]⟩,
  ⟨1753,7,11,[2, 2, 2, 3, 73]⟩,
  ⟨1777,5,11,[2, 2, 2, 2, 3, 37]⟩,
  ⟨1783,10,11,[2, 3, 3, 3, 3, 11]⟩,
  ⟨1801,11,11,[2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨1861,2,11,[2, 2, 3, 5, 31]⟩,
  ⟨1871,14,11,[2, 5, 11, 17]⟩,
  ⟨1877,2,11,[2, 2, 7, 67]⟩,
  ⟨1901,2,11,[2, 2, 5, 5, 19]⟩,
  ⟨1973,2,11,[2, 2, 17, 29]⟩,
  ⟨1993,5,11,[2, 2, 2, 3, 83]⟩,
  ⟨2011,3,11,[2, 3, 5, 67]⟩,
  ⟨2017,5,11,[2, 2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨2029,2,11,[2, 2, 3, 13, 13]⟩,
  ⟨2089,7,12,[2, 2, 2, 3, 3, 29]⟩,
  ⟨2099,2,12,[2, 1049]⟩,
  ⟨2113,5,12,[2, 2, 2, 2, 2, 2, 3, 11]⟩,
  ⟨2131,2,12,[2, 3, 5, 71]⟩,
  ⟨2143,3,12,[2, 3, 3, 7, 17]⟩,
  ⟨2179,7,12,[2, 3, 3, 11, 11]⟩,
  ⟨2203,5,12,[2, 3, 367]⟩,
  ⟨2207,5,12,[2, 1103]⟩,
  ⟨2239,3,12,[2, 3, 373]⟩,
  ⟨2269,2,12,[2, 2, 3, 3, 3, 3, 7]⟩,
  ⟨2293,2,12,[2, 2, 3, 191]⟩,
  ⟨2333,2,12,[2, 2, 11, 53]⟩,
  ⟨2351,13,12,[2, 5, 5, 47]⟩,
  ⟨2411,6,12,[2, 5, 241]⟩,
  ⟨2423,5,12,[2, 7, 173]⟩,
  ⟨2473,5,12,[2, 2, 2, 3, 103]⟩,
  ⟨2543,5,12,[2, 31, 41]⟩,
  ⟨2549,2,12,[2, 2, 7, 7, 13]⟩,
  ⟨2591,7,12,[2, 5, 7, 37]⟩,
  ⟨2621,2,12,[2, 2, 5, 131]⟩,
  ⟨2647,3,12,[2, 3, 3, 3, 7, 7]⟩,
  ⟨2663,5,12,[2, 11, 11, 11]⟩,
  ⟨2671,7,12,[2, 3, 5, 89]⟩,
  ⟨2677,2,12,[2, 2, 3, 223]⟩,
  ⟨2699,2,12,[2, 19, 71]⟩,
  ⟨2713,5,12,[2, 2, 2, 3, 113]⟩,
  ⟨2731,3,12,[2, 3, 5, 7, 13]⟩,
  ⟨2767,3,12,[2, 3, 461]⟩,
  ⟨2789,2,12,[2, 2, 17, 41]⟩,
  ⟨2819,2,12,[2, 1409]⟩,
  ⟨2843,2,12,[2, 7, 7, 29]⟩,
  ⟨2963,2,12,[2, 1481]⟩,
  ⟨3041,3,12,[2, 2, 2, 2, 2, 5, 19]⟩,
  ⟨3181,7,12,[2, 2, 3, 5, 53]⟩,
  ⟨3191,11,12,[2, 5, 11, 29]⟩,
  ⟨3203,2,12,[2, 1601]⟩,
  ⟨3209,3,12,[2, 2, 2, 401]⟩,
  ⟨3221,10,12,[2, 2, 5, 7, 23]⟩,
  ⟨3251,6,12,[2, 5, 5, 5, 13]⟩,
  ⟨3257,3,12,[2, 2, 2, 11, 37]⟩,
  ⟨3271,3,12,[2, 3, 5, 109]⟩,
  ⟨3313,10,12,[2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨3449,3,12,[2, 2, 2, 431]⟩,
  ⟨3463,3,12,[2, 3, 577]⟩,
  ⟨3643,2,12,[2, 3, 607]⟩,
  ⟨3673,5,12,[2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨3733,2,12,[2, 2, 3, 311]⟩,
  ⟨3739,7,12,[2, 3, 7, 89]⟩,
  ⟨3769,7,12,[2, 2, 2, 3, 157]⟩,
  ⟨3797,2,12,[2, 2, 13, 73]⟩,
  ⟨3803,2,12,[2, 1901]⟩,
  ⟨3851,2,12,[2, 5, 5, 7, 11]⟩,
  ⟨3877,2,12,[2, 2, 3, 17, 19]⟩,
  ⟨4049,3,12,[2, 2, 2, 2, 11, 23]⟩,
  ⟨4051,10,12,[2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4057,5,12,[2, 2, 2, 3, 13, 13]⟩,
  ⟨4133,2,13,[2, 2, 1033]⟩,
  ⟨4153,5,13,[2, 2, 2, 3, 173]⟩,
  ⟨4219,2,13,[2, 3, 19, 37]⟩,
  ⟨4357,2,13,[2, 2, 3, 3, 11, 11]⟩,
  ⟨4409,3,13,[2, 2, 2, 19, 29]⟩,
  ⟨4481,3,13,[2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨4493,2,13,[2, 2, 1123]⟩,
  ⟨4507,2,13,[2, 3, 751]⟩,
  ⟨4513,7,13,[2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨4637,2,13,[2, 2, 19, 61]⟩,
  ⟨4673,3,13,[2, 2, 2, 2, 2, 2, 73]⟩,
  ⟨4733,5,13,[2, 2, 7, 13, 13]⟩,
  ⟨4759,3,13,[2, 3, 13, 61]⟩,
  ⟨4831,3,13,[2, 3, 5, 7, 23]⟩,
  ⟨4871,11,13,[2, 5, 487]⟩,
  ⟨4877,2,13,[2, 2, 23, 53]⟩,
  ⟨4967,5,13,[2, 13, 191]⟩,
  ⟨5099,2,13,[2, 2549]⟩,
  ⟨5171,2,13,[2, 5, 11, 47]⟩,
  ⟨5273,3,13,[2, 2, 2, 659]⟩,
  ⟨5333,2,13,[2, 2, 31, 43]⟩,
  ⟨5399,7,13,[2, 2699]⟩,
  ⟨5419,3,13,[2, 3, 3, 7, 43]⟩,
  ⟨5449,7,13,[2, 2, 2, 3, 227]⟩,
  ⟨5581,6,13,[2, 2, 3, 3, 5, 31]⟩,
  ⟨5737,5,13,[2, 2, 2, 3, 239]⟩,
  ⟨5741,2,13,[2, 2, 5, 7, 41]⟩,
  ⟨5779,2,13,[2, 3, 3, 3, 107]⟩,
  ⟨5839,6,13,[2, 3, 7, 139]⟩,
  ⟨5927,5,13,[2, 2963]⟩,
  ⟨6091,7,13,[2, 3, 5, 7, 29]⟩,
  ⟨6143,5,13,[2, 37, 83]⟩,
  ⟨6359,13,13,[2, 11, 17, 17]⟩,
  ⟨6361,19,13,[2, 2, 2, 3, 5, 53]⟩,
  ⟨6473,3,13,[2, 2, 2, 809]⟩,
  ⟨6553,10,13,[2, 2, 2, 3, 3, 7, 13]⟩,
  ⟨6581,14,13,[2, 2, 5, 7, 47]⟩,
  ⟨6637,2,13,[2, 2, 3, 7, 79]⟩,
  ⟨6679,7,13,[2, 3, 3, 7, 53]⟩,
  ⟨6791,7,13,[2, 5, 7, 97]⟩,
  ⟨6793,10,13,[2, 2, 2, 3, 283]⟩,
  ⟨6829,2,13,[2, 2, 3, 569]⟩,
  ⟨6899,2,13,[2, 3449]⟩,
  ⟨7243,2,13,[2, 3, 17, 71]⟩,
  ⟨7331,2,13,[2, 5, 733]⟩,
  ⟨7607,5,13,[2, 3803]⟩,
  ⟨7621,2,13,[2, 2, 3, 5, 127]⟩,
  ⟨7703,5,13,[2, 3851]⟩,
  ⟨7753,10,13,[2, 2, 2, 3, 17, 19]⟩,
  ⟨7757,2,13,[2, 2, 7, 277]⟩,
  ⟨7853,2,13,[2, 2, 13, 151]⟩,
  ⟨7877,2,13,[2, 2, 11, 179]⟩,
  ⟨8009,3,13,[2, 2, 2, 7, 11, 13]⟩,
  ⟨8069,2,13,[2, 2, 2017]⟩,
  ⟨8161,7,13,[2, 2, 2, 2, 2, 3, 5, 17]⟩,
  ⟨8191,17,13,[2, 3, 3, 5, 7, 13]⟩,
  ⟨8501,7,14,[2, 2, 5, 5, 5, 17]⟩,
  ⟨8663,5,14,[2, 61, 71]⟩,
  ⟨8693,2,14,[2, 2, 41, 53]⟩,
  ⟨8819,2,14,[2, 4409]⟩,
  ⟨8863,3,14,[2, 3, 7, 211]⟩,
  ⟨9173,2,14,[2, 2, 2293]⟩,
  ⟨9343,5,14,[2, 3, 3, 3, 173]⟩,
  ⟨9521,3,14,[2, 2, 2, 2, 5, 7, 17]⟩,
  ⟨9643,2,14,[2, 3, 1607]⟩,
  ⟨9719,17,14,[2, 43, 113]⟩,
  ⟨9743,5,14,[2, 4871]⟩,
  ⟨9791,11,14,[2, 5, 11, 89]⟩,
  ⟨9923,2,14,[2, 11, 11, 41]⟩,
  ⟨10069,2,14,[2, 2, 3, 839]⟩,
  ⟨10589,2,14,[2, 2, 2647]⟩,
  ⟨10639,6,14,[2, 3, 3, 3, 197]⟩,
  ⟨10667,2,14,[2, 5333]⟩,
  ⟨11119,3,14,[2, 3, 17, 109]⟩,
  ⟨11171,2,14,[2, 5, 1117]⟩,
  ⟨11489,3,14,[2, 2, 2, 2, 2, 359]⟩,
  ⟨11497,7,14,[2, 2, 2, 3, 479]⟩,
  ⟨11731,3,14,[2, 3, 5, 17, 23]⟩,
  ⟨11941,10,14,[2, 2, 3, 5, 199]⟩,
  ⟨11959,3,14,[2, 3, 1993]⟩,
  ⟨12373,2,14,[2, 2, 3, 1031]⟩,
  ⟨12473,3,14,[2, 2, 2, 1559]⟩,
  ⟨12791,7,14,[2, 5, 1279]⟩,
  ⟨12809,3,14,[2, 2, 2, 1601]⟩,
  ⟨12941,2,14,[2, 2, 5, 647]⟩,
  ⟨13367,5,14,[2, 41, 163]⟩,
  ⟨13463,5,14,[2, 53, 127]⟩,
  ⟨13619,2,14,[2, 11, 619]⟩,
  ⟨15101,2,14,[2, 2, 5, 5, 151]⟩,
  ⟨15137,3,14,[2, 2, 2, 2, 2, 11, 43]⟩,
  ⟨15329,3,14,[2, 2, 2, 2, 2, 479]⟩,
  ⟨15583,5,14,[2, 3, 7, 7, 53]⟩,
  ⟨16229,2,14,[2, 2, 4057]⟩,
  ⟨16633,15,15,[2, 2, 2, 3, 3, 3, 7, 11]⟩,
  ⟨17387,2,15,[2, 8693]⟩,
  ⟨17449,14,15,[2, 2, 2, 3, 727]⟩,
  ⟨17863,6,15,[2, 3, 13, 229]⟩,
  ⟨18191,29,15,[2, 5, 17, 107]⟩,
  ⟨19301,2,15,[2, 2, 5, 5, 193]⟩,
  ⟨19417,5,15,[2, 2, 2, 3, 809]⟩,
  ⟨19427,2,15,[2, 11, 883]⟩,
  ⟨19661,2,15,[2, 2, 5, 983]⟩,
  ⟨20929,7,15,[2, 2, 2, 2, 2, 2, 3, 109]⟩,
  ⟨20959,7,15,[2, 3, 7, 499]⟩,
  ⟨22039,6,15,[2, 3, 3673]⟩,
  ⟨23209,31,15,[2, 2, 2, 3, 967]⟩,
  ⟨23311,3,15,[2, 3, 3, 5, 7, 37]⟩,
  ⟨24499,2,15,[2, 3, 3, 1361]⟩,
  ⟨25583,5,15,[2, 12791]⟩,
  ⟨26249,3,15,[2, 2, 2, 17, 193]⟩,
  ⟨27239,7,15,[2, 13619]⟩,
  ⟨27851,2,15,[2, 5, 5, 557]⟩,
  ⟨29501,2,15,[2, 2, 5, 5, 5, 59]⟩,
  ⟨30071,13,15,[2, 5, 31, 97]⟩,
  ⟨30517,2,15,[2, 2, 3, 2543]⟩,
  ⟨31033,10,15,[2, 2, 2, 3, 3, 431]⟩,
  ⟨31729,7,15,[2, 2, 2, 2, 3, 661]⟩,
  ⟨32377,5,15,[2, 2, 2, 3, 19, 71]⟩,
  ⟨34519,3,16,[2, 3, 11, 523]⟩,
  ⟨34673,3,16,[2, 2, 2, 2, 11, 197]⟩,
  ⟨35227,2,16,[2, 3, 3, 19, 103]⟩,
  ⟨36109,2,16,[2, 2, 3, 3, 17, 59]⟩,
  ⟨36217,19,16,[2, 2, 2, 3, 3, 503]⟩,
  ⟨38767,5,16,[2, 3, 7, 13, 71]⟩,
  ⟨39089,3,16,[2, 2, 2, 2, 7, 349]⟩,
  ⟨39727,3,16,[2, 3, 3, 2207]⟩,
  ⟨40699,2,16,[2, 3, 3, 7, 17, 19]⟩,
  ⟨41231,7,16,[2, 5, 7, 19, 31]⟩,
  ⟨42373,5,16,[2, 2, 3, 3, 11, 107]⟩,
  ⟨43691,6,16,[2, 5, 17, 257]⟩,
  ⟨46219,3,16,[2, 3, 7703]⟩,
  ⟨46727,5,16,[2, 61, 383]⟩,
  ⟨47293,6,16,[2, 2, 3, 7, 563]⟩,
  ⟨47417,3,16,[2, 2, 2, 5927]⟩,
  ⟨47903,7,16,[2, 43, 557]⟩,
  ⟨48187,2,16,[2, 3, 3, 2677]⟩,
  ⟨49919,7,16,[2, 11, 2269]⟩,
  ⟨50527,3,16,[2, 3, 3, 7, 401]⟩,
  ⟨50873,3,16,[2, 2, 2, 6359]⟩,
  ⟨51239,23,16,[2, 11, 17, 137]⟩,
  ⟨51563,2,16,[2, 7, 29, 127]⟩,
  ⟨53927,5,16,[2, 59, 457]⟩,
  ⟨55807,3,16,[2, 3, 71, 131]⟩,
  ⟨56893,2,16,[2, 2, 3, 11, 431]⟩,
  ⟨58391,11,16,[2, 5, 5839]⟩,
  ⟨58991,7,16,[2, 5, 17, 347]⟩,
  ⟨59887,3,16,[2, 3, 3, 3, 1109]⟩,
  ⟨61681,29,16,[2, 2, 2, 2, 3, 5, 257]⟩,
  ⟨64919,7,16,[2, 7, 4637]⟩,
  ⟨65537,3,17,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨69379,2,17,[2, 3, 31, 373]⟩,
  ⟨69431,13,17,[2, 5, 53, 131]⟩,
  ⟨80779,2,17,[2, 3, 13463]⟩,
  ⟨81973,2,17,[2, 2, 3, 3, 3, 3, 11, 23]⟩,
  ⟨83563,2,17,[2, 3, 19, 733]⟩,
  ⟨83717,2,17,[2, 2, 20929]⟩,
  ⟨84421,2,17,[2, 2, 3, 3, 5, 7, 67]⟩,
  ⟨84713,3,17,[2, 2, 2, 10589]⟩,
  ⟨87211,13,17,[2, 3, 3, 3, 5, 17, 19]⟩,
  ⟨87631,6,17,[2, 3, 5, 23, 127]⟩,
  ⟨90823,6,17,[2, 3, 15137]⟩,
  ⟨91453,6,17,[2, 2, 3, 7621]⟩,
  ⟨99839,11,17,[2, 49919]⟩,
  ⟨103421,10,17,[2, 2, 5, 5171]⟩,
  ⟨104021,2,17,[2, 2, 5, 7, 743]⟩,
  ⟨105683,2,17,[2, 53, 997]⟩,
  ⟨108557,2,17,[2, 2, 7, 3877]⟩,
  ⟨109639,3,17,[2, 3, 3, 6091]⟩,
  ⟨111623,5,17,[2, 7, 7, 17, 67]⟩,
  ⟨115781,3,17,[2, 2, 5, 7, 827]⟩,
  ⟨119849,3,17,[2, 2, 2, 71, 211]⟩,
  ⟨121369,7,17,[2, 2, 2, 3, 13, 389]⟩,
  ⟨122069,2,17,[2, 2, 30517]⟩,
  ⟨122921,3,17,[2, 2, 2, 5, 7, 439]⟩,
  ⟨127241,3,17,[2, 2, 2, 5, 3181]⟩,
  ⟨131071,3,17,[2, 3, 5, 17, 257]⟩,
  ⟨145721,3,18,[2, 2, 2, 5, 3643]⟩,
  ⟨146021,2,18,[2, 2, 5, 7, 7, 149]⟩,
  ⟨149489,3,18,[2, 2, 2, 2, 9343]⟩,
  ⟨167039,11,18,[2, 47, 1777]⟩,
  ⟨169427,2,18,[2, 84713]⟩,
  ⟨169681,22,18,[2, 2, 2, 2, 3, 5, 7, 101]⟩,
  ⟨174761,3,18,[2, 2, 2, 5, 17, 257]⟩,
  ⟨174763,17,18,[2, 3, 3, 7, 19, 73]⟩,
  ⟨176329,14,18,[2, 2, 2, 3, 3, 31, 79]⟩,
  ⟨178481,3,18,[2, 2, 2, 2, 5, 23, 97]⟩,
  ⟨179951,7,18,[2, 5, 5, 59, 61]⟩,
  ⟨189583,3,18,[2, 3, 19, 1663]⟩,
  ⟨192557,2,18,[2, 2, 7, 13, 23, 23]⟩,
  ⟨192749,2,18,[2, 2, 48187]⟩,
  ⟨199679,7,18,[2, 99839]⟩,
  ⟨201961,13,18,[2, 2, 2, 3, 3, 3, 5, 11, 17]⟩,
  ⟨202109,2,18,[2, 2, 50527]⟩,
  ⟨208253,2,18,[2, 2, 11, 4733]⟩,
  ⟨218833,5,18,[2, 2, 2, 2, 3, 47, 97]⟩,
  ⟨222953,3,18,[2, 2, 2, 29, 31, 31]⟩,
  ⟨223247,5,18,[2, 111623]⟩,
  ⟨234791,13,18,[2, 5, 53, 443]⟩,
  ⟨235591,3,18,[2, 3, 5, 7853]⟩,
  ⟨239699,2,18,[2, 119849]⟩,
  ⟨252289,13,18,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73]⟩,
  ⟨262657,5,19,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]⟩,
  ⟨266129,3,19,[2, 2, 2, 2, 16633]⟩,
  ⟨268777,7,19,[2, 2, 2, 3, 3, 3733]⟩,
  ⟨277883,2,19,[2, 11, 17, 743]⟩,
  ⟨284041,19,19,[2, 2, 2, 3, 3, 3, 5, 263]⟩,
  ⟨291443,2,19,[2, 145721]⟩,
  ⟨297397,2,19,[2, 2, 3, 3, 11, 751]⟩,
  ⟨304049,3,19,[2, 2, 2, 2, 31, 613]⟩,
  ⟨315691,2,19,[2, 3, 5, 17, 619]⟩,
  ⟨320083,3,19,[2, 3, 7, 7621]⟩,
  ⟨332567,5,19,[2, 13, 12791]⟩,
  ⟨336533,2,19,[2, 2, 7, 7, 17, 101]⟩,
  ⟨337279,3,19,[2, 3, 67, 839]⟩,
  ⟨349981,2,19,[2, 2, 3, 5, 19, 307]⟩,
  ⟨351931,2,19,[2, 3, 5, 11731]⟩,
  ⟨353747,2,19,[2, 83, 2131]⟩,
  ⟨359323,2,19,[2, 3, 59887]⟩,
  ⟨421133,2,19,[2, 2, 127, 829]⟩,
  ⟨486391,3,19,[2, 3, 5, 31, 523]⟩,
  ⟨524287,3,19,[2, 3, 3, 3, 7, 19, 73]⟩,
  ⟨545731,3,20,[2, 3, 5, 18191]⟩,
  ⟨555767,5,20,[2, 277883]⟩,
  ⟨582223,3,20,[2, 3, 23, 4219]⟩,
  ⟨585911,14,20,[2, 5, 13, 4507]⟩,
  ⟨593003,2,20,[2, 479, 619]⟩,
  ⟨599479,6,20,[2, 3, 11, 31, 293]⟩,
  ⟨608099,2,20,[2, 304049]⟩,
  ⟨656671,3,20,[2, 3, 5, 7, 53, 59]⟩,
  ⟨665789,2,20,[2, 2, 17, 9791]⟩,
  ⟨689341,2,20,[2, 2, 3, 5, 11489]⟩,
  ⟨740227,2,20,[2, 3, 107, 1153]⟩,
  ⟨827369,3,20,[2, 2, 2, 103421]⟩,
  ⟨827767,3,20,[2, 3, 3, 3, 15329]⟩,
  ⟨842267,2,20,[2, 421133]⟩,
  ⟨847477,2,20,[2, 2, 3, 3, 3, 7, 19, 59]⟩,
  ⟨875333,2,20,[2, 2, 218833]⟩,
  ⟨910229,2,20,[2, 2, 11, 137, 151]⟩,
  ⟨936659,2,20,[2, 269, 1741]⟩,
  ⟨1034731,2,20,[2, 3, 3, 5, 11497]⟩,
  ⟨1040447,5,20,[2, 11, 47293]⟩,
  ⟨1048573,2,20,[2, 2, 3, 3, 3, 7, 19, 73]⟩,
  ⟨1075957,2,21,[2, 2, 3, 7, 12809]⟩,
  ⟨1130807,10,21,[2, 17, 79, 421]⟩,
  ⟨1197743,5,21,[2, 7, 13, 6581]⟩,
  ⟨1212847,5,21,[2, 3, 19, 10639]⟩,
  ⟨1304741,2,21,[2, 2, 5, 89, 733]⟩,
  ⟨1524287,5,21,[2, 233, 3271]⟩,
  ⟨1562887,3,21,[2, 3, 3, 13, 6679]⟩,
  ⟨1583689,11,21,[2, 2, 2, 3, 19, 23, 151]⟩,
  ⟨1654739,2,21,[2, 827369]⟩,
  ⟨1697197,2,21,[2, 2, 3, 29, 4877]⟩,
  ⟨2099863,3,22,[2, 3, 3, 43, 2713]⟩,
  ⟨2192917,2,22,[2, 2, 3, 11, 37, 449]⟩,
  ⟨2358887,5,22,[2, 17, 69379]⟩,
  ⟨2387401,31,22,[2, 2, 2, 3, 5, 5, 23, 173]⟩,
  ⟨2676433,15,22,[2, 2, 2, 2, 3, 11, 37, 137]⟩,
  ⟨2747707,2,22,[2, 3, 13, 35227]⟩,
  ⟨2796203,5,22,[2, 23, 89, 683]⟩,
  ⟨3033169,7,22,[2, 2, 2, 2, 3, 29, 2179]⟩,
  ⟨3303827,2,22,[2, 787, 2099]⟩,
  ⟨3780781,2,22,[2, 2, 3, 5, 61, 1033]⟩,
  ⟨3791687,5,22,[2, 37, 51239]⟩,
  ⟨4995227,2,23,[2, 193, 12941]⟩,
  ⟨5101493,2,23,[2, 2, 11, 23, 71, 71]⟩,
  ⟨5608409,3,23,[2, 2, 2, 13, 53927]⟩,
  ⟨6181079,11,23,[2, 41, 43, 1753]⟩,
  ⟨6596077,5,23,[2, 2, 3, 523, 1051]⟩,
  ⟨6856189,2,23,[2, 2, 3, 19, 30071]⟩,
  ⟨6863347,3,23,[2, 3, 3, 3, 7, 67, 271]⟩,
  ⟨6868571,2,23,[2, 5, 73, 97, 97]⟩,
  ⟨7190971,10,23,[2, 3, 5, 239699]⟩,
  ⟨8060489,3,23,[2, 2, 2, 23, 71, 617]⟩,
  ⟨8668697,3,24,[2, 2, 2, 97, 11171]⟩,
  ⟨8789327,5,24,[2, 7, 7, 13, 6899]⟩,
  ⟨9377323,2,24,[2, 3, 1562887]⟩,
  ⟨9762163,2,24,[2, 3, 19, 19, 4507]⟩,
  ⟨10822411,3,24,[2, 3, 3, 3, 3, 5, 31, 431]⟩,
  ⟨12362159,17,24,[2, 6181079]⟩,
  ⟨13264529,3,24,[2, 2, 2, 2, 31, 47, 569]⟩,
  ⟨15180797,2,24,[2, 2, 17, 223247]⟩,
  ⟨15735871,7,24,[2, 3, 3, 3, 3, 5, 19427]⟩,
  ⟨15790321,19,24,[2, 2, 2, 2, 3, 3, 5, 7, 13, 241]⟩,
  ⟨17118917,2,25,[2, 2, 83, 51563]⟩,
  ⟨18227257,15,25,[2, 2, 2, 3, 31, 24499]⟩,
  ⟨19323767,5,25,[2, 7, 11, 179, 701]⟩,
  ⟨20394401,3,25,[2, 2, 2, 2, 2, 5, 5, 13, 37, 53]⟩,
  ⟨22744411,10,25,[2, 3, 5, 13, 29, 2011]⟩,
  ⟨23904637,2,25,[2, 2, 3, 7, 23, 12373]⟩,
  ⟨24460309,7,25,[2, 2, 3, 3, 197, 3449]⟩,
  ⟨29712677,2,25,[2, 2, 7, 523, 2029]⟩,
  ⟨29971363,2,25,[2, 3, 4995227]⟩,
  ⟨36653167,3,26,[2, 3, 3, 11, 19, 9743]⟩,
  ⟨41369257,7,26,[2, 2, 2, 3, 3, 37, 53, 293]⟩,
  ⟨41751713,3,26,[2, 2, 2, 2, 2, 1304741]⟩,
  ⟨45098629,2,26,[2, 2, 3, 19, 223, 887]⟩,
  ⟨53083619,2,26,[2, 7, 3791687]⟩,
  ⟨59078639,7,26,[2, 17, 19, 91453]⟩,
  ⟨67254877,2,27,[2, 2, 3, 3, 13, 131, 1097]⟩,
  ⟨87088613,2,27,[2, 2, 13, 881, 1901]⟩,
  ⟨93702643,13,27,[2, 3, 11, 11, 19, 6793]⟩,
  ⟨99357119,7,27,[2, 7, 19, 199, 1877]⟩,
  ⟨106167239,17,27,[2, 53083619]⟩,
  ⟨108224111,7,27,[2, 5, 10822411]⟩,
  ⟨115055537,3,27,[2, 2, 2, 2, 7190971]⟩,
  ⟨116855749,10,27,[2, 2, 3, 3, 61, 127, 419]⟩,
  ⟨125198701,2,27,[2, 2, 3, 5, 5, 11, 11, 3449]⟩,
  ⟨164511353,3,28,[2, 2, 2, 41, 59, 8501]⟩,
  ⟨174401083,3,28,[2, 3, 3, 2333, 4153]⟩,
  ⟨180394517,2,28,[2, 2, 45098629]⟩,
  ⟨186728147,5,28,[2, 11, 179, 47417]⟩,
  ⟨214767587,2,28,[2, 11, 9762163]⟩,
  ⟨246912443,2,28,[2, 7, 2239, 7877]⟩,
  ⟨270551689,26,29,[2, 2, 2, 3, 11, 337, 3041]⟩,
  ⟨293193163,2,29,[2, 3, 3, 3, 509, 10667]⟩,
  ⟨397247659,2,29,[2, 3, 113, 585911]⟩,
  ⟨522531679,3,29,[2, 3, 87088613]⟩,
  ⟨536870909,2,29,[2, 2, 7, 73, 262657]⟩,
  ⟨605010191,7,30,[2, 5, 59, 151, 6791]⟩,
  ⟨616318177,5,30,[2, 2, 2, 2, 2, 3, 37, 167, 1039]⟩,
  ⟨676158367,3,30,[2, 3, 13, 8668697]⟩,
  ⟨695344627,2,30,[2, 3, 3, 37, 67, 15583]⟩,
  ⟨712176643,2,30,[2, 3, 3, 41, 431, 2239]⟩,
  ⟨1737929729,3,31,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1697197]⟩,
  ⟨2147483647,7,31,[2, 3, 3, 7, 11, 31, 151, 331]⟩,
  ⟨2734515659,2,32,[2, 7, 7, 241, 115781]⟩,
  ⟨4315876273,5,33,[2, 2, 2, 2, 3, 3, 29971363]⟩,
  ⟨5469031319,11,33,[2, 2734515659]⟩,
  ⟨5965159033,5,33,[2, 2, 2, 3, 3, 3, 7, 829, 4759]⟩,
  ⟨6264562729,7,33,[2, 2, 2, 3, 5449, 47903]⟩,
  ⟨7257327067,3,33,[2, 3, 3, 11, 36653167]⟩,
  ⟨8517349453,2,33,[2, 2, 3, 17, 41751713]⟩,
  ⟨10272809369,3,34,[2, 2, 2, 17, 73, 1034731]⟩,
  ⟨23100491467,7,35,[2, 3, 3, 3, 13, 197, 167039]⟩,
  ⟨42362119169,3,36,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 41369257]⟩,
  ⟨64974350269,2,36,[2, 2, 3, 3, 17, 106167239]⟩,
  ⟨68790591277,13,37,[2, 2, 3, 11, 857, 608099]⟩,
  ⟨229699315399,7,38,[2, 3, 7, 5469031319]⟩,
  ⟨235260911423,5,38,[2, 2099, 4493, 12473]⟩,
  ⟨359683701571,3,39,[2, 3, 3, 5, 740227, 5399]⟩,
  ⟨497401731493,2,39,[2, 2, 3, 193, 214767587]⟩,
  ⟨902163386893,2,40,[2, 2, 3, 90823, 827767]⟩,
  ⟨1586079934801,7,41,[2, 2, 2, 2, 3, 5, 5, 79, 2089, 8009]⟩,
  ⟨2118095062843,3,41,[2, 3, 11, 17, 19, 99357119]⟩,
  ⟨3203431780337,3,42,[2, 2, 2, 2, 59, 421, 8060489]⟩,
  ⟨3511578656819,2,42,[2, 43, 36109, 1130807]⟩,
  ⟨4432676798593,5,43,[2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419]⟩,
  ⟨5629499534213,2,43,[2, 2, 137, 10272809369]⟩,
  ⟨6343098066719,7,43,[2, 7, 23, 29, 167, 709, 5737]⟩,
  ⟨8472380251373,2,43,[2, 2, 2118095062843]⟩,
  ⟨24677258232167,5,45,[2, 41, 58991, 5101493]⟩,
  ⟨41893950022051,3,46,[2, 3, 5, 5, 7, 67, 2671, 222953]⟩,
  ⟨43294085790719,14,46,[2, 7, 73, 42362119169]⟩,
  ⟨47657138913973,6,46,[2, 2, 3, 3, 3, 7, 233, 270551689]⟩,
  ⟨83399993099453,2,47,[2, 2, 4831, 4315876273]⟩,
  ⟨90695524276813,6,47,[2, 2, 3, 7, 13, 19, 953, 1217, 3769]⟩,
  ⟨340697844150959,7,49,[2, 7, 116855749, 208253]⟩,
  ⟨381257111311787,2,49,[2, 127, 173, 449, 19323767]⟩,
  ⟨418939500220511,19,49,[2, 5, 41893950022051]⟩,
  ⟨667199944795627,2,50,[2, 3, 3, 11, 67, 3313, 15180797]⟩,
  ⟨681395688301919,13,50,[2, 340697844150959]⟩,
  ⟨750599937895081,11,50,[2, 2, 2, 3, 5, 7, 13, 17, 97, 241, 257, 673]⟩,
  ⟨1334399889591257,3,51,[2, 2, 2, 709, 235260911423]⟩,
  ⟨2287542667870727,7,52,[2, 7, 557, 1571, 186728147]⟩,
  ⟨3695261232714253,7,52,[2, 2, 3, 2676433, 115055537]⟩,
  ⟨8006399337547547,2,53,[2, 13, 2676433, 115055537]⟩,
  ⟨12009599006321321,3,54,[2, 2, 2, 5, 53, 157, 1613, 2731, 8191]⟩,
  ⟨24019198012642643,2,55,[2, 12009599006321321]⟩,
  ⟨26202761468337431,17,55,[2, 5, 6596077, 397247659]⟩]
def ps : List ℕ := 2 :: pData.map FastPrime.PCert.p
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma primeData_checked : FastPrime.checkPs [2] pData = true := by decide +kernel
lemma primes_sound : ∀ q ∈ ps, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · subst q; exact Nat.prime_two
  · exact FastPrime.checkPs_sound (known:=[2]) (rs:=pData)
      (fun z hz => by simp at hz; subst z; exact Nat.prime_two) primeData_checked q h

structure Cert where
  row : Row
  valid : ¬ Reachable row.m row.k

def mk (r : Row) (deps : List Cert)
    (h : checkRow ps (deps.map Cert.row) r = true) : Cert :=
  ⟨r, row_sound primes_sound r (by
    intro q hq _
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    exact c.valid) h⟩

def c0:=mk ⟨23,10,[(23,1)],2,0,0⟩ [] (by decide +kernel)
def c1:=mk ⟨29,10,[(29,1)],2,0,0⟩ [] (by decide +kernel)
def c2:=mk ⟨31,10,[(31,1)],2,0,0⟩ [] (by decide +kernel)
def c3:=mk ⟨47,12,[(47,1)],2,0,0⟩ [] (by decide +kernel)
def c4:=mk ⟨53,12,[(53,1)],2,0,0⟩ [] (by decide +kernel)
def c5:=mk ⟨58,12,[(2,1),(29,1)],2,0,1⟩ [c1] (by decide +kernel)
def c6:=mk ⟨59,13,[(59,1)],2,0,0⟩ [c5] (by decide +kernel)
def c7:=mk ⟨62,12,[(2,1),(31,1)],2,0,1⟩ [c2] (by decide +kernel)
def c8:=mk ⟨67,13,[(67,1)],2,0,0⟩ [] (by decide +kernel)
def c9:=mk ⟨69,13,[(3,1),(23,1)],2,0,2⟩ [c0] (by decide +kernel)
def c10:=mk ⟨79,13,[(79,1)],2,0,0⟩ [] (by decide +kernel)
def c11:=mk ⟨87,13,[(3,1),(29,1)],2,0,2⟩ [c1] (by decide +kernel)
def c12:=mk ⟨89,14,[(89,1)],2,0,0⟩ [] (by decide +kernel)
def c13:=mk ⟨93,13,[(3,1),(31,1)],2,0,2⟩ [c2] (by decide +kernel)
def c14:=mk ⟨103,14,[(103,1)],2,0,0⟩ [] (by decide +kernel)
def c15:=mk ⟨106,14,[(2,1),(53,1)],2,0,1⟩ [c4] (by decide +kernel)
def c16:=mk ⟨113,14,[(113,1)],2,0,0⟩ [] (by decide +kernel)
def c17:=mk ⟨115,14,[(5,1),(23,1)],2,0,4⟩ [] (by decide +kernel)
def c18:=mk ⟨116,14,[(2,2),(29,1)],2,0,3001⟩ [c1,c5] (by decide +kernel)
def c19:=mk ⟨118,14,[(2,1),(59,1)],2,0,1⟩ [c6] (by decide +kernel)
def c20:=mk ⟨119,14,[(7,1),(17,1)],2,0,5⟩ [] (by decide +kernel)
def c21:=mk ⟨121,14,[(11,2)],2,0,6⟩ [] (by decide +kernel)
def c22:=mk ⟨124,14,[(2,2),(31,1)],2,0,3001⟩ [c2,c7] (by decide +kernel)
def c23:=mk ⟨125,14,[(5,3)],2,0,4⟩ [] (by decide +kernel)
def c24:=mk ⟨127,14,[(127,1)],2,0,0⟩ [] (by decide +kernel)
def c25:=mk ⟨134,15,[(2,1),(67,1)],2,0,1⟩ [c8] (by decide +kernel)
def c26:=mk ⟨141,15,[(3,1),(47,1)],2,0,2⟩ [c3] (by decide +kernel)
def c27:=mk ⟨151,15,[(151,1)],2,0,0⟩ [] (by decide +kernel)
def c28:=mk ⟨157,15,[(157,1)],2,0,0⟩ [] (by decide +kernel)
def c29:=mk ⟨159,15,[(3,1),(53,1)],2,0,2⟩ [c4] (by decide +kernel)
def c30:=mk ⟨174,15,[(2,1),(3,1),(29,1)],2,0,4001002⟩ [c1,c5,c11] (by decide +kernel)
def c31:=mk ⟨177,16,[(3,1),(59,1)],2,0,2⟩ [c6] (by decide +kernel)
def c32:=mk ⟨186,15,[(2,1),(3,1),(31,1)],2,0,4001002⟩ [c2,c7,c13] (by decide +kernel)
def c33:=mk ⟨201,16,[(3,1),(67,1)],2,0,2⟩ [c8] (by decide +kernel)
def c34:=mk ⟨206,16,[(2,1),(103,1)],2,0,1⟩ [c14] (by decide +kernel)
def c35:=mk ⟨212,16,[(2,2),(53,1)],2,0,3001⟩ [c4,c15] (by decide +kernel)
def c36:=mk ⟨215,16,[(5,1),(43,1)],2,0,4⟩ [] (by decide +kernel)
def c37:=mk ⟨221,16,[(13,1),(17,1)],2,0,7⟩ [] (by decide +kernel)
def c38:=mk ⟨226,16,[(2,1),(113,1)],2,0,1⟩ [c16] (by decide +kernel)
def c39:=mk ⟨230,16,[(2,1),(5,1),(23,1)],2,0,6001004⟩ [c17] (by decide +kernel)
def c40:=mk ⟨232,16,[(2,3),(29,1)],2,0,5003001⟩ [c1,c5,c18] (by decide +kernel)
def c41:=mk ⟨233,17,[(233,1)],3,1000,0⟩ [c40] (by decide +kernel)
def c42:=mk ⟨238,16,[(2,1),(7,1),(17,1)],2,0,7001005⟩ [c20] (by decide +kernel)
def c43:=mk ⟨241,16,[(241,1)],2,0,0⟩ [] (by decide +kernel)
def c44:=mk ⟨242,16,[(2,1),(11,2)],2,0,1006⟩ [c21] (by decide +kernel)
def c45:=mk ⟨245,16,[(5,1),(7,2)],2,0,4005⟩ [] (by decide +kernel)
def c46:=mk ⟨250,16,[(2,1),(5,3)],2,0,6001004⟩ [c23] (by decide +kernel)
def c47:=mk ⟨251,17,[(251,1)],2,0,0⟩ [c46] (by decide +kernel)
def c48:=mk ⟨253,16,[(11,1),(23,1)],2,0,6⟩ [] (by decide +kernel)
def c49:=mk ⟨254,16,[(2,1),(127,1)],2,0,1⟩ [c24] (by decide +kernel)
def c50:=mk ⟨261,16,[(3,2),(29,1)],2,0,5002⟩ [c1,c11] (by decide +kernel)
def c51:=mk ⟨265,17,[(5,1),(53,1)],2,0,4⟩ [c4] (by decide +kernel)
def c52:=mk ⟨314,17,[(2,1),(157,1)],2,0,1⟩ [c28] (by decide +kernel)
def c53:=mk ⟨318,17,[(2,1),(3,1),(53,1)],2,0,4001002⟩ [c4,c15,c29] (by decide +kernel)
def c54:=mk ⟨339,17,[(3,1),(113,1)],2,0,2⟩ [c16] (by decide +kernel)
def c55:=mk ⟨341,18,[(11,1),(31,1)],2,0,7⟩ [c2] (by decide +kernel)
def c56:=mk ⟨345,17,[(3,1),(5,1),(23,1)],2,0,7002004⟩ [c17] (by decide +kernel)
def c57:=mk ⟨348,17,[(2,2),(3,1),(29,1)],2,0,6003004001002⟩ [c1,c5,c11,c18,c30] (by decide +kernel)
def c58:=mk ⟨354,17,[(2,1),(3,1),(59,1)],2,0,4001002⟩ [c6,c19,c31] (by decide +kernel)
def c59:=mk ⟨357,17,[(3,1),(7,1),(17,1)],2,0,2005008⟩ [c20] (by decide +kernel)
def c60:=mk ⟨363,17,[(3,1),(11,2)],2,0,2006⟩ [c21] (by decide +kernel)
def c61:=mk ⟨381,17,[(3,1),(127,1)],2,0,2⟩ [c24] (by decide +kernel)
def c62:=mk ⟨402,18,[(2,1),(3,1),(67,1)],2,0,4001002⟩ [c8,c25,c33] (by decide +kernel)
def c63:=mk ⟨430,18,[(2,1),(5,1),(43,1)],2,0,6001004⟩ [c36] (by decide +kernel)
def c64:=mk ⟨431,18,[(431,1)],2,0,0⟩ [] (by decide +kernel)
def c65:=mk ⟨445,18,[(5,1),(89,1)],2,0,4⟩ [] (by decide +kernel)
def c66:=mk ⟨452,18,[(2,2),(113,1)],2,0,3001⟩ [c16,c38] (by decide +kernel)
def c67:=mk ⟨455,18,[(5,1),(7,1),(13,1)],2,0,4005007⟩ [] (by decide +kernel)
def c68:=mk ⟨466,18,[(2,1),(233,1)],2,0,1⟩ [c41] (by decide +kernel)
def c69:=mk ⟨471,18,[(3,1),(157,1)],2,0,2⟩ [c28] (by decide +kernel)
def c70:=mk ⟨476,18,[(2,2),(7,1),(17,1)],2,0,3007001005008⟩ [c20,c42] (by decide +kernel)
def c71:=mk ⟨482,18,[(2,1),(241,1)],2,0,1⟩ [c43] (by decide +kernel)
def c72:=mk ⟨484,18,[(2,2),(11,2)],2,0,3008001006⟩ [c21,c44] (by decide +kernel)
def c73:=mk ⟨485,18,[(5,1),(97,1)],2,0,4⟩ [] (by decide +kernel)
def c74:=mk ⟨493,18,[(17,1),(29,1)],2,0,8⟩ [] (by decide +kernel)
def c75:=mk ⟨502,18,[(2,1),(251,1)],2,0,1⟩ [c47] (by decide +kernel)
def c76:=mk ⟨506,18,[(2,1),(11,1),(23,1)],2,0,8001006⟩ [c48] (by decide +kernel)
def c77:=mk ⟨508,18,[(2,2),(127,1)],2,0,3001⟩ [c24,c49] (by decide +kernel)
def c78:=mk ⟨509,18,[(509,1)],2,0,0⟩ [] (by decide +kernel)
def c79:=mk ⟨511,18,[(7,1),(73,1)],2,0,5⟩ [] (by decide +kernel)
def c80:=mk ⟨522,18,[(2,1),(3,2),(29,1)],2,0,7004001005002⟩ [c1,c5,c11,c30,c50] (by decide +kernel)
def c81:=mk ⟨551,19,[(19,1),(29,1)],2,0,8⟩ [c1] (by decide +kernel)
def c82:=mk ⟨565,19,[(5,1),(113,1)],2,0,4⟩ [c16] (by decide +kernel)
def c83:=mk ⟨595,19,[(5,1),(7,1),(17,1)],2,0,4005008⟩ [c20] (by decide +kernel)
def c84:=mk ⟨601,19,[(601,1)],2,0,0⟩ [] (by decide +kernel)
def c85:=mk ⟨623,19,[(7,1),(89,1)],2,0,5⟩ [] (by decide +kernel)
def c86:=mk ⟨628,19,[(2,2),(157,1)],2,0,3001⟩ [c28,c52] (by decide +kernel)
def c87:=mk ⟨631,19,[(631,1)],2,0,0⟩ [] (by decide +kernel)
def c88:=mk ⟨635,19,[(5,1),(127,1)],2,0,4⟩ [c24] (by decide +kernel)
def c89:=mk ⟨645,19,[(3,1),(5,1),(43,1)],2,0,7002004⟩ [c36] (by decide +kernel)
def c90:=mk ⟨663,19,[(3,1),(13,1),(17,1)],2,0,2007008⟩ [c37] (by decide +kernel)
def c91:=mk ⟨673,19,[(673,1)],2,0,0⟩ [] (by decide +kernel)
def c92:=mk ⟨678,19,[(2,1),(3,1),(113,1)],2,0,4001002⟩ [c16,c38,c54] (by decide +kernel)
def c93:=mk ⟨679,19,[(7,1),(97,1)],2,0,5⟩ [] (by decide +kernel)
def c94:=mk ⟨682,19,[(2,1),(11,1),(31,1)],2,0,9001007⟩ [] (by decide +kernel)
def c95:=mk ⟨683,19,[(683,1)],2,0,0⟩ [] (by decide +kernel)
def c96:=mk ⟨690,19,[(2,1),(3,1),(5,1),(23,1)],2,0,4006001007002004009⟩ [c17,c39,c56] (by decide +kernel)
def c97:=mk ⟨694,19,[(2,1),(347,1)],2,0,1⟩ [] (by decide +kernel)
def c98:=mk ⟨696,19,[(2,3),(3,1),(29,1)],2,0,8005006003004001002⟩ [c1,c5,c11,c18,c30,c40,c57] (by decide +kernel)
def c99:=mk ⟨698,19,[(2,1),(349,1)],2,0,1⟩ [] (by decide +kernel)
def c100:=mk ⟨699,20,[(3,1),(233,1)],3,1000,2⟩ [c41,c99] (by decide +kernel)
def c101:=mk ⟨709,19,[(709,1)],2,0,0⟩ [] (by decide +kernel)
def c102:=mk ⟨712,19,[(2,3),(89,1)],2,0,5003001⟩ [] (by decide +kernel)
def c103:=mk ⟨713,20,[(23,1),(31,1)],3,1000,9⟩ [c2,c102] (by decide +kernel)
def c104:=mk ⟨714,19,[(2,1),(3,1),(7,1),(17,1)],2,0,4007001008002005008⟩ [c20,c42,c59] (by decide +kernel)
def c105:=mk ⟨721,19,[(7,1),(103,1)],2,0,5⟩ [] (by decide +kernel)
def c106:=mk ⟨723,19,[(3,1),(241,1)],2,0,2⟩ [c43] (by decide +kernel)
def c107:=mk ⟨726,19,[(2,1),(3,1),(11,2)],2,0,4008001002006⟩ [c21,c44,c60] (by decide +kernel)
def c108:=mk ⟨735,19,[(3,1),(5,1),(7,2)],2,0,7008002004005⟩ [c45] (by decide +kernel)
def c109:=mk ⟨753,20,[(3,1),(251,1)],2,0,2⟩ [c47] (by decide +kernel)
def c110:=mk ⟨762,19,[(2,1),(3,1),(127,1)],2,0,4001002⟩ [c24,c49,c61] (by decide +kernel)
def c111:=mk ⟨783,19,[(3,3),(29,1)],2,0,8005002⟩ [c1,c11,c50] (by decide +kernel)
def c112:=mk ⟨785,20,[(5,1),(157,1)],2,0,4⟩ [c28] (by decide +kernel)
def c113:=mk ⟨795,20,[(3,1),(5,1),(53,1)],2,0,7002004⟩ [c4,c29,c51] (by decide +kernel)
def c114:=mk ⟨827,20,[(827,1)],2,0,0⟩ [] (by decide +kernel)
def c115:=mk ⟨860,20,[(2,2),(5,1),(43,1)],2,0,8003006001004⟩ [c36,c63] (by decide +kernel)
def c116:=mk ⟨881,20,[(881,1)],2,0,0⟩ [] (by decide +kernel)
def c117:=mk ⟨910,20,[(2,1),(5,1),(7,1),(13,1)],2,0,6007009001004005007⟩ [c67] (by decide +kernel)
def c118:=mk ⟨911,20,[(911,1)],2,0,0⟩ [] (by decide +kernel)
def c119:=mk ⟨935,20,[(5,1),(11,1),(17,1)],2,0,4006008⟩ [] (by decide +kernel)
def c120:=mk ⟨942,20,[(2,1),(3,1),(157,1)],2,0,4001002⟩ [c28,c52,c69] (by decide +kernel)
def c121:=mk ⟨968,20,[(2,3),(11,2)],2,0,5003008001006⟩ [c21,c44,c72] (by decide +kernel)
def c122:=mk ⟨986,20,[(2,1),(17,1),(29,1)],2,0,1008009⟩ [c74] (by decide +kernel)
def c123:=mk ⟨1004,20,[(2,2),(251,1)],2,0,3001⟩ [c47,c75] (by decide +kernel)
def c124:=mk ⟨1012,20,[(2,2),(11,1),(23,1)],2,0,3008001006008⟩ [c48,c76] (by decide +kernel)
def c125:=mk ⟨1022,20,[(2,1),(7,1),(73,1)],2,0,7001005⟩ [c79] (by decide +kernel)
def c126:=mk ⟨1023,21,[(3,1),(11,1),(31,1)],2,0,2007010⟩ [c2,c13,c55,c125] (by decide +kernel)
def c127:=mk ⟨1035,20,[(3,2),(5,1),(23,1)],2,0,5007002004009⟩ [c17,c56] (by decide +kernel)
def c128:=mk ⟨1044,20,[(2,2),(3,2),(29,1)],2,0,6003007004001005002010⟩ [c1,c5,c11,c18,c30,c50,c57,c80] (by decide +kernel)
def c129:=mk ⟨1071,20,[(3,2),(7,1),(17,1)],2,0,5008002005008⟩ [c20,c59] (by decide +kernel)
def c130:=mk ⟨1089,20,[(3,2),(11,2)],2,0,5009002006⟩ [c21,c60] (by decide +kernel)
def c131:=mk ⟨1102,21,[(2,1),(19,1),(29,1)],2,0,1008010⟩ [c1,c5,c81] (by decide +kernel)
def c132:=mk ⟨1103,22,[(1103,1)],3,1000,0⟩ [c131] (by decide +kernel)
def c133:=mk ⟨1105,21,[(5,1),(13,1),(17,1)],2,0,4007008⟩ [c37] (by decide +kernel)
def c134:=mk ⟨1130,21,[(2,1),(5,1),(113,1)],2,0,6001004⟩ [c16,c38,c82] (by decide +kernel)
def c135:=mk ⟨1143,20,[(3,2),(127,1)],2,0,5002⟩ [c24,c61] (by decide +kernel)
def c136:=mk ⟨1205,21,[(5,1),(241,1)],2,0,4⟩ [c43] (by decide +kernel)
def c137:=mk ⟨1246,21,[(2,1),(7,1),(89,1)],2,0,7001005⟩ [c85] (by decide +kernel)
def c138:=mk ⟨1247,22,[(29,1),(43,1)],3,1000,10⟩ [c1,c137] (by decide +kernel)
def c139:=mk ⟨1261,21,[(13,1),(97,1)],2,0,7⟩ [] (by decide +kernel)
def c140:=mk ⟨1270,21,[(2,1),(5,1),(127,1)],2,0,6001004⟩ [c24,c49,c88] (by decide +kernel)
def c141:=mk ⟨1285,21,[(5,1),(257,1)],2,0,4⟩ [] (by decide +kernel)
def c142:=mk ⟨1290,21,[(2,1),(3,1),(5,1),(43,1)],2,0,9004006001007002004⟩ [c36,c63,c89] (by decide +kernel)
def c143:=mk ⟨1335,21,[(3,1),(5,1),(89,1)],2,0,7002004⟩ [c65] (by decide +kernel)
def c144:=mk ⟨1346,21,[(2,1),(673,1)],2,0,1⟩ [c91] (by decide +kernel)
def c145:=mk ⟨1349,21,[(19,1),(71,1)],2,0,8⟩ [] (by decide +kernel)
def c146:=mk ⟨1358,21,[(2,1),(7,1),(97,1)],2,0,7001005⟩ [c93] (by decide +kernel)
def c147:=mk ⟨1364,21,[(2,2),(11,1),(31,1)],2,0,3009001007009⟩ [c94] (by decide +kernel)
def c148:=mk ⟨1365,21,[(3,1),(5,1),(7,1),(13,1)],2,0,7008002010004005007⟩ [c67] (by decide +kernel)
def c149:=mk ⟨1379,21,[(7,1),(197,1)],2,0,5⟩ [] (by decide +kernel)
def c150:=mk ⟨1381,21,[(1381,1)],2,0,0⟩ [] (by decide +kernel)
def c151:=mk ⟨1387,21,[(19,1),(73,1)],2,0,8⟩ [] (by decide +kernel)
def c152:=mk ⟨1398,21,[(2,1),(3,1),(233,1)],2,0,4001002⟩ [c41,c68,c100] (by decide +kernel)
def c153:=mk ⟨1399,21,[(1399,1)],2,0,0⟩ [] (by decide +kernel)
def c154:=mk ⟨1418,21,[(2,1),(709,1)],2,0,1⟩ [c101] (by decide +kernel)
def c155:=mk ⟨1426,21,[(2,1),(23,1),(31,1)],2,0,1009009⟩ [c103] (by decide +kernel)
def c156:=mk ⟨1428,21,[(2,2),(3,1),(7,1),(17,1)],2,0,6009003004007010001008002005008⟩ [c20,c42,c59,c70,c104] (by decide +kernel)
def c157:=mk ⟨1435,21,[(5,1),(7,1),(41,1)],2,0,9004005⟩ [] (by decide +kernel)
def c158:=mk ⟨1439,21,[(1439,1)],2,0,0⟩ [] (by decide +kernel)
def c159:=mk ⟨1442,21,[(2,1),(7,1),(103,1)],2,0,7001005⟩ [c105] (by decide +kernel)
def c160:=mk ⟨1446,21,[(2,1),(3,1),(241,1)],2,0,4001002⟩ [c43,c71,c106] (by decide +kernel)
def c161:=mk ⟨1452,21,[(2,2),(3,1),(11,2)],2,0,6003004008001009002006⟩ [c21,c44,c60,c72,c107] (by decide +kernel)
def c162:=mk ⟨1455,21,[(3,1),(5,1),(97,1)],2,0,7002004⟩ [c73] (by decide +kernel)
def c163:=mk ⟨1479,21,[(3,1),(17,1),(29,1)],2,0,2008009⟩ [c74] (by decide +kernel)
def c164:=mk ⟨1506,21,[(2,1),(3,1),(251,1)],2,0,4001002⟩ [c47,c75,c109] (by decide +kernel)
def c165:=mk ⟨1527,21,[(3,1),(509,1)],2,0,2⟩ [c78] (by decide +kernel)
def c166:=mk ⟨1533,21,[(3,1),(7,1),(73,1)],2,0,8002005⟩ [c79] (by decide +kernel)
def c167:=mk ⟨1547,22,[(7,1),(13,1),(17,1)],2,0,5007008⟩ [c20,c37] (by decide +kernel)
def c168:=mk ⟨1566,21,[(2,1),(3,3),(29,1)],2,0,7004001008005002010⟩ [c1,c5,c11,c30,c50,c80,c111] (by decide +kernel)
def c169:=mk ⟨1613,22,[(1613,1)],2,0,0⟩ [] (by decide +kernel)
def c170:=mk ⟨1649,22,[(17,1),(97,1)],2,0,8⟩ [] (by decide +kernel)
def c171:=mk ⟨1654,22,[(2,1),(827,1)],2,0,1⟩ [c114] (by decide +kernel)
def c172:=mk ⟨1687,22,[(7,1),(241,1)],2,0,5⟩ [c43] (by decide +kernel)
def c173:=mk ⟨1695,22,[(3,1),(5,1),(113,1)],2,0,7002004⟩ [c16,c54,c82] (by decide +kernel)
def c174:=mk ⟨1762,22,[(2,1),(881,1)],2,0,1⟩ [c116] (by decide +kernel)
def c175:=mk ⟨1785,22,[(3,1),(5,1),(7,1),(17,1)],2,0,7008002010004005008⟩ [c20,c59,c83] (by decide +kernel)
def c176:=mk ⟨1799,22,[(7,1),(257,1)],2,0,5⟩ [] (by decide +kernel)
def c177:=mk ⟨1801,22,[(1801,1)],2,0,0⟩ [] (by decide +kernel)
def c178:=mk ⟨1803,22,[(3,1),(601,1)],2,0,2⟩ [c84] (by decide +kernel)
def c179:=mk ⟨1820,22,[(2,2),(5,1),(7,1),(13,1)],2,0,8009003006007009001010004005007⟩ [c67,c117] (by decide +kernel)
def c180:=mk ⟨1822,22,[(2,1),(911,1)],2,0,1⟩ [c118] (by decide +kernel)
def c181:=mk ⟨1841,22,[(7,1),(263,1)],2,0,5⟩ [] (by decide +kernel)
def c182:=mk ⟨1870,22,[(2,1),(5,1),(11,1),(17,1)],2,0,6008010001004006008⟩ [c119] (by decide +kernel)
def c183:=mk ⟨1905,22,[(3,1),(5,1),(127,1)],2,0,7002004⟩ [c24,c61,c88] (by decide +kernel)
def c184:=mk ⟨1921,22,[(17,1),(113,1)],2,0,8⟩ [] (by decide +kernel)
def c185:=mk ⟨1972,22,[(2,2),(17,1),(29,1)],2,0,3010001008009⟩ [c74,c122] (by decide +kernel)
def c186:=mk ⟨1985,22,[(5,1),(397,1)],2,0,4⟩ [] (by decide +kernel)
def c187:=mk ⟨1989,22,[(3,2),(13,1),(17,1)],2,0,5010002007008⟩ [c37,c90] (by decide +kernel)
def c188:=mk ⟨2019,22,[(3,1),(673,1)],2,0,2⟩ [c91] (by decide +kernel)
def c189:=mk ⟨2024,22,[(2,3),(11,1),(23,1)],2,0,5010003008001006008⟩ [c48,c76,c124] (by decide +kernel)
def c190:=mk ⟨2037,22,[(3,1),(7,1),(97,1)],2,0,8002005⟩ [c93] (by decide +kernel)
def c191:=mk ⟨2044,22,[(2,2),(7,1),(73,1)],2,0,9003007001005⟩ [c79,c125] (by decide +kernel)
def c192:=mk ⟨2046,22,[(2,1),(3,1),(11,1),(31,1)],2,0,4009001010002007009⟩ [c94] (by decide +kernel)
def c193:=mk ⟨2047,23,[(23,1),(89,1)],3,1000,9⟩ [c192] (by decide +kernel)
def c194:=mk ⟨2049,22,[(3,1),(683,1)],2,0,2⟩ [c95] (by decide +kernel)
def c195:=mk ⟨2050,22,[(2,1),(5,2),(41,1)],2,0,6001009004010⟩ [] (by decide +kernel)
def c196:=mk ⟨2062,22,[(2,1),(1031,1)],2,0,1⟩ [] (by decide +kernel)
def c197:=mk ⟨2070,22,[(2,1),(3,2),(5,1),(23,1)],2,0,7009004006001010005007002004009⟩ [c17,c39,c56,c96,c127] (by decide +kernel)
def c198:=mk ⟨2078,22,[(2,1),(1039,1)],2,0,1⟩ [] (by decide +kernel)
def c199:=mk ⟨2080,22,[(2,5),(5,1),(13,1)],2,0,9007010005008003006009001004007⟩ [] (by decide +kernel)
def c200:=mk ⟨2088,22,[(2,3),(3,2),(29,1)],2,0,8005009006003007004001005002010⟩ [c1,c5,c11,c18,c30,c40,c50,c57,c80,c98,c128] (by decide +kernel)
def c201:=mk ⟨2089,23,[(2089,1)],3,1000,0⟩ [c200] (by decide +kernel)
def c202:=mk ⟨2107,22,[(7,2),(43,1)],2,0,5010⟩ [] (by decide +kernel)
def c203:=mk ⟨2113,22,[(2113,1)],2,0,0⟩ [] (by decide +kernel)
def c204:=mk ⟨2120,22,[(2,3),(5,1),(53,1)],2,0,10005008003006001004⟩ [] (by decide +kernel)
def c205:=mk ⟨2142,22,[(2,1),(3,2),(7,1),(17,1)],2,0,7010004007010001005008002005008⟩ [c20,c42,c59,c104,c129] (by decide +kernel)
def c206:=mk ⟨2143,23,[(2143,1)],3,1000,0⟩ [c205] (by decide +kernel)
def c207:=mk ⟨2149,22,[(7,1),(307,1)],2,0,5⟩ [] (by decide +kernel)
def c208:=mk ⟨2158,22,[(2,1),(13,1),(83,1)],2,0,8001006⟩ [] (by decide +kernel)
def c209:=mk ⟨2159,23,[(17,1),(127,1)],3,1000,8⟩ [c24,c208] (by decide +kernel)
def c210:=mk ⟨2162,22,[(2,1),(23,1),(47,1)],2,0,10001008⟩ [] (by decide +kernel)
def c211:=mk ⟨2169,22,[(3,2),(241,1)],2,0,5002⟩ [c43,c106] (by decide +kernel)
def c212:=mk ⟨2178,22,[(2,1),(3,2),(11,2)],2,0,7004008001005009002006⟩ [c21,c44,c60,c107,c130] (by decide +kernel)
def c213:=mk ⟨2205,22,[(3,2),(5,1),(7,2)],2,0,10005007008002010004005⟩ [c45,c108] (by decide +kernel)
def c214:=mk ⟨2206,23,[(2,1),(1103,1)],2,0,1⟩ [c132,c213] (by decide +kernel)
def c215:=mk ⟨2291,23,[(29,1),(79,1)],2,0,10⟩ [c1] (by decide +kernel)
def c216:=mk ⟨2351,23,[(2351,1)],2,0,0⟩ [] (by decide +kernel)
def c217:=mk ⟨2355,23,[(3,1),(5,1),(157,1)],2,0,7002004⟩ [c28,c69,c112] (by decide +kernel)
def c218:=mk ⟨2429,23,[(7,1),(347,1)],2,0,5⟩ [] (by decide +kernel)
def c219:=mk ⟨2465,23,[(5,1),(17,1),(29,1)],2,0,4008009⟩ [c74] (by decide +kernel)
def c220:=mk ⟨2494,23,[(2,1),(29,1),(43,1)],2,0,1009011⟩ [c138] (by decide +kernel)
def c221:=mk ⟨2540,23,[(2,2),(5,1),(127,1)],2,0,8003006001004⟩ [c24,c49,c77,c88,c140] (by decide +kernel)
def c222:=mk ⟨2569,23,[(7,1),(367,1)],2,0,5⟩ [] (by decide +kernel)
def c223:=mk ⟨2698,23,[(2,1),(19,1),(71,1)],2,0,10001008⟩ [c145] (by decide +kernel)
def c224:=mk ⟨2730,23,[(2,1),(3,1),(5,1),(7,1),(13,1)],2,0,9010004006007009001007008010002010004005007⟩ [c67,c117,c148] (by decide +kernel)
def c225:=mk ⟨2731,24,[(2731,1)],3,1000,0⟩ [c224] (by decide +kernel)
def c226:=mk ⟨2758,23,[(2,1),(7,1),(197,1)],2,0,7001005⟩ [c149] (by decide +kernel)
def c227:=mk ⟨2759,24,[(31,1),(89,1)],3,1000,10⟩ [c2,c226] (by decide +kernel)
def c228:=mk ⟨2761,23,[(11,1),(251,1)],2,0,7⟩ [] (by decide +kernel)
def c229:=mk ⟨2762,23,[(2,1),(1381,1)],2,0,1⟩ [c150] (by decide +kernel)
def c230:=mk ⟨2774,23,[(2,1),(19,1),(73,1)],2,0,10001008⟩ [c151] (by decide +kernel)
def c231:=mk ⟨2798,23,[(2,1),(1399,1)],2,0,1⟩ [c153] (by decide +kernel)
def c232:=mk ⟨2805,23,[(3,1),(5,1),(11,1),(17,1)],2,0,7009011002004006008⟩ [c119] (by decide +kernel)
def c233:=mk ⟨2836,23,[(2,2),(709,1)],2,0,3001⟩ [c101,c154] (by decide +kernel)
def c234:=mk ⟨2870,23,[(2,1),(5,1),(7,1),(41,1)],2,0,6007001010004005010⟩ [c157] (by decide +kernel)
def c235:=mk ⟨2904,23,[(2,3),(3,1),(11,2)],2,0,8005006010003004008001009002006⟩ [c21,c44,c60,c72,c107,c121,c161] (by decide +kernel)
def c236:=mk ⟨2958,23,[(2,1),(3,1),(17,1),(29,1)],2,0,4010001011002008009⟩ [c74,c122,c163] (by decide +kernel)
def c237:=mk ⟨3066,23,[(2,1),(3,1),(7,1),(73,1)],2,0,10004007001008002005⟩ [c79,c125,c166] (by decide +kernel)
def c238:=mk ⟨3105,23,[(3,3),(5,1),(23,1)],2,0,8010005007002004009⟩ [c17,c56,c127] (by decide +kernel)
def c239:=mk ⟨3132,23,[(2,2),(3,3),(29,1)],2,0,9006003010007004001008005002010⟩ [c1,c5,c11,c18,c30,c50,c57,c80,c111,c128,c168] (by decide +kernel)
def c240:=mk ⟨3133,24,[(13,1),(241,1)],2,0,7⟩ [c43,c239] (by decide +kernel)
def c241:=mk ⟨3191,24,[(3191,1)],2,0,0⟩ [] (by decide +kernel)
def c242:=mk ⟨3267,23,[(3,3),(11,2)],2,0,8005009002006⟩ [c21,c60,c130] (by decide +kernel)
def c243:=mk ⟨3277,24,[(29,1),(113,1)],2,0,10⟩ [c1] (by decide +kernel)
def c244:=mk ⟨3308,24,[(2,2),(827,1)],2,0,3001⟩ [c114,c171] (by decide +kernel)
def c245:=mk ⟨3309,25,[(3,1),(1103,1)],3,1000,2⟩ [c132,c244] (by decide +kernel)
def c246:=mk ⟨3315,24,[(3,1),(5,1),(13,1),(17,1)],2,0,7010011002004007008⟩ [c37,c90,c133] (by decide +kernel)
def c247:=mk ⟨3341,24,[(13,1),(257,1)],2,0,7⟩ [] (by decide +kernel)
def c248:=mk ⟨3365,24,[(5,1),(673,1)],2,0,4⟩ [c91] (by decide +kernel)
def c249:=mk ⟨3390,24,[(2,1),(3,1),(5,1),(113,1)],2,0,9004006001007002004⟩ [c16,c38,c54,c82,c92,c134,c173] (by decide +kernel)
def c250:=mk ⟨3395,24,[(5,1),(7,1),(97,1)],2,0,10004005⟩ [c73,c93] (by decide +kernel)
def c251:=mk ⟨3598,24,[(2,1),(7,1),(257,1)],2,0,7001005⟩ [c176] (by decide +kernel)
def c252:=mk ⟨3615,24,[(3,1),(5,1),(241,1)],2,0,7002004⟩ [c43,c106,c136] (by decide +kernel)
def c253:=mk ⟨3644,24,[(2,2),(911,1)],2,0,3001⟩ [c118,c180] (by decide +kernel)
def c254:=mk ⟨3655,24,[(5,1),(17,1),(43,1)],2,0,4008010⟩ [] (by decide +kernel)
def c255:=mk ⟨3682,24,[(2,1),(7,1),(263,1)],2,0,7001005⟩ [c181] (by decide +kernel)
def c256:=mk ⟨3683,25,[(29,1),(127,1)],3,1000,10⟩ [c1,c24,c255] (by decide +kernel)
def c257:=mk ⟨3740,24,[(2,2),(5,1),(11,1),(17,1)],2,0,8010003006008010001011004006008⟩ [c119,c182] (by decide +kernel)
def c258:=mk ⟨3741,25,[(3,1),(29,1),(43,1)],3,1000,2010011⟩ [c1,c11,c138,c257] (by decide +kernel)
def c259:=mk ⟨3783,24,[(3,1),(13,1),(97,1)],2,0,10002007⟩ [c139] (by decide +kernel)
def c260:=mk ⟨3810,24,[(2,1),(3,1),(5,1),(127,1)],2,0,9004006001007002004⟩ [c24,c49,c61,c88,c110,c140,c183] (by decide +kernel)
def c261:=mk ⟨3842,24,[(2,1),(17,1),(113,1)],2,0,10001008⟩ [c184] (by decide +kernel)
def c262:=mk ⟨3855,24,[(3,1),(5,1),(257,1)],2,0,7002004⟩ [c141] (by decide +kernel)
def c263:=mk ⟨4038,24,[(2,1),(3,1),(673,1)],2,0,4001002⟩ [c91,c144,c188] (by decide +kernel)
def c264:=mk ⟨4047,24,[(3,1),(19,1),(71,1)],2,0,11002008⟩ [c145] (by decide +kernel)
def c265:=mk ⟨4048,24,[(2,4),(11,1),(23,1)],2,0,7005010003008010001006008⟩ [c48,c76,c124,c189] (by decide +kernel)
def c266:=mk ⟨4049,24,[(4049,1)],2,0,0⟩ [] (by decide +kernel)
def c267:=mk ⟨4051,24,[(4051,1)],2,0,0⟩ [] (by decide +kernel)
def c268:=mk ⟨4074,24,[(2,1),(3,1),(7,1),(97,1)],2,0,10004007001008002005⟩ [c93,c146,c190] (by decide +kernel)
def c269:=mk ⟨4094,24,[(2,1),(23,1),(89,1)],2,0,10001008⟩ [c193] (by decide +kernel)
def c270:=mk ⟨4095,24,[(3,2),(5,1),(7,1),(13,1)],2,0,10011005007008010002010004005007⟩ [c67,c148] (by decide +kernel)
def c271:=mk ⟨4097,24,[(17,1),(241,1)],2,0,8⟩ [] (by decide +kernel)
def c272:=mk ⟨4124,24,[(2,2),(1031,1)],2,0,3001⟩ [c196] (by decide +kernel)
def c273:=mk ⟨4160,24,[(2,6),(5,1),(13,1)],2,0,11009007010005008011003006009001004007⟩ [c199] (by decide +kernel)
def c274:=mk ⟨4161,24,[(3,1),(19,1),(73,1)],2,0,11002008⟩ [c151] (by decide +kernel)
def c275:=mk ⟨4178,24,[(2,1),(2089,1)],2,0,1⟩ [c201] (by decide +kernel)
def c276:=mk ⟨4197,24,[(3,1),(1399,1)],2,0,2⟩ [c153] (by decide +kernel)
def c277:=mk ⟨4286,24,[(2,1),(2143,1)],2,0,1⟩ [c206] (by decide +kernel)
def c278:=mk ⟨4298,24,[(2,1),(7,1),(307,1)],2,0,7001005⟩ [c207] (by decide +kernel)
def c279:=mk ⟨4317,24,[(3,1),(1439,1)],2,0,2⟩ [c158] (by decide +kernel)
def c280:=mk ⟨4318,25,[(2,1),(17,1),(127,1)],3,1000,10001008⟩ [c24,c49,c209,c279] (by decide +kernel)
def c281:=mk ⟨4324,24,[(2,2),(23,1),(47,1)],2,0,3010001008010⟩ [c210] (by decide +kernel)
def c282:=mk ⟨4356,24,[(2,2),(3,2),(11,2)],2,0,9006010003007011004008001005009002006⟩ [c21,c44,c60,c72,c107,c130,c161,c212] (by decide +kernel)
def c283:=mk ⟨4357,24,[(4357,1)],2,0,0⟩ [] (by decide +kernel)
def c284:=mk ⟨4365,24,[(3,2),(5,1),(97,1)],2,0,10005007002004⟩ [c73,c162] (by decide +kernel)
def c285:=mk ⟨4369,24,[(17,1),(257,1)],2,0,7⟩ [] (by decide +kernel)
def c286:=mk ⟨4513,25,[(4513,1)],2,0,0⟩ [] (by decide +kernel)
def c287:=mk ⟨4581,24,[(3,2),(509,1)],2,0,5002⟩ [c78,c165] (by decide +kernel)
def c288:=mk ⟨4582,25,[(2,1),(29,1),(79,1)],2,0,12001010⟩ [c1,c5,c215,c287] (by decide +kernel)
def c289:=mk ⟨4599,24,[(3,2),(7,1),(73,1)],2,0,11005008002005⟩ [c79,c166] (by decide +kernel)
def c290:=mk ⟨4641,25,[(3,1),(7,1),(13,1),(17,1)],2,0,8010011002005007008⟩ [c20,c37,c59,c90,c167] (by decide +kernel)
def c291:=mk ⟨4711,25,[(7,1),(673,1)],2,0,5⟩ [c91] (by decide +kernel)
def c292:=mk ⟨4839,25,[(3,1),(1613,1)],2,0,2⟩ [c169] (by decide +kernel)
def c293:=mk ⟨4858,25,[(2,1),(7,1),(347,1)],2,0,7001005⟩ [c97,c218] (by decide +kernel)
def c294:=mk ⟨4859,26,[(43,1),(113,1)],3,1000,11⟩ [c16,c293] (by decide +kernel)
def c295:=mk ⟨4930,25,[(2,1),(5,1),(17,1),(29,1)],2,0,6010011001004008009⟩ [c74,c122,c219] (by decide +kernel)
def c296:=mk ⟨4947,25,[(3,1),(17,1),(97,1)],2,0,11002008⟩ [c170] (by decide +kernel)
def c297:=mk ⟨4988,25,[(2,2),(29,1),(43,1)],2,0,3011001009011⟩ [c138,c220] (by decide +kernel)
def c298:=mk ⟨5061,25,[(3,1),(7,1),(241,1)],2,0,8002005⟩ [c43,c106,c172] (by decide +kernel)
def c299:=mk ⟨5138,25,[(2,1),(7,1),(367,1)],2,0,7001005⟩ [c222] (by decide +kernel)
def c300:=mk ⟨5155,25,[(5,1),(1031,1)],2,0,4⟩ [] (by decide +kernel)
def c301:=mk ⟨5355,25,[(3,2),(5,1),(7,1),(17,1)],2,0,10011005007008011002010004005008⟩ [c20,c59,c83,c129,c175] (by decide +kernel)
def c302:=mk ⟨5396,25,[(2,2),(19,1),(71,1)],2,0,3010001008012⟩ [c145,c223] (by decide +kernel)
def c303:=mk ⟨5397,25,[(3,1),(7,1),(257,1)],2,0,8002005⟩ [c176] (by decide +kernel)
def c304:=mk ⟨5403,25,[(3,1),(1801,1)],2,0,2⟩ [c177] (by decide +kernel)
def c305:=mk ⟨5423,25,[(11,1),(17,1),(29,1)],2,0,7008009⟩ [] (by decide +kernel)
def c306:=mk ⟨5460,25,[(2,2),(3,1),(5,1),(7,1),(13,1)],2,0,11006008009011003009010004012006007009001007008010002010012004005007⟩ [c67,c117,c148,c179,c224] (by decide +kernel)
def c307:=mk ⟨5461,26,[(43,1),(127,1)],3,1000,11⟩ [c24,c306] (by decide +kernel)
def c308:=mk ⟨5462,25,[(2,1),(2731,1)],2,0,1⟩ [c225] (by decide +kernel)
def c309:=mk ⟨5518,25,[(2,1),(31,1),(89,1)],2,0,11001009⟩ [c227] (by decide +kernel)
def c310:=mk ⟨5522,25,[(2,1),(11,1),(251,1)],2,0,9001007⟩ [c228] (by decide +kernel)
def c311:=mk ⟨5524,25,[(2,2),(1381,1)],2,0,3001⟩ [c150,c229] (by decide +kernel)
def c312:=mk ⟨5548,25,[(2,2),(19,1),(73,1)],2,0,3010001008012⟩ [c151,c230] (by decide +kernel)
def c313:=mk ⟨5610,25,[(2,1),(3,1),(5,1),(11,1),(17,1)],2,0,9011004006008010001007009011002011004006008⟩ [c119,c182,c232] (by decide +kernel)
def c314:=mk ⟨5763,25,[(3,1),(17,1),(113,1)],2,0,11002008⟩ [c184] (by decide +kernel)
def c315:=mk ⟨5803,25,[(7,1),(829,1)],2,0,5⟩ [] (by decide +kernel)
def c316:=mk ⟨5955,25,[(3,1),(5,1),(397,1)],2,0,7002004⟩ [c186] (by decide +kernel)
def c317:=mk ⟨6057,25,[(3,2),(673,1)],2,0,5002⟩ [c91,c188] (by decide +kernel)
def c318:=mk ⟨6111,25,[(3,2),(7,1),(97,1)],2,0,11005008002005⟩ [c93,c190] (by decide +kernel)
def c319:=mk ⟨6116,25,[(2,2),(11,1),(139,1)],2,0,10003008001006⟩ [] (by decide +kernel)
def c320:=mk ⟨6119,25,[(29,1),(211,1)],2,0,9⟩ [] (by decide +kernel)
def c321:=mk ⟨6132,25,[(2,2),(3,1),(7,1),(73,1)],2,0,6009003010004007001008002005012⟩ [c79,c125,c166,c191,c237] (by decide +kernel)
def c322:=mk ⟨6138,25,[(2,1),(3,2),(11,1),(31,1)],2,0,7012004009011001005010002007009⟩ [c94,c192] (by decide +kernel)
def c323:=mk ⟨6141,25,[(3,1),(23,1),(89,1)],2,0,11002008⟩ [c193] (by decide +kernel)
def c324:=mk ⟨6143,25,[(6143,1)],2,0,0⟩ [] (by decide +kernel)
def c325:=mk ⟨6188,25,[(2,2),(7,1),(13,1),(17,1)],2,0,9011011003007009009001005007007⟩ [] (by decide +kernel)
def c326:=mk ⟨6210,25,[(2,1),(3,3),(5,1),(23,1)],2,0,10007009004006011001008010005007012002004009⟩ [c17,c39,c56,c96,c127,c197,c238] (by decide +kernel)
def c327:=mk ⟨6223,25,[(7,2),(127,1)],2,0,11005⟩ [] (by decide +kernel)
def c328:=mk ⟨6234,25,[(2,1),(3,1),(1039,1)],2,0,4001002⟩ [c198] (by decide +kernel)
def c329:=mk ⟨6235,26,[(5,1),(29,1),(43,1)],3,1000,4010011⟩ [c1,c138,c328] (by decide +kernel)
def c330:=mk ⟨6266,25,[(2,1),(13,1),(241,1)],2,0,9001007⟩ [] (by decide +kernel)
def c331:=mk ⟨6267,26,[(3,1),(2089,1)],3,1000,2⟩ [c201,c330] (by decide +kernel)
def c332:=mk ⟨6305,25,[(5,1),(13,1),(97,1)],2,0,11004007⟩ [] (by decide +kernel)
def c333:=mk ⟨6321,25,[(3,1),(7,2),(43,1)],2,0,8002010005010⟩ [c202] (by decide +kernel)
def c334:=mk ⟨6339,25,[(3,1),(2113,1)],2,0,2⟩ [c203] (by decide +kernel)
def c335:=mk ⟨6360,25,[(2,3),(3,1),(5,1),(53,1)],2,0,8010005011006008003009004006001007002004011⟩ [c204] (by decide +kernel)
def c336:=mk ⟨6361,26,[(6361,1)],3,1000,0⟩ [c335] (by decide +kernel)
def c337:=mk ⟨6382,25,[(2,1),(3191,1)],2,0,1⟩ [] (by decide +kernel)
def c338:=mk ⟨6403,25,[(19,1),(337,1)],2,0,7⟩ [] (by decide +kernel)
def c339:=mk ⟨6447,25,[(3,1),(7,1),(307,1)],2,0,8002005⟩ [c207] (by decide +kernel)
def c340:=mk ⟨6452,25,[(2,2),(1613,1)],2,0,3001⟩ [] (by decide +kernel)
def c341:=mk ⟨6476,25,[(2,2),(1619,1)],2,0,3001⟩ [] (by decide +kernel)
def c342:=mk ⟨6477,26,[(3,1),(17,1),(127,1)],3,1000,11002008⟩ [c24,c61,c209,c341] (by decide +kernel)
def c343:=mk ⟨6486,25,[(2,1),(3,1),(23,1),(47,1)],2,0,4010001011002008010⟩ [c210] (by decide +kernel)
def c344:=mk ⟨6534,25,[(2,1),(3,3),(11,2)],2,0,10007011004008001008005009002006⟩ [c21,c44,c60,c107,c130,c212,c242] (by decide +kernel)
def c345:=mk ⟨6553,25,[(6553,1)],2,0,0⟩ [] (by decide +kernel)
def c346:=mk ⟨6554,26,[(2,1),(29,1),(113,1)],3,1000,12001010⟩ [c1,c5,c243,c345] (by decide +kernel)
def c347:=mk ⟨6611,26,[(11,1),(601,1)],2,0,7⟩ [] (by decide +kernel)
def c348:=mk ⟨6618,26,[(2,1),(3,1),(1103,1)],2,0,4001002⟩ [c132,c214,c245] (by decide +kernel)
def c349:=mk ⟨6873,26,[(3,1),(29,1),(79,1)],2,0,2010013⟩ [c1,c10,c215] (by decide +kernel)
def c350:=mk ⟨7175,26,[(5,2),(7,1),(41,1)],2,0,9010004005010⟩ [c157] (by decide +kernel)
def c351:=mk ⟨7288,26,[(2,3),(911,1)],2,0,5003001⟩ [c118,c180,c253] (by decide +kernel)
def c352:=mk ⟨7310,26,[(2,1),(5,1),(17,1),(43,1)],2,0,6010001012004008010⟩ [c254] (by decide +kernel)
def c353:=mk ⟨7366,26,[(2,1),(29,1),(127,1)],2,0,12001010⟩ [c1,c5,c256] (by decide +kernel)
def c354:=mk ⟨7395,26,[(3,1),(5,1),(17,1),(29,1)],2,0,7011002013004008009⟩ [c74,c163,c219] (by decide +kernel)
def c355:=mk ⟨7480,26,[(2,3),(5,1),(11,1),(17,1)],2,0,10005008010012003006008010001011012004007008⟩ [c119,c182,c257] (by decide +kernel)
def c356:=mk ⟨7482,26,[(2,1),(3,1),(29,1),(43,1)],2,0,4011013001002009011⟩ [c138,c220,c258] (by decide +kernel)
def c357:=mk ⟨7684,26,[(2,2),(17,1),(113,1)],2,0,12003010001008⟩ [c184,c261] (by decide +kernel)
def c358:=mk ⟨7707,26,[(3,1),(7,1),(367,1)],2,0,8002005⟩ [c222] (by decide +kernel)
def c359:=mk ⟨7735,26,[(5,1),(7,1),(13,1),(17,1)],2,0,10012012004005007008⟩ [] (by decide +kernel)
def c360:=mk ⟨7781,26,[(31,1),(251,1)],2,0,10⟩ [c2] (by decide +kernel)
def c361:=mk ⟨8065,26,[(5,1),(1613,1)],2,0,4⟩ [] (by decide +kernel)
def c362:=mk ⟨8094,26,[(2,1),(3,1),(19,1),(71,1)],2,0,4010001011002008012⟩ [c145,c223,c264] (by decide +kernel)
def c363:=mk ⟨8096,26,[(2,5),(11,1),(23,1)],2,0,9007012005010003008010001006008⟩ [c48,c76,c124,c189,c265] (by decide +kernel)
def c364:=mk ⟨8098,26,[(2,1),(4049,1)],2,0,1⟩ [c266] (by decide +kernel)
def c365:=mk ⟨8102,26,[(2,1),(4051,1)],2,0,1⟩ [c267] (by decide +kernel)
def c366:=mk ⟨8190,26,[(2,1),(3,2),(5,1),(7,1),(13,1)],2,0,12007009010012004012006007009001010011005007008010002010012004005007⟩ [c67,c117,c148,c224,c270] (by decide +kernel)
def c367:=mk ⟨8191,27,[(8191,1)],3,1000,0⟩ [c366] (by decide +kernel)
def c368:=mk ⟨8193,26,[(3,1),(2731,1)],2,0,2⟩ [c225] (by decide +kernel)
def c369:=mk ⟨8245,26,[(5,1),(17,1),(97,1)],2,0,12004008⟩ [] (by decide +kernel)
def c370:=mk ⟨8248,26,[(2,3),(1031,1)],2,0,5003001⟩ [c196,c272] (by decide +kernel)
def c371:=mk ⟨8283,26,[(3,1),(11,1),(251,1)],2,0,10002007⟩ [c228] (by decide +kernel)
def c372:=mk ⟨8320,26,[(2,7),(5,1),(13,1)],2,0,11009012007010005008011003006009001012004007⟩ [c199,c273] (by decide +kernel)
def c373:=mk ⟨8321,27,[(53,1),(157,1)],3,1000,12⟩ [c4,c372] (by decide +kernel)
def c374:=mk ⟨8322,26,[(2,1),(3,1),(19,1),(73,1)],2,0,4010001011002008012⟩ [c151,c230,c274] (by decide +kernel)
def c375:=mk ⟨8394,26,[(2,1),(3,1),(1399,1)],2,0,4001002⟩ [c153,c231,c276] (by decide +kernel)
def c376:=mk ⟨8415,26,[(3,2),(5,1),(11,1),(17,1)],2,0,10005007009011002011012004006008⟩ [c119,c232] (by decide +kernel)
def c377:=mk ⟨8435,26,[(5,1),(7,1),(241,1)],2,0,10004005⟩ [] (by decide +kernel)
def c378:=mk ⟨8525,26,[(5,2),(11,1),(31,1)],2,0,8011004006009⟩ [] (by decide +kernel)
def c379:=mk ⟨8596,26,[(2,2),(7,1),(307,1)],2,0,9003007001005⟩ [c207,c278] (by decide +kernel)
def c380:=mk ⟨8636,26,[(2,2),(17,1),(127,1)],2,0,12003010001008⟩ [c209,c280] (by decide +kernel)
def c381:=mk ⟨8648,26,[(2,3),(23,1),(47,1)],2,0,5012003010001008010⟩ [c210,c281] (by decide +kernel)
def c382:=mk ⟨8712,26,[(2,3),(3,2),(11,2)],2,0,11008012005009006010003007011004008001005009002006⟩ [c21,c44,c60,c72,c107,c121,c130,c161,c212,c235,c282] (by decide +kernel)
def c383:=mk ⟨8714,26,[(2,1),(4357,1)],2,0,1⟩ [c283] (by decide +kernel)
def c384:=mk ⟨8995,27,[(5,1),(7,1),(257,1)],2,0,10004005⟩ [c141,c176] (by decide +kernel)
def c385:=mk ⟨9198,26,[(2,1),(3,2),(7,1),(73,1)],2,0,7010004007001011005008002005012⟩ [c79,c125,c166,c237,c289] (by decide +kernel)
def c386:=mk ⟨9315,26,[(3,4),(5,1),(23,1)],2,0,11008010005007012002004009⟩ [c17,c56,c127,c238] (by decide +kernel)
def c387:=mk ⟨9399,27,[(3,1),(13,1),(241,1)],2,0,10002007⟩ [c43,c106,c240] (by decide +kernel)
def c388:=mk ⟨9605,27,[(5,1),(17,1),(113,1)],2,0,13004008⟩ [c184] (by decide +kernel)
def c389:=mk ⟨9709,27,[(7,1),(19,1),(73,1)],2,0,5008012⟩ [c79,c151] (by decide +kernel)
def c390:=mk ⟨9718,27,[(2,1),(43,1),(113,1)],2,0,13001011⟩ [c294] (by decide +kernel)
def c391:=mk ⟨9801,26,[(3,4),(11,2)],2,0,11008012005009002006⟩ [c21,c60,c130,c242] (by decide +kernel)
def c392:=mk ⟨9831,27,[(3,1),(29,1),(113,1)],2,0,13002010⟩ [c1,c11,c243] (by decide +kernel)
def c393:=mk ⟨9860,27,[(2,2),(5,1),(17,1),(29,1)],2,0,8012003006010011001013004008009⟩ [c74,c122,c185,c219,c295] (by decide +kernel)
def c394:=mk ⟨9945,27,[(3,2),(5,1),(13,1),(17,1)],2,0,10005007010011002012013004007008⟩ [c37,c90,c133,c187,c246] (by decide +kernel)
def c395:=mk ⟨10023,27,[(3,1),(13,1),(257,1)],2,0,10002007⟩ [c247] (by decide +kernel)
def c396:=mk ⟨10095,27,[(3,1),(5,1),(673,1)],2,0,7002004⟩ [c91,c188,c248] (by decide +kernel)
def c397:=mk ⟨10185,27,[(3,1),(5,1),(7,1),(97,1)],2,0,7008002010004005013⟩ [c73,c93,c162,c190,c250] (by decide +kernel)
def c398:=mk ⟨10310,27,[(2,1),(5,1),(1031,1)],2,0,6001004⟩ [c196,c300] (by decide +kernel)
def c399:=mk ⟨10763,27,[(47,1),(229,1)],2,0,11⟩ [] (by decide +kernel)
def c400:=mk ⟨10792,27,[(2,3),(19,1),(71,1)],2,0,5012003010001008012⟩ [c145,c223,c302] (by decide +kernel)
def c401:=mk ⟨10794,27,[(2,1),(3,1),(7,1),(257,1)],2,0,10004007001008002005⟩ [c176,c251,c303] (by decide +kernel)
def c402:=mk ⟨10795,28,[(5,1),(17,1),(127,1)],3,1000,13004008⟩ [c24,c88,c209,c401] (by decide +kernel)
def c403:=mk ⟨10845,27,[(3,2),(5,1),(241,1)],2,0,10005007002004⟩ [c43,c106,c136,c211,c252] (by decide +kernel)
def c404:=mk ⟨10846,27,[(2,1),(11,1),(17,1),(29,1)],2,0,9010011001007008009⟩ [c305] (by decide +kernel)
def c405:=mk ⟨10922,27,[(2,1),(43,1),(127,1)],2,0,13001011⟩ [c307] (by decide +kernel)
def c406:=mk ⟨10924,27,[(2,2),(2731,1)],2,0,3001⟩ [c225,c308] (by decide +kernel)
def c407:=mk ⟨10965,27,[(3,1),(5,1),(17,1),(43,1)],2,0,7011002012004008010⟩ [c254] (by decide +kernel)
def c408:=mk ⟨11023,27,[(73,1),(151,1)],2,0,12⟩ [] (by decide +kernel)
def c409:=mk ⟨11048,27,[(2,3),(1381,1)],2,0,5003001⟩ [c150,c229,c311] (by decide +kernel)
def c410:=mk ⟨11049,28,[(3,1),(29,1),(127,1)],3,1000,13002010⟩ [c1,c11,c24,c61,c256,c409] (by decide +kernel)
def c411:=mk ⟨11119,27,[(11119,1)],2,0,0⟩ [] (by decide +kernel)
def c412:=mk ⟨11220,27,[(2,2),(3,1),(5,1),(11,1),(17,1)],2,0,11006008010012003009011013004006008010001007009011002011012004006008⟩ [c119,c182,c232,c257,c313] (by decide +kernel)
def c413:=mk ⟨11349,27,[(3,2),(13,1),(97,1)],2,0,5010002007013⟩ [c139,c259] (by decide +kernel)
def c414:=mk ⟨11441,27,[(17,1),(673,1)],2,0,8⟩ [] (by decide +kernel)
def c415:=mk ⟨11526,27,[(2,1),(3,1),(17,1),(113,1)],2,0,13004010001011002008⟩ [c184,c261,c314] (by decide +kernel)
def c416:=mk ⟨11543,27,[(7,1),(17,1),(97,1)],2,0,5008013⟩ [] (by decide +kernel)
def c417:=mk ⟨11565,27,[(3,2),(5,1),(257,1)],2,0,10005007002004⟩ [c141,c262] (by decide +kernel)
def c418:=mk ⟨11606,27,[(2,1),(7,1),(829,1)],2,0,7001005⟩ [c315] (by decide +kernel)
def c419:=mk ⟨11959,27,[(11959,1)],2,0,0⟩ [] (by decide +kernel)
def c420:=mk ⟨12147,27,[(3,1),(4049,1)],2,0,2⟩ [c266] (by decide +kernel)
def c421:=mk ⟨12153,27,[(3,1),(4051,1)],2,0,2⟩ [c267] (by decide +kernel)
def c422:=mk ⟨12232,27,[(2,3),(11,1),(139,1)],2,0,12005010003008001006⟩ [c319] (by decide +kernel)
def c423:=mk ⟨12238,27,[(2,1),(29,1),(211,1)],2,0,11001009⟩ [c320] (by decide +kernel)
def c424:=mk ⟨12286,27,[(2,1),(6143,1)],2,0,1⟩ [c324] (by decide +kernel)
def c425:=mk ⟨12291,27,[(3,1),(17,1),(241,1)],2,0,11002008⟩ [c271] (by decide +kernel)
def c426:=mk ⟨12325,27,[(5,2),(17,1),(29,1)],2,0,9012004008009⟩ [] (by decide +kernel)
def c427:=mk ⟨12365,27,[(5,1),(2473,1)],2,0,4⟩ [] (by decide +kernel)
def c428:=mk ⟨12470,27,[(2,1),(5,1),(29,1),(43,1)],2,0,6011012001004009010⟩ [c329] (by decide +kernel)
def c429:=mk ⟨12481,27,[(7,1),(1783,1)],2,0,5⟩ [] (by decide +kernel)
def c430:=mk ⟨12483,27,[(3,2),(19,1),(73,1)],2,0,5011002008012⟩ [c151,c274] (by decide +kernel)
def c431:=mk ⟨12532,27,[(2,2),(13,1),(241,1)],2,0,11003009001007⟩ [c330] (by decide +kernel)
def c432:=mk ⟨12534,27,[(2,1),(3,1),(2089,1)],2,0,4001002⟩ [c201,c275,c331] (by decide +kernel)
def c433:=mk ⟨12591,27,[(3,2),(1399,1)],2,0,5002⟩ [c153,c276] (by decide +kernel)
def c434:=mk ⟨12610,27,[(2,1),(5,1),(13,1),(97,1)],2,0,6009001011004007012⟩ [c332] (by decide +kernel)
def c435:=mk ⟨12722,27,[(2,1),(6361,1)],2,0,1⟩ [c336] (by decide +kernel)
def c436:=mk ⟨12894,27,[(2,1),(3,1),(7,1),(307,1)],2,0,10004007001008002005⟩ [c207,c278,c339] (by decide +kernel)
def c437:=mk ⟨12904,27,[(2,3),(1613,1)],2,0,5003001⟩ [c340] (by decide +kernel)
def c438:=mk ⟨12954,27,[(2,1),(3,1),(17,1),(127,1)],2,0,13004010001011002008⟩ [c209,c280,c342] (by decide +kernel)
def c439:=mk ⟨12972,27,[(2,2),(3,1),(23,1),(47,1)],2,0,6012003004010012001011002008010⟩ [c210,c281,c343] (by decide +kernel)
def c440:=mk ⟨13068,27,[(2,2),(3,3),(11,2)],2,0,12009006010003010007011004008001008012005009002006⟩ [c21,c44,c60,c72,c107,c130,c161,c212,c242,c282,c344] (by decide +kernel)
def c441:=mk ⟨13107,27,[(3,1),(17,1),(257,1)],2,0,10002007⟩ [c285] (by decide +kernel)
def c442:=mk ⟨13108,27,[(2,2),(29,1),(113,1)],2,0,3011001009013⟩ [c346] (by decide +kernel)
def c443:=mk ⟨13655,28,[(5,1),(2731,1)],2,0,4⟩ [c225] (by decide +kernel)
def c444:=mk ⟨13746,28,[(2,1),(3,1),(29,1),(79,1)],2,0,4012001013002010013⟩ [c1,c5,c10,c11,c215,c288,c349] (by decide +kernel)
def c445:=mk ⟨13747,29,[(59,1),(233,1)],3,1000,13⟩ [c6,c444] (by decide +kernel)
def c446:=mk ⟨13797,27,[(3,3),(7,1),(73,1)],2,0,8011005008002005012⟩ [c79,c166,c289] (by decide +kernel)
def c447:=mk ⟨13923,28,[(3,2),(7,1),(13,1),(17,1)],2,0,11013005008010011002013005007008⟩ [c20,c37,c59,c90,c129,c167,c187,c290] (by decide +kernel)
def c448:=mk ⟨14133,28,[(3,1),(7,1),(673,1)],2,0,8002005⟩ [c91,c188,c291] (by decide +kernel)
def c449:=mk ⟨14350,28,[(2,1),(5,2),(7,1),(41,1)],2,0,11012006007012001009010004005010⟩ [c157,c195,c234,c350] (by decide +kernel)
def c450:=mk ⟨14351,29,[(113,1),(127,1)],3,1000,14⟩ [c16,c24,c449] (by decide +kernel)
def c451:=mk ⟨14576,28,[(2,4),(911,1)],2,0,7005003001⟩ [c118,c180,c253,c351] (by decide +kernel)
def c452:=mk ⟨14577,29,[(3,1),(43,1),(113,1)],3,1000,2011014⟩ [c16,c54,c294,c451] (by decide +kernel)
def c453:=mk ⟨14620,28,[(2,2),(5,1),(17,1),(43,1)],2,0,8012003006010012001012004008010⟩ [c254,c352] (by decide +kernel)
def c454:=mk ⟨14732,28,[(2,2),(29,1),(127,1)],2,0,13003012001010⟩ [c1,c5,c24,c256,c353] (by decide +kernel)
def c455:=mk ⟨14790,28,[(2,1),(3,1),(5,1),(17,1),(29,1)],2,0,9013004006010011001007011012002013004008009⟩ [c74,c122,c163,c219,c236,c295,c354] (by decide +kernel)
def c456:=mk ⟨14841,28,[(3,2),(17,1),(97,1)],2,0,5011002008013⟩ [c170,c296] (by decide +kernel)
def c457:=mk ⟨15001,28,[(7,1),(2143,1)],2,0,5⟩ [c206] (by decide +kernel)
def c458:=mk ⟨15183,28,[(3,2),(7,1),(241,1)],2,0,11005008002005⟩ [c43,c106,c172,c211,c298] (by decide +kernel)
def c459:=mk ⟨15414,28,[(2,1),(3,1),(7,1),(367,1)],2,0,10004007001008002005⟩ [c222,c299,c358] (by decide +kernel)
def c460:=mk ⟨15665,28,[(5,1),(13,1),(241,1)],2,0,12004007⟩ [] (by decide +kernel)
def c461:=mk ⟨15709,28,[(23,1),(683,1)],2,0,9⟩ [] (by decide +kernel)
def c462:=mk ⟨15841,28,[(7,1),(31,1),(73,1)],2,0,5010012⟩ [c2] (by decide +kernel)
def c463:=mk ⟨16130,28,[(2,1),(5,1),(1613,1)],2,0,6001004⟩ [c361] (by decide +kernel)
def c464:=mk ⟨16188,28,[(2,2),(3,1),(19,1),(71,1)],2,0,6012003013004010001011002008012⟩ [c145,c223,c264,c302,c362] (by decide +kernel)
def c465:=mk ⟨16191,28,[(3,2),(7,1),(257,1)],2,0,11005008002005⟩ [c176,c303] (by decide +kernel)
def c466:=mk ⟨16192,28,[(2,6),(11,1),(23,1)],2,0,11009007012005010012003008010001006009⟩ [c48,c76,c124,c189,c265,c363] (by decide +kernel)
def c467:=mk ⟨16204,28,[(2,2),(4051,1)],2,0,3001⟩ [c267,c365] (by decide +kernel)
def c468:=mk ⟨16269,28,[(3,1),(11,1),(17,1),(29,1)],2,0,10011012002007008009⟩ [c305] (by decide +kernel)
def c469:=mk ⟨16382,28,[(2,1),(8191,1)],2,0,1⟩ [c367] (by decide +kernel)
def c470:=mk ⟨16383,29,[(3,1),(43,1),(127,1)],3,1000,2011014⟩ [c24,c61,c307,c469] (by decide +kernel)
def c471:=mk ⟨16385,28,[(5,1),(29,1),(113,1)],2,0,4009013⟩ [] (by decide +kernel)
def c472:=mk ⟨16386,28,[(2,1),(3,1),(2731,1)],2,0,4001002⟩ [c225,c308,c368] (by decide +kernel)
def c473:=mk ⟨16642,28,[(2,1),(53,1),(157,1)],2,0,13001011⟩ [c373] (by decide +kernel)
def c474:=mk ⟨16644,28,[(2,2),(3,1),(19,1),(73,1)],2,0,6012003013004010001011002008012⟩ [c151,c230,c274,c312,c374] (by decide +kernel)
def c475:=mk ⟨16705,28,[(5,1),(13,1),(257,1)],2,0,11004007⟩ [] (by decide +kernel)
def c476:=mk ⟨16830,28,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,0,12007009011013004013006008010001010012005007009011002011012004006008⟩ [c119,c182,c232,c313,c376] (by decide +kernel)
def c477:=mk ⟨17192,28,[(2,3),(7,1),(307,1)],2,0,11005009003007001005⟩ [c207,c278,c379] (by decide +kernel)
def c478:=mk ⟨17409,28,[(3,1),(7,1),(829,1)],2,0,8002005⟩ [c315] (by decide +kernel)
def c479:=mk ⟨17990,28,[(2,1),(5,1),(7,1),(257,1)],2,0,11006007001009004005⟩ [] (by decide +kernel)
def c480:=mk ⟨17995,28,[(5,1),(59,1),(61,1)],2,0,4011011⟩ [] (by decide +kernel)
def c481:=mk ⟨18221,28,[(7,1),(19,1),(137,1)],2,0,13005008⟩ [] (by decide +kernel)
def c482:=mk ⟨18348,28,[(2,2),(3,1),(11,1),(139,1)],2,0,13006010003011004008001009002006⟩ [c319] (by decide +kernel)
def c483:=mk ⟨18357,28,[(3,1),(29,1),(211,1)],2,0,12002009⟩ [c320] (by decide +kernel)
def c484:=mk ⟨18394,28,[(2,1),(17,1),(541,1)],2,0,9001007⟩ [] (by decide +kernel)
def c485:=mk ⟨18396,28,[(2,2),(3,2),(7,1),(73,1)],2,0,9012006009003013007010004007001011005008002005012⟩ [c79,c125,c166,c191,c237,c289,c321,c385] (by decide +kernel)
def c486:=mk ⟨18414,28,[(2,1),(3,3),(11,1),(31,1)],2,0,10007012004009011001008013005010012002007009⟩ [c94,c192,c322] (by decide +kernel)
def c487:=mk ⟨18415,29,[(5,1),(29,1),(127,1)],3,1000,4010014⟩ [c1,c24,c256,c486] (by decide +kernel)
def c488:=mk ⟨18564,28,[(2,2),(3,1),(7,1),(13,1),(17,1)],2,0,12006009011011003010012012004007009009001008010010002012013005007007⟩ [c325] (by decide +kernel)
def c489:=mk ⟨18610,28,[(2,1),(5,1),(1861,1)],2,0,6001004⟩ [] (by decide +kernel)
def c490:=mk ⟨18630,28,[(2,1),(3,4),(5,1),(23,1)],2,0,10012007009004006011001011013008010005007012002014004009⟩ [c17,c39,c56,c96,c127,c197,c238,c326,c386] (by decide +kernel)
def c491:=mk ⟨18631,29,[(31,1),(601,1)],3,1000,10⟩ [c2,c490] (by decide +kernel)
def c492:=mk ⟨18669,28,[(3,1),(7,2),(127,1)],2,0,8002011005013⟩ [c327] (by decide +kernel)
def c493:=mk ⟨18704,28,[(2,4),(7,1),(167,1)],2,0,12007010005009003007001005⟩ [] (by decide +kernel)
def c494:=mk ⟨18705,29,[(3,1),(5,1),(29,1),(43,1)],3,1000,7013014002004010011⟩ [c1,c11,c138,c258,c329,c493] (by decide +kernel)
def c495:=mk ⟨18798,28,[(2,1),(3,1),(13,1),(241,1)],2,0,12004009001010002007⟩ [c330] (by decide +kernel)
def c496:=mk ⟨18844,28,[(2,2),(7,1),(673,1)],2,0,9003007001005⟩ [] (by decide +kernel)
def c497:=mk ⟨18915,28,[(3,1),(5,1),(13,1),(97,1)],2,0,7010002011004007012⟩ [c332] (by decide +kernel)
def c498:=mk ⟨18963,28,[(3,2),(7,2),(43,1)],2,0,11005008013002010005010⟩ [c202,c333] (by decide +kernel)
def c499:=mk ⟨19209,28,[(3,1),(19,1),(337,1)],2,0,10002007⟩ [c338] (by decide +kernel)
def c500:=mk ⟨19210,29,[(2,1),(5,1),(17,1),(113,1)],3,1000,6010001013004008013⟩ [c184,c261,c388,c499] (by decide +kernel)
def c501:=mk ⟨19341,28,[(3,2),(7,1),(307,1)],2,0,11005008002005⟩ [c207,c339] (by decide +kernel)
def c502:=mk ⟨19417,28,[(19417,1)],2,0,0⟩ [] (by decide +kernel)
def c503:=mk ⟨19418,29,[(2,1),(7,1),(19,1),(73,1)],3,1000,7010001014005008012⟩ [c79,c125,c151,c230,c389,c502] (by decide +kernel)
def c504:=mk ⟨19427,28,[(19427,1)],2,0,0⟩ [] (by decide +kernel)
def c505:=mk ⟨19435,28,[(5,1),(13,2),(23,1)],2,0,11012004006008⟩ [] (by decide +kernel)
def c506:=mk ⟨19436,29,[(2,2),(43,1),(113,1)],3,1000,3013001011013⟩ [c294,c390,c505] (by decide +kernel)
def c507:=mk ⟨19458,28,[(2,1),(3,2),(23,1),(47,1)],2,0,7013004010012001005011002008010⟩ [c210,c343] (by decide +kernel)
def c508:=mk ⟨19523,28,[(7,1),(2789,1)],2,0,5⟩ [] (by decide +kernel)
def c509:=mk ⟨19561,28,[(31,1),(631,1)],2,0,9⟩ [] (by decide +kernel)
def c510:=mk ⟨19602,28,[(2,1),(3,4),(11,2)],2,0,10007011004008001011008012005009002014006⟩ [c21,c44,c60,c107,c130,c212,c242,c344,c391] (by decide +kernel)
def c511:=mk ⟨19661,28,[(19661,1)],2,0,0⟩ [] (by decide +kernel)
def c512:=mk ⟨19662,29,[(2,1),(3,1),(29,1),(113,1)],3,1000,4012001013002010014⟩ [c1,c5,c11,c16,c243,c346,c392,c511] (by decide +kernel)
def c513:=mk ⟨19811,29,[(11,1),(1801,1)],2,0,7⟩ [] (by decide +kernel)
def c514:=mk ⟨19833,29,[(3,1),(11,1),(601,1)],2,0,10002007⟩ [c347] (by decide +kernel)
def c515:=mk ⟨20263,29,[(23,1),(881,1)],2,0,9⟩ [] (by decide +kernel)
def c516:=mk ⟨20485,29,[(5,1),(17,1),(241,1)],2,0,13004008⟩ [c271] (by decide +kernel)
def c517:=mk ⟨20620,29,[(2,2),(5,1),(1031,1)],2,0,8003006001004⟩ [c196,c272,c300,c398] (by decide +kernel)
def c518:=mk ⟨21199,29,[(17,1),(29,1),(43,1)],2,0,8009011⟩ [] (by decide +kernel)
def c519:=mk ⟨21437,29,[(13,1),(17,1),(97,1)],2,0,7008013⟩ [] (by decide +kernel)
def c520:=mk ⟨21526,29,[(2,1),(47,1),(229,1)],2,0,13001011⟩ [c399] (by decide +kernel)
def c521:=mk ⟨21590,29,[(2,1),(5,1),(17,1),(127,1)],2,0,6010001013004008013⟩ [c209,c280,c402] (by decide +kernel)
def c522:=mk ⟨21692,29,[(2,2),(11,1),(17,1),(29,1)],2,0,11012013003009010011001007008009⟩ [c305,c404] (by decide +kernel)
def c523:=mk ⟨21844,29,[(2,2),(43,1),(127,1)],2,0,3013001011013⟩ [c307,c405] (by decide +kernel)
def c524:=mk ⟨21845,29,[(5,1),(17,1),(257,1)],2,0,12004008⟩ [c285] (by decide +kernel)
def c525:=mk ⟨21930,29,[(2,1),(3,1),(5,1),(17,1),(43,1)],2,0,9013004006010012001007011013002012004008010⟩ [c254,c352,c407] (by decide +kernel)
def c526:=mk ⟨21931,29,[(7,1),(13,1),(241,1)],2,0,13005007⟩ [] (by decide +kernel)
def c527:=mk ⟨22098,29,[(2,1),(3,1),(29,1),(127,1)],2,0,4012001013002010014⟩ [c1,c5,c11,c24,c256,c353,c410] (by decide +kernel)
def c528:=mk ⟨22440,29,[(2,3),(3,1),(5,1),(11,1),(17,1)],2,0,13008010012014005011013006008010012003009011013004013006008010001007010011002011012004007008⟩ [c119,c182,c232,c257,c313,c355,c412] (by decide +kernel)
def c529:=mk ⟨23121,29,[(3,2),(7,1),(367,1)],2,0,11005008002005⟩ [c222,c358] (by decide +kernel)
def c530:=mk ⟨23205,29,[(3,1),(5,1),(7,1),(13,1),(17,1)],2,0,13007008010011002010012012004012013005007008⟩ [c359] (by decide +kernel)
def c531:=mk ⟨23209,29,[(23209,1)],2,0,0⟩ [] (by decide +kernel)
def c532:=mk ⟨23212,29,[(2,2),(7,1),(829,1)],2,0,9003007001005⟩ [c315,c418] (by decide +kernel)
def c533:=mk ⟨23311,29,[(23311,1)],2,0,0⟩ [] (by decide +kernel)
def c534:=mk ⟨23343,29,[(3,1),(31,1),(251,1)],2,0,13002010⟩ [c2,c13,c360] (by decide +kernel)
def c535:=mk ⟨23377,29,[(97,1),(241,1)],2,0,13⟩ [] (by decide +kernel)
def c536:=mk ⟨23387,29,[(7,1),(13,1),(257,1)],2,0,12005007⟩ [] (by decide +kernel)
def c537:=mk ⟨23485,29,[(5,1),(7,1),(11,1),(61,1)],2,0,10011004012005007011⟩ [] (by decide +kernel)
def c538:=mk ⟨23555,29,[(5,1),(7,1),(673,1)],2,0,10004005⟩ [] (by decide +kernel)
def c539:=mk ⟨23918,29,[(2,1),(11959,1)],2,0,1⟩ [c419] (by decide +kernel)
def c540:=mk ⟨24195,29,[(3,1),(5,1),(1613,1)],2,0,7002004⟩ [c361] (by decide +kernel)
def c541:=mk ⟨24294,29,[(2,1),(3,1),(4049,1)],2,0,4001002⟩ [c266,c364,c420] (by decide +kernel)
def c542:=mk ⟨24295,30,[(5,1),(43,1),(113,1)],3,1000,4011014⟩ [c16,c294,c541] (by decide +kernel)
def c543:=mk ⟨24306,29,[(2,1),(3,1),(4051,1)],2,0,4001002⟩ [c267,c365,c421] (by decide +kernel)
def c544:=mk ⟨24464,29,[(2,4),(11,1),(139,1)],2,0,7012005010003008001006013⟩ [c319,c422] (by decide +kernel)
def c545:=mk ⟨24572,29,[(2,2),(6143,1)],2,0,3001⟩ [c324,c424] (by decide +kernel)
def c546:=mk ⟨24573,30,[(3,1),(8191,1)],3,1000,2⟩ [c367,c545] (by decide +kernel)
def c547:=mk ⟨24650,29,[(2,1),(5,2),(17,1),(29,1)],2,0,11006010011001009012013004008009⟩ [c426] (by decide +kernel)
def c548:=mk ⟨24730,29,[(2,1),(5,1),(2473,1)],2,0,6001004⟩ [c427] (by decide +kernel)
def c549:=mk ⟨24735,29,[(3,1),(5,1),(17,1),(97,1)],2,0,7011002012004008012⟩ [c369] (by decide +kernel)
def c550:=mk ⟨24929,29,[(97,1),(257,1)],2,0,12⟩ [] (by decide +kernel)
def c551:=mk ⟨24940,29,[(2,2),(5,1),(29,1),(43,1)],2,0,8013003006011012001013004009010⟩ [c329,c428] (by decide +kernel)
def c552:=mk ⟨24962,29,[(2,1),(7,1),(1783,1)],2,0,7001005⟩ [c429] (by decide +kernel)
def c553:=mk ⟨24963,30,[(3,1),(53,1),(157,1)],3,1000,2012015⟩ [c4,c28,c373,c552] (by decide +kernel)
def c554:=mk ⟨24966,29,[(2,1),(3,2),(19,1),(73,1)],2,0,7013004010014001005011002008012⟩ [c151,c230,c274,c374,c430] (by decide +kernel)
def c555:=mk ⟨25182,29,[(2,1),(3,2),(1399,1)],2,0,7004001005002⟩ [c153,c231,c276,c375,c433] (by decide +kernel)
def c556:=mk ⟨25245,29,[(3,3),(5,1),(11,1),(17,1)],2,0,13008010012014005007009011002011012004006008⟩ [c119,c232,c376] (by decide +kernel)
def c557:=mk ⟨25305,29,[(3,1),(5,1),(7,1),(241,1)],2,0,13007008002010004005⟩ [c377] (by decide +kernel)
def c558:=mk ⟨25575,29,[(3,1),(5,2),(11,1),(31,1)],2,0,11007009012002008011014004006009⟩ [c378] (by decide +kernel)
def c559:=mk ⟨25788,29,[(2,2),(3,1),(7,1),(307,1)],2,0,12006009003010004007001008002005⟩ [c207,c278,c339,c379,c436] (by decide +kernel)
def c560:=mk ⟨25808,29,[(2,4),(1613,1)],2,0,7005003001⟩ [c340,c437] (by decide +kernel)
def c561:=mk ⟨25944,29,[(2,3),(3,1),(23,1),(47,1)],2,0,8005006012003013004010012001011013002008010⟩ [c210,c281,c343,c381,c439] (by decide +kernel)
def c562:=mk ⟨26136,29,[(2,3),(3,3),(11,2)],2,0,11008012005012009013006010003010007011004008001008012005009002014006⟩ [c21,c44,c60,c72,c107,c121,c130,c161,c212,c235,c242,c282,c344,c382,c440] (by decide +kernel)
def c563:=mk ⟨26173,29,[(7,1),(3739,1)],2,0,5⟩ [] (by decide +kernel)
def c564:=mk ⟨26985,30,[(3,1),(5,1),(7,1),(257,1)],2,0,13007008002010004005⟩ [c141,c176,c262,c303,c384] (by decide +kernel)
def c565:=mk ⟨27305,30,[(5,1),(43,1),(127,1)],2,0,4011014⟩ [c24,c307] (by decide +kernel)
def c566:=mk ⟨27311,30,[(31,1),(881,1)],2,0,10⟩ [c2] (by decide +kernel)
def c567:=mk ⟨27494,30,[(2,1),(59,1),(233,1)],2,0,14001012⟩ [c6,c19,c445] (by decide +kernel)
def c568:=mk ⟨27594,29,[(2,1),(3,3),(7,1),(73,1)],2,0,10013007010004007014001008011005008002005012⟩ [c79,c125,c166,c237,c289,c385,c446] (by decide +kernel)
def c569:=mk ⟨28197,30,[(3,2),(13,1),(241,1)],2,0,13005010002007⟩ [c43,c106,c211,c240,c387] (by decide +kernel)
def c570:=mk ⟨28679,30,[(7,1),(17,1),(241,1)],2,0,14005008⟩ [c20,c271] (by decide +kernel)
def c571:=mk ⟨28702,30,[(2,1),(113,1),(127,1)],2,0,1014014⟩ [c16,c24,c450] (by decide +kernel)
def c572:=mk ⟨28815,30,[(3,1),(5,1),(17,1),(113,1)],2,0,7011002013004008013⟩ [c184,c314,c388] (by decide +kernel)
def c573:=mk ⟨29127,30,[(3,1),(7,1),(19,1),(73,1)],2,0,8011002014005008012⟩ [c79,c151,c166,c274,c389] (by decide +kernel)
def c574:=mk ⟨29154,30,[(2,1),(3,1),(43,1),(113,1)],2,0,4013001014002011013⟩ [c294,c390,c452] (by decide +kernel)
def c575:=mk ⟨30069,30,[(3,2),(13,1),(257,1)],2,0,13005010002007⟩ [c247,c395] (by decide +kernel)
def c576:=mk ⟨30285,30,[(3,2),(5,1),(673,1)],2,0,10005007002004⟩ [c91,c188,c248,c317,c396] (by decide +kernel)
def c577:=mk ⟨30555,30,[(3,2),(5,1),(7,1),(97,1)],2,0,10011005013007008002010004005013⟩ [c73,c93,c162,c190,c250,c284,c318,c397] (by decide +kernel)
def c578:=mk ⟨30583,30,[(7,1),(17,1),(257,1)],2,0,13005008⟩ [c285] (by decide +kernel)
def c579:=mk ⟨32260,30,[(2,2),(5,1),(1613,1)],2,0,8003006001004⟩ [c340,c361,c463] (by decide +kernel)
def c580:=mk ⟨32376,30,[(2,3),(3,1),(19,1),(71,1)],2,0,8014005006012003013004010014001011002008012⟩ [c145,c223,c264,c302,c362,c400,c464] (by decide +kernel)
def c581:=mk ⟨32377,31,[(32377,1)],3,1000,0⟩ [c580] (by decide +kernel)
def c582:=mk ⟨32384,30,[(2,7),(11,1),(23,1)],2,0,13011009014007012005010012003008011001006009⟩ [c48,c76,c124,c189,c265,c363,c466] (by decide +kernel)
def c583:=mk ⟨32385,31,[(3,1),(5,1),(17,1),(127,1)],3,1000,7011002013004008014⟩ [c24,c61,c88,c183,c209,c342,c402,c582] (by decide +kernel)
def c584:=mk ⟨32538,30,[(2,1),(3,1),(11,1),(17,1),(29,1)],2,0,12013014004009010011001010011012002007008009⟩ [c305,c404,c468] (by decide +kernel)
def c585:=mk ⟨32764,30,[(2,2),(8191,1)],2,0,3001⟩ [c367,c469] (by decide +kernel)
def c586:=mk ⟨32766,30,[(2,1),(3,1),(43,1),(127,1)],2,0,4013001014002011013⟩ [c307,c405,c470] (by decide +kernel)
def c587:=mk ⟨32767,30,[(7,1),(31,1),(151,1)],2,0,5009014⟩ [] (by decide +kernel)
def c588:=mk ⟨32770,30,[(2,1),(5,1),(29,1),(113,1)],2,0,6011001014004009013⟩ [c346,c471] (by decide +kernel)
def c589:=mk ⟨33284,30,[(2,2),(53,1),(157,1)],2,0,3013001011014⟩ [c373,c473] (by decide +kernel)
def c590:=mk ⟨33660,30,[(2,2),(3,2),(5,1),(11,1),(17,1)],2,0,14009011013006008010012003012007009011013004013014006008010001010012014005014007009011002011012004006008⟩ [c119,c182,c232,c257,c313,c376,c412,c476] (by decide +kernel)
def c591:=mk ⟨34323,30,[(3,1),(17,1),(673,1)],2,0,11002008⟩ [c414] (by decide +kernel)
def c592:=mk ⟨34629,30,[(3,1),(7,1),(17,1),(97,1)],2,0,8011002013005008013⟩ [c416] (by decide +kernel)
def c593:=mk ⟨34818,30,[(2,1),(3,1),(7,1),(829,1)],2,0,10004007001008002005⟩ [c315,c418,c478] (by decide +kernel)
def c594:=mk ⟨35333,30,[(89,1),(397,1)],2,0,12⟩ [] (by decide +kernel)
def c595:=mk ⟨35877,30,[(3,1),(11959,1)],2,0,2⟩ [c419] (by decide +kernel)
def c596:=mk ⟨35980,30,[(2,2),(5,1),(7,1),(257,1)],2,0,13008009003011006007001009004005⟩ [c479] (by decide +kernel)
def c597:=mk ⟨35990,30,[(2,1),(5,1),(59,1),(61,1)],2,0,6013013001004011011⟩ [c480] (by decide +kernel)
def c598:=mk ⟨36442,30,[(2,1),(7,1),(19,1),(137,1)],2,0,7010001013005008013⟩ [c481] (by decide +kernel)
def c599:=mk ⟨36443,30,[(11,1),(3313,1)],2,0,6⟩ [] (by decide +kernel)
def c600:=mk ⟨36696,30,[(2,3),(3,1),(11,1),(139,1)],2,0,8012005013006010003011004008001009002006013⟩ [c319,c422,c482] (by decide +kernel)
def c601:=mk ⟨36714,30,[(2,1),(3,1),(29,1),(211,1)],2,0,14004011001012002009⟩ [c320,c423,c483] (by decide +kernel)
def c602:=mk ⟨36788,30,[(2,2),(17,1),(541,1)],2,0,11003009001008⟩ [c484] (by decide +kernel)
def c603:=mk ⟨36830,30,[(2,1),(5,1),(29,1),(127,1)],2,0,6011001014004009013⟩ [c487] (by decide +kernel)
def c604:=mk ⟨36873,30,[(3,2),(17,1),(241,1)],2,0,14005011002008⟩ [c271,c425] (by decide +kernel)
def c605:=mk ⟨37262,30,[(2,1),(31,1),(601,1)],2,0,11001009⟩ [c491] (by decide +kernel)
def c606:=mk ⟨37410,30,[(2,1),(3,1),(5,1),(29,1),(43,1)],2,0,9014004006011012001007012013002013004009010⟩ [c329,c428,c494] (by decide +kernel)
def c607:=mk ⟨37449,30,[(3,3),(19,1),(73,1)],2,0,8014005011002008012⟩ [c151,c274,c430] (by decide +kernel)
def c608:=mk ⟨37596,30,[(2,2),(3,1),(13,1),(241,1)],2,0,14006011003012004009001010002007⟩ [c330,c431,c495] (by decide +kernel)
def c609:=mk ⟨37773,30,[(3,3),(1399,1)],2,0,8005002⟩ [c153,c276,c433] (by decide +kernel)
def c610:=mk ⟨37830,30,[(2,1),(3,1),(5,1),(13,1),(97,1)],2,0,9012004013006009014001007010002011004007012⟩ [c332,c434,c497] (by decide +kernel)
def c611:=mk ⟨37933,30,[(7,1),(5419,1)],2,0,5⟩ [] (by decide +kernel)
def c612:=mk ⟨38227,30,[(7,1),(43,1),(127,1)],2,0,5010013⟩ [] (by decide +kernel)
def c613:=mk ⟨38335,30,[(5,1),(11,1),(17,1),(41,1)],2,0,11012004014006007010⟩ [] (by decide +kernel)
def c614:=mk ⟨38420,30,[(2,2),(5,1),(17,1),(113,1)],2,0,8011003014006009001012004007012⟩ [c500] (by decide +kernel)
def c615:=mk ⟨38682,30,[(2,1),(3,2),(7,1),(307,1)],2,0,13007010004007001011005008002005⟩ [c207,c278,c339,c436,c501] (by decide +kernel)
def c616:=mk ⟨38836,30,[(2,2),(7,1),(19,1),(73,1)],2,0,9012003007010013001013005008011⟩ [c503] (by decide +kernel)
def c617:=mk ⟨38854,30,[(2,1),(19427,1)],2,0,1⟩ [c504] (by decide +kernel)
def c618:=mk ⟨38916,30,[(2,2),(3,2),(23,1),(47,1)],2,0,9006012014003007013004010012001005011013002008010⟩ [c210,c281,c343,c439,c507] (by decide +kernel)
def c619:=mk ⟨39046,30,[(2,1),(7,1),(2789,1)],2,0,7001005⟩ [c508] (by decide +kernel)
def c620:=mk ⟨39204,30,[(2,2),(3,4),(11,2)],2,0,12009013006010003013010014007011004008001011008012005009002014006⟩ [c21,c44,c60,c72,c107,c130,c161,c212,c242,c282,c344,c391,c440,c510] (by decide +kernel)
def c621:=mk ⟨39321,30,[(3,2),(17,1),(257,1)],2,0,13005010002007⟩ [c285,c441] (by decide +kernel)
def c622:=mk ⟨40955,31,[(5,1),(8191,1)],2,0,4⟩ [c367] (by decide +kernel)
def c623:=mk ⟨40965,31,[(3,1),(5,1),(2731,1)],2,0,7002004⟩ [c225,c368,c443] (by decide +kernel)
def c624:=mk ⟨41240,31,[(2,3),(5,1),(1031,1)],2,0,10005008003006001004⟩ [c196,c272,c300,c370,c398,c517] (by decide +kernel)
def c625:=mk ⟨41241,32,[(3,1),(59,1),(233,1)],3,1000,16002013⟩ [c6,c31,c445,c624] (by decide +kernel)
def c626:=mk ⟨41391,30,[(3,4),(7,1),(73,1)],2,0,11014008011005008002005012⟩ [c79,c166,c289,c446] (by decide +kernel)
def c627:=mk ⟨41605,31,[(5,1),(53,1),(157,1)],2,0,4011014⟩ [c373] (by decide +kernel)
def c628:=mk ⟨42398,31,[(2,1),(17,1),(29,1),(43,1)],2,0,10011013001008009011⟩ [c518] (by decide +kernel)
def c629:=mk ⟨42399,31,[(3,2),(7,1),(673,1)],2,0,11005008002005⟩ [c91,c188,c291,c317,c448] (by decide +kernel)
def c630:=mk ⟨42833,31,[(7,1),(29,1),(211,1)],2,0,15005009⟩ [c320] (by decide +kernel)
def c631:=mk ⟨43052,31,[(2,2),(47,1),(229,1)],2,0,15003013001011⟩ [c399,c520] (by decide +kernel)
def c632:=mk ⟨43053,32,[(3,1),(113,1),(127,1)],3,1000,2014014⟩ [c16,c24,c54,c61,c450,c631] (by decide +kernel)
def c633:=mk ⟨43180,31,[(2,2),(5,1),(17,1),(127,1)],2,0,8012003015006010001013004008013⟩ [c209,c280,c380,c402,c521] (by decide +kernel)
def c634:=mk ⟨44135,31,[(5,1),(7,1),(13,1),(97,1)],2,0,10012004013005007013⟩ [c332] (by decide +kernel)
def c635:=mk ⟨44561,31,[(11,1),(4051,1)],2,0,7⟩ [] (by decide +kernel)
def c636:=mk ⟨45655,31,[(5,1),(23,1),(397,1)],2,0,13004009⟩ [] (by decide +kernel)
def c637:=mk ⟨46063,31,[(73,1),(631,1)],2,0,12⟩ [] (by decide +kernel)
def c638:=mk ⟨46219,31,[(46219,1)],2,0,0⟩ [] (by decide +kernel)
def c639:=mk ⟨46242,31,[(2,1),(3,2),(7,1),(367,1)],2,0,13007010004007001011005008002005⟩ [c222,c299,c358,c459,c529] (by decide +kernel)
def c640:=mk ⟨46418,31,[(2,1),(23209,1)],2,0,1⟩ [c531] (by decide +kernel)
def c641:=mk ⟨46424,31,[(2,3),(7,1),(829,1)],2,0,11005009003007001005⟩ [c315,c418,c532] (by decide +kernel)
def c642:=mk ⟨46970,31,[(2,1),(5,1),(7,1),(11,1),(61,1)],2,0,12013006014007009013001010011004012005007011⟩ [c537] (by decide +kernel)
def c643:=mk ⟨46995,31,[(3,1),(5,1),(13,1),(241,1)],2,0,15007010002012004007⟩ [c460] (by decide +kernel)
def c644:=mk ⟨47127,31,[(3,1),(23,1),(683,1)],2,0,12002009⟩ [c461] (by decide +kernel)
def c645:=mk ⟨48390,31,[(2,1),(3,1),(5,1),(1613,1)],2,0,9004006001007002004⟩ [c361,c463,c540] (by decide +kernel)
def c646:=mk ⟨48590,31,[(2,1),(5,1),(43,1),(113,1)],2,0,6012001015004010013⟩ [c542] (by decide +kernel)
def c647:=mk ⟨48599,31,[(23,1),(2113,1)],2,0,9⟩ [] (by decide +kernel)
def c648:=mk ⟨49146,31,[(2,1),(3,1),(8191,1)],2,0,4001002⟩ [c367,c469,c546] (by decide +kernel)
def c649:=mk ⟨49155,31,[(3,1),(5,1),(29,1),(113,1)],2,0,7012002014004009013⟩ [c471] (by decide +kernel)
def c650:=mk ⟨49460,31,[(2,2),(5,1),(2473,1)],2,0,8003006001004⟩ [c427,c548] (by decide +kernel)
def c651:=mk ⟨49926,31,[(2,1),(3,1),(53,1),(157,1)],2,0,4013001014002011014⟩ [c373,c473,c553] (by decide +kernel)
def c652:=mk ⟨49932,31,[(2,2),(3,2),(19,1),(73,1)],2,0,9006012003007013004010014001014005011015002008012⟩ [c151,c230,c274,c312,c374,c430,c474,c554] (by decide +kernel)
def c653:=mk ⟨50115,31,[(3,1),(5,1),(13,1),(257,1)],2,0,14007010002011004007⟩ [c475] (by decide +kernel)
def c654:=mk ⟨50490,31,[(2,1),(3,3),(5,1),(11,1),(17,1)],2,0,10012014007009011013004013014006008010001013008010012014005014007009011002011012004015006008⟩ [c119,c182,c232,c313,c376,c476,c556] (by decide +kernel)
def c655:=mk ⟨50873,31,[(50873,1)],2,0,0⟩ [] (by decide +kernel)
def c656:=mk ⟨51576,31,[(2,3),(3,1),(7,1),(307,1)],2,0,14008011005012006009003010004007001008002005⟩ [c207,c278,c339,c379,c436,c477,c559] (by decide +kernel)
def c657:=mk ⟨52346,31,[(2,1),(7,1),(3739,1)],2,0,7001005⟩ [c563] (by decide +kernel)
def c658:=mk ⟨52997,31,[(7,1),(67,1),(113,1)],2,0,5011013⟩ [] (by decide +kernel)
def c659:=mk ⟨53261,31,[(13,1),(17,1),(241,1)],2,0,15007007⟩ [] (by decide +kernel)
def c660:=mk ⟨53816,31,[(2,3),(7,1),(31,2)],2,0,11005009013003007011001015005009⟩ [] (by decide +kernel)
def c661:=mk ⟨53970,31,[(2,1),(3,1),(5,1),(7,1),(257,1)],2,0,14009010004011006007001012007008002009004005⟩ [c479] (by decide +kernel)
def c662:=mk ⟨54610,31,[(2,1),(5,1),(43,1),(127,1)],2,0,6012001015004010013⟩ [] (by decide +kernel)
def c663:=mk ⟨54620,31,[(2,2),(5,1),(2731,1)],2,0,8003006001004⟩ [] (by decide +kernel)
def c664:=mk ⟨54622,31,[(2,1),(31,1),(881,1)],2,0,11001009⟩ [] (by decide +kernel)
def c665:=mk ⟨55182,31,[(2,1),(3,1),(17,1),(541,1)],2,0,12004009001010002007⟩ [c484] (by decide +kernel)
def c666:=mk ⟨55188,31,[(2,2),(3,3),(7,1),(73,1)],2,0,12009012006009003010013007010004007014001014008011005008015002005012⟩ [c79,c125,c166,c191,c237,c289,c321,c385,c446,c485,c568] (by decide +kernel)
def c667:=mk ⟨55244,31,[(2,2),(7,1),(1973,1)],2,0,9003007001005⟩ [] (by decide +kernel)
def c668:=mk ⟨55245,32,[(3,1),(5,1),(29,1),(127,1)],3,1000,7013002014004010014⟩ [c1,c11,c24,c61,c256,c410,c487,c667] (by decide +kernel)
def c669:=mk ⟨55702,31,[(2,1),(27851,1)],2,0,1⟩ [] (by decide +kernel)
def c670:=mk ⟨55708,31,[(2,2),(19,1),(733,1)],2,0,11003009001007⟩ [] (by decide +kernel)
def c671:=mk ⟨55709,32,[(17,1),(29,1),(113,1)],3,1000,8010014⟩ [c1,c16,c670] (by decide +kernel)
def c672:=mk ⟨55830,31,[(2,1),(3,1),(5,1),(1861,1)],2,0,9004006001007002004⟩ [c489] (by decide +kernel)
def c673:=mk ⟨55831,32,[(31,1),(1801,1)],3,1000,10⟩ [c2,c672] (by decide +kernel)
def c674:=mk ⟨55892,31,[(2,2),(89,1),(157,1)],2,0,3014001012013⟩ [] (by decide +kernel)
def c675:=mk ⟨55893,32,[(3,1),(31,1),(601,1)],3,1000,13002010⟩ [c2,c13,c491,c674] (by decide +kernel)
def c676:=mk ⟨56007,31,[(3,2),(7,2),(127,1)],2,0,11005014008002011005013⟩ [c327,c492] (by decide +kernel)
def c677:=mk ⟨56089,31,[(11,1),(5099,1)],2,0,6⟩ [] (by decide +kernel)
def c678:=mk ⟨56394,31,[(2,1),(3,2),(13,1),(241,1)],2,0,15007012004009001013005010002007⟩ [c330,c495] (by decide +kernel)
def c679:=mk ⟨56532,31,[(2,2),(3,1),(7,1),(673,1)],2,0,12006009003010004007001008002005⟩ [c496] (by decide +kernel)
def c680:=mk ⟨56745,31,[(3,2),(5,1),(13,1),(97,1)],2,0,10013005014007010002011004007012⟩ [c332,c497] (by decide +kernel)
def c681:=mk ⟨56797,31,[(13,1),(17,1),(257,1)],2,0,14007007⟩ [] (by decide +kernel)
def c682:=mk ⟨56893,31,[(56893,1)],2,0,0⟩ [] (by decide +kernel)
def c683:=mk ⟨57205,31,[(5,1),(17,1),(673,1)],2,0,12004007⟩ [] (by decide +kernel)
def c684:=mk ⟨57226,31,[(2,1),(13,1),(31,1),(71,1)],2,0,8011013001006009011⟩ [] (by decide +kernel)
def c685:=mk ⟨57358,31,[(2,1),(7,1),(17,1),(241,1)],2,0,15007009001013005007⟩ [] (by decide +kernel)
def c686:=mk ⟨57403,31,[(137,1),(419,1)],2,0,13⟩ [] (by decide +kernel)
def c687:=mk ⟨57404,32,[(2,2),(113,1),(127,1)],3,1000,3015001014014⟩ [c16,c24,c49,c450,c571,c686] (by decide +kernel)
def c688:=mk ⟨57630,31,[(2,1),(3,1),(5,1),(17,1),(113,1)],2,0,9012004014006009014001007010002012004007012⟩ [c500] (by decide +kernel)
def c689:=mk ⟨57715,31,[(5,1),(7,1),(17,1),(97,1)],2,0,9012004013005007012⟩ [] (by decide +kernel)
def c690:=mk ⟨58023,31,[(3,3),(7,1),(307,1)],2,0,14008011005008002005⟩ [c207,c339,c501] (by decide +kernel)
def c691:=mk ⟨58253,31,[(13,1),(4481,1)],2,0,6⟩ [] (by decide +kernel)
def c692:=mk ⟨58254,32,[(2,1),(3,1),(7,1),(19,1),(73,1)],3,1000,10013004007010014001008011015002014005008012⟩ [c79,c125,c151,c166,c230,c237,c274,c374,c389,c503,c573,c691] (by decide +kernel)
def c693:=mk ⟨58281,31,[(3,1),(19427,1)],2,0,2⟩ [c504] (by decide +kernel)
def c694:=mk ⟨59002,31,[(2,1),(29501,1)],2,0,1⟩ [] (by decide +kernel)
def c695:=mk ⟨59433,32,[(3,1),(11,1),(1801,1)],2,0,10002007⟩ [c513] (by decide +kernel)
def c696:=mk ⟨61455,32,[(3,1),(5,1),(17,1),(241,1)],2,0,7011002013004008015⟩ [c271,c425,c516] (by decide +kernel)
def c697:=mk ⟨61625,32,[(5,3),(17,1),(29,1)],2,0,14009013014004008010⟩ [c1,c23,c426] (by decide +kernel)
def c698:=mk ⟨61937,32,[(241,1),(257,1)],2,0,15⟩ [] (by decide +kernel)
def c699:=mk ⟨62611,32,[(17,1),(29,1),(127,1)],2,0,8010014⟩ [c1,c24] (by decide +kernel)
def c700:=mk ⟨63457,32,[(23,1),(31,1),(89,1)],2,0,9010013⟩ [c2] (by decide +kernel)
def c701:=mk ⟨63597,32,[(3,1),(17,1),(29,1),(43,1)],2,0,11012014002008009011⟩ [c518] (by decide +kernel)
def c702:=mk ⟨64311,32,[(3,1),(13,1),(17,1),(97,1)],2,0,10011002015007008013⟩ [c519] (by decide +kernel)
def c703:=mk ⟨64754,32,[(2,1),(32377,1)],2,0,1⟩ [c581] (by decide +kernel)
def c704:=mk ⟨64770,32,[(2,1),(3,1),(5,1),(17,1),(127,1)],2,0,9013004015006010015001007011002013004008013⟩ [c209,c280,c342,c402,c438,c521,c583] (by decide +kernel)
def c705:=mk ⟨65076,32,[(2,2),(3,1),(11,1),(17,1),(29,1)],2,0,14015006011012013003012013014004009010011001010011012002015007008009⟩ [c305,c404,c468,c522,c584] (by decide +kernel)
def c706:=mk ⟨65077,33,[(59,1),(1103,1)],3,1000,12⟩ [c6,c705] (by decide +kernel)
def c707:=mk ⟨65281,32,[(97,1),(673,1)],2,0,13⟩ [] (by decide +kernel)
def c708:=mk ⟨65535,32,[(3,1),(5,1),(17,1),(257,1)],2,0,15007011002012004008⟩ [c285,c441,c524] (by decide +kernel)
def c709:=mk ⟨65540,32,[(2,2),(5,1),(29,1),(113,1)],2,0,8013003006011015001014004009013⟩ [c346,c442,c471,c588] (by decide +kernel)
def c710:=mk ⟨65793,32,[(3,1),(7,1),(13,1),(241,1)],2,0,8010002013005007015⟩ [c526] (by decide +kernel)
def c711:=mk ⟨65987,32,[(19,1),(23,1),(151,1)],2,0,8009014⟩ [] (by decide +kernel)
def c712:=mk ⟨67320,32,[(2,3),(3,2),(5,1),(11,1),(17,1)],2,0,11013008010012014005014009011013015006015008010012003012014007009011013004013014006008010001010013014005014015007010011002011012004015007008⟩ [c119,c182,c232,c257,c313,c355,c376,c412,c476,c528,c590] (by decide +kernel)
def c713:=mk ⟨69363,32,[(3,3),(7,1),(367,1)],2,0,14008011005008002005⟩ [c222,c358,c529] (by decide +kernel)
def c714:=mk ⟨69431,32,[(69431,1)],2,0,0⟩ [] (by decide +kernel)
def c715:=mk ⟨69615,32,[(3,2),(5,1),(7,1),(13,1),(17,1)],2,0,10011013014005013015015007008010011002010012012004012013005015007008⟩ [c359,c530] (by decide +kernel)
def c716:=mk ⟨69636,32,[(2,2),(3,1),(7,1),(829,1)],2,0,12006009003010004007001008002005⟩ [c315,c418,c478,c532,c593] (by decide +kernel)
def c717:=mk ⟨70131,32,[(3,1),(97,1),(241,1)],2,0,2013015⟩ [c535] (by decide +kernel)
def c718:=mk ⟨70161,32,[(3,1),(7,1),(13,1),(257,1)],2,0,8010002012005007015⟩ [c536] (by decide +kernel)
def c719:=mk ⟨70455,32,[(3,1),(5,1),(7,1),(11,1),(61,1)],2,0,13014007015008010014002010011004012005007011⟩ [c537] (by decide +kernel)
def c720:=mk ⟨70665,32,[(3,1),(5,1),(7,1),(673,1)],2,0,13007008002010004005⟩ [c538] (by decide +kernel)
def c721:=mk ⟨71754,32,[(2,1),(3,1),(11959,1)],2,0,4001002⟩ [c419,c539,c595] (by decide +kernel)
def c722:=mk ⟨71755,33,[(5,1),(113,1),(127,1)],3,1000,4014014⟩ [c16,c24,c450,c721] (by decide +kernel)
def c723:=mk ⟨72371,32,[(13,1),(19,1),(293,1)],2,0,15007008⟩ [] (by decide +kernel)
def c724:=mk ⟨72884,32,[(2,2),(7,1),(19,1),(137,1)],2,0,9012003015007010001013005008013⟩ [c481,c598] (by decide +kernel)
def c725:=mk ⟨72885,33,[(3,1),(5,1),(43,1),(113,1)],3,1000,7014002016004011014⟩ [c16,c36,c294,c452,c542,c724] (by decide +kernel)
def c726:=mk ⟨72886,32,[(2,1),(11,1),(3313,1)],2,0,8001006⟩ [c599] (by decide +kernel)
def c727:=mk ⟨73392,32,[(2,4),(3,1),(11,1),(139,1)],2,0,10014007015008012005013006010003011004008001009002006013⟩ [c319,c422,c482,c544,c600] (by decide +kernel)
def c728:=mk ⟨73393,33,[(23,1),(3191,1)],3,1000,9⟩ [c727] (by decide +kernel)
def c729:=mk ⟨73576,32,[(2,3),(17,1),(541,1)],2,0,13005011003010001008⟩ [c484,c602] (by decide +kernel)
def c730:=mk ⟨73660,32,[(2,2),(5,1),(29,1),(127,1)],2,0,8013003006011015001014004009013⟩ [c487,c603] (by decide +kernel)
def c731:=mk ⟨74205,32,[(3,2),(5,1),(17,1),(97,1)],2,0,10014005015007011002012004008012⟩ [c369,c549] (by decide +kernel)
def c732:=mk ⟨74524,32,[(2,2),(31,1),(601,1)],2,0,13003011001009⟩ [c491,c605] (by decide +kernel)
def c733:=mk ⟨74787,32,[(3,1),(97,1),(257,1)],2,0,2012015⟩ [c550] (by decide +kernel)
def c734:=mk ⟨74898,32,[(2,1),(3,3),(19,1),(73,1)],2,0,10007013004010014001008014005011015002008012⟩ [c151,c230,c274,c374,c430,c554,c607] (by decide +kernel)
def c735:=mk ⟨75546,32,[(2,1),(3,3),(1399,1)],2,0,10007004001008005002⟩ [c153,c231,c276,c375,c433,c555,c609] (by decide +kernel)
def c736:=mk ⟨75915,32,[(3,2),(5,1),(7,1),(241,1)],2,0,10011005013007008002010004005015⟩ [c377,c557] (by decide +kernel)
def c737:=mk ⟨77161,32,[(7,1),(73,1),(151,1)],2,0,5011014⟩ [] (by decide +kernel)
def c738:=mk ⟨77364,32,[(2,2),(3,2),(7,1),(307,1)],2,0,15009012006009003013007010004007001011005008002005⟩ [c207,c278,c339,c379,c436,c501,c559,c615] (by decide +kernel)
def c739:=mk ⟨77708,32,[(2,2),(19427,1)],2,0,3001⟩ [c504,c617] (by decide +kernel)
def c740:=mk ⟨77832,32,[(2,3),(3,2),(23,1),(47,1)],2,0,11008014005009015006012014003007013004010012001014005011013002008010⟩ [c210,c281,c343,c381,c439,c507,c561,c618] (by decide +kernel)
def c741:=mk ⟨77833,33,[(7,1),(11119,1)],3,1000,5⟩ [c411,c740] (by decide +kernel)
def c742:=mk ⟨78408,32,[(2,3),(3,4),(11,2)],2,0,14011015008012005012009013006010003013010014007011004016008001011008012005009002014006⟩ [c21,c44,c60,c72,c107,c121,c130,c161,c212,c235,c242,c282,c344,c382,c391,c440,c510,c562,c620] (by decide +kernel)
def c743:=mk ⟨78409,33,[(89,1),(881,1)],3,1000,13⟩ [c742] (by decide +kernel)
def c744:=mk ⟨78519,32,[(3,1),(7,1),(3739,1)],2,0,8002005⟩ [c563] (by decide +kernel)
def c745:=mk ⟨78545,32,[(5,1),(23,1),(683,1)],2,0,13004008⟩ [] (by decide +kernel)
def c746:=mk ⟨80955,33,[(3,2),(5,1),(7,1),(257,1)],2,0,10011005013007008002010004005016⟩ [c141,c176,c262,c303,c384,c417,c465,c564] (by decide +kernel)
def c747:=mk ⟨81915,33,[(3,1),(5,1),(43,1),(127,1)],2,0,7014002016004011014⟩ [c24,c36,c307,c470,c565] (by decide +kernel)
def c748:=mk ⟨82482,33,[(2,1),(3,1),(59,1),(233,1)],2,0,4014001015002012016⟩ [c6,c19,c31,c41,c445,c567,c625] (by decide +kernel)
def c749:=mk ⟨82603,33,[(17,1),(43,1),(113,1)],2,0,8011013⟩ [] (by decide +kernel)
def c750:=mk ⟨82782,32,[(2,1),(3,4),(7,1),(73,1)],2,0,13010013007010004007014001011014008011005008015002005012⟩ [c79,c125,c166,c237,c289,c385,c446,c568,c626] (by decide +kernel)
def c751:=mk ⟨85489,33,[(53,1),(1613,1)],2,0,11⟩ [] (by decide +kernel)
def c752:=mk ⟨85591,33,[(11,1),(31,1),(251,1)],2,0,7010015⟩ [c2] (by decide +kernel)
def c753:=mk ⟨85666,33,[(2,1),(7,1),(29,1),(211,1)],2,0,7011001015005009015⟩ [c320,c423,c630] (by decide +kernel)
def c754:=mk ⟨86037,33,[(3,1),(7,1),(17,1),(241,1)],2,0,8011002014005008016⟩ [c20,c43,c271,c425,c570] (by decide +kernel)
def c755:=mk ⟨86106,33,[(2,1),(3,1),(113,1),(127,1)],2,0,4016016001002014014⟩ [c16,c24,c38,c49,c450,c571,c632] (by decide +kernel)
def c756:=mk ⟨87211,33,[(87211,1)],2,0,0⟩ [] (by decide +kernel)
def c757:=mk ⟨87381,33,[(3,2),(7,1),(19,1),(73,1)],2,0,11014005008011015002014005008012⟩ [c79,c151,c166,c274,c289,c389,c430,c573] (by decide +kernel)
def c758:=mk ⟨89975,33,[(5,2),(59,1),(61,1)],2,0,9016004011011⟩ [c480] (by decide +kernel)
def c759:=mk ⟨91749,33,[(3,1),(7,1),(17,1),(257,1)],2,0,8011002013005008016⟩ [c285,c441,c578] (by decide +kernel)
def c760:=mk ⟨92438,33,[(2,1),(46219,1)],2,0,1⟩ [c638] (by decide +kernel)
def c761:=mk ⟨92836,33,[(2,2),(23209,1)],2,0,3001⟩ [c531,c640] (by decide +kernel)
def c762:=mk ⟨92837,34,[(17,1),(43,1),(127,1)],3,1000,8011014⟩ [c24,c209,c307,c761] (by decide +kernel)
def c763:=mk ⟨92848,33,[(2,4),(7,1),(829,1)],2,0,13007011005009003007001005⟩ [c315,c418,c532,c641] (by decide +kernel)
def c764:=mk ⟨95281,33,[(151,1),(631,1)],2,0,14⟩ [] (by decide +kernel)
def c765:=mk ⟨97135,33,[(5,1),(19427,1)],2,0,4⟩ [c504] (by decide +kernel)
def c766:=mk ⟨97180,33,[(2,2),(5,1),(43,1),(113,1)],2,0,8014003006012015001015004010013⟩ [c506,c542,c646] (by decide +kernel)
def c767:=mk ⟨97615,33,[(5,1),(7,1),(2789,1)],2,0,10004005⟩ [c508] (by decide +kernel)
def c768:=mk ⟨98310,33,[(2,1),(3,1),(5,1),(29,1),(113,1)],2,0,9014004016006011015001007012002014004009013⟩ [c346,c471,c512,c588,c649] (by decide +kernel)
def c769:=mk ⟨98920,33,[(2,3),(5,1),(2473,1)],2,0,10005008003006001004⟩ [c427,c548,c650] (by decide +kernel)
def c770:=mk ⟨98921,34,[(31,1),(3191,1)],3,1000,10⟩ [c2,c769] (by decide +kernel)
def c771:=mk ⟨100980,33,[(2,2),(3,3),(5,1),(11,1),(17,1)],2,0,12014009011013015006015008010012003015010012014016007009011013004013014006008010001013015008010012014005014015007009011002011012004015006008⟩ [c119,c182,c232,c257,c313,c376,c412,c476,c556,c590,c654] (by decide +kernel)
def c772:=mk ⟨101746,33,[(2,1),(50873,1)],2,0,1⟩ [c655] (by decide +kernel)
def c773:=mk ⟨102969,33,[(3,2),(17,1),(673,1)],2,0,14005011002008⟩ [c414,c591] (by decide +kernel)
def c774:=mk ⟨103887,33,[(3,2),(7,1),(17,1),(97,1)],2,0,11014005008011016002013005008013⟩ [c416,c592] (by decide +kernel)
def c775:=mk ⟨104692,33,[(2,2),(7,1),(3739,1)],2,0,9003007001005⟩ [c563,c657] (by decide +kernel)
def c776:=mk ⟨105683,33,[(105683,1)],2,0,0⟩ [] (by decide +kernel)
def c777:=mk ⟨105994,33,[(2,1),(7,1),(67,1),(113,1)],2,0,7013015001005011013⟩ [c658] (by decide +kernel)
def c778:=mk ⟨105995,34,[(5,1),(17,1),(29,1),(43,1)],3,1000,13014016004008010011⟩ [c1,c36,c329,c518,c777] (by decide +kernel)
def c779:=mk ⟨105999,33,[(3,1),(89,1),(397,1)],2,0,15002012⟩ [c594] (by decide +kernel)
def c780:=mk ⟨107185,33,[(5,1),(13,1),(17,1),(97,1)],2,0,11012004015007008012⟩ [] (by decide +kernel)
def c781:=mk ⟨107632,33,[(2,4),(7,1),(31,2)],2,0,13007011015005009013003007011001015005009⟩ [c660] (by decide +kernel)
def c782:=mk ⟨107940,33,[(2,2),(3,1),(5,1),(7,1),(257,1)],2,0,11012006013008009003014009010004011006007001012007008002009004005015⟩ [c479,c596,c661] (by decide +kernel)
def c783:=mk ⟨108557,33,[(108557,1)],2,0,0⟩ [] (by decide +kernel)
def c784:=mk ⟨109220,33,[(2,2),(5,1),(43,1),(127,1)],2,0,8014003006012015001015004010013⟩ [c662] (by decide +kernel)
def c785:=mk ⟨109329,33,[(3,1),(11,1),(3313,1)],2,0,9002006⟩ [c599] (by decide +kernel)
def c786:=mk ⟨109655,33,[(5,1),(7,1),(13,1),(241,1)],2,0,9011004012005007015⟩ [] (by decide +kernel)
def c787:=mk ⟨110364,33,[(2,2),(3,1),(17,1),(541,1)],2,0,14006011003012004009001011002008⟩ [c484,c602,c665] (by decide +kernel)
def c788:=mk ⟨110490,33,[(2,1),(3,1),(5,1),(29,1),(127,1)],2,0,9014004016006011015001007012002014004009013⟩ [c487,c603,c668] (by decide +kernel)
def c789:=mk ⟨111418,33,[(2,1),(17,1),(29,1),(113,1)],2,0,9011015001008009013⟩ [c671] (by decide +kernel)
def c790:=mk ⟨111662,33,[(2,1),(31,1),(1801,1)],2,0,11001009⟩ [c673] (by decide +kernel)
def c791:=mk ⟨111786,33,[(2,1),(3,1),(31,1),(601,1)],2,0,14004011001012002009⟩ [c491,c605,c675] (by decide +kernel)
def c792:=mk ⟨112178,33,[(2,1),(11,1),(5099,1)],2,0,8001006⟩ [c677] (by decide +kernel)
def c793:=mk ⟨112347,33,[(3,4),(19,1),(73,1)],2,0,11008014005011015002008012⟩ [c151,c274,c430,c607] (by decide +kernel)
def c794:=mk ⟨113319,33,[(3,4),(1399,1)],2,0,11008005002⟩ [c153,c276,c433,c609] (by decide +kernel)
def c795:=mk ⟨113594,33,[(2,1),(13,1),(17,1),(257,1)],2,0,9009001014007007015⟩ [c681] (by decide +kernel)
def c796:=mk ⟨113799,33,[(3,1),(7,1),(5419,1)],2,0,8002005⟩ [c611] (by decide +kernel)
def c797:=mk ⟨114410,33,[(2,1),(5,1),(17,1),(673,1)],2,0,14006009001012004007⟩ [c683] (by decide +kernel)
def c798:=mk ⟨114681,33,[(3,1),(7,1),(43,1),(127,1)],2,0,8013002016005010013⟩ [c612] (by decide +kernel)
def c799:=mk ⟨114716,33,[(2,2),(7,1),(17,1),(241,1)],2,0,9011003015007009001013005007015⟩ [c685] (by decide +kernel)
def c800:=mk ⟨115005,33,[(3,1),(5,1),(11,1),(17,1),(41,1)],2,0,14015007009010013002011012014004014006007010⟩ [c613] (by decide +kernel)
def c801:=mk ⟨115430,33,[(2,1),(5,1),(7,1),(17,1),(97,1)],2,0,11014006015007009014001009012004013005007012⟩ [c689] (by decide +kernel)
def c802:=mk ⟨116046,33,[(2,1),(3,3),(7,1),(307,1)],2,0,10013007010004007001014008011005008002005016⟩ [c207,c278,c339,c436,c501,c615,c690] (by decide +kernel)
def c803:=mk ⟨116508,33,[(2,2),(3,1),(7,1),(19,1),(73,1)],2,0,12015006009012015003010013004015007010013001008011014002013005008011⟩ [c503,c616,c692] (by decide +kernel)
def c804:=mk ⟨116562,33,[(2,1),(3,1),(19427,1)],2,0,4001002⟩ [c504,c617,c693] (by decide +kernel)
def c805:=mk ⟨116885,33,[(5,1),(97,1),(241,1)],2,0,4012015⟩ [] (by decide +kernel)
def c806:=mk ⟨116935,33,[(5,1),(7,1),(13,1),(257,1)],2,0,9011004012005006015⟩ [] (by decide +kernel)
def c807:=mk ⟨122865,34,[(3,1),(5,1),(8191,1)],2,0,7002004⟩ [c367,c546,c622] (by decide +kernel)
def c808:=mk ⟨123250,34,[(2,1),(5,3),(17,1),(29,1)],2,0,16011015016006010012001014009013014004008010⟩ [c1,c5,c23,c46,c426,c547,c697] (by decide +kernel)
def c809:=mk ⟨123251,35,[(59,1),(2089,1)],3,1000,13⟩ [c6,c808] (by decide +kernel)
def c810:=mk ⟨124645,34,[(5,1),(97,1),(257,1)],2,0,4013016⟩ [c550] (by decide +kernel)
def c811:=mk ⟨124815,34,[(3,1),(5,1),(53,1),(157,1)],2,0,7014002016004011014⟩ [c373,c553,c627] (by decide +kernel)
def c812:=mk ⟨125222,34,[(2,1),(17,1),(29,1),(127,1)],2,0,10012016001008010014⟩ [c1,c5,c24,c49,c699] (by decide +kernel)
def c813:=mk ⟨125581,34,[(31,1),(4051,1)],2,0,10⟩ [c2] (by decide +kernel)
def c814:=mk ⟨128499,34,[(3,1),(7,1),(29,1),(211,1)],2,0,8012002015005009015⟩ [c320,c483,c630] (by decide +kernel)
def c815:=mk ⟨130154,34,[(2,1),(59,1),(1103,1)],2,0,13001011⟩ [c706] (by decide +kernel)
def c816:=mk ⟨131071,34,[(131071,1)],2,0,0⟩ [] (by decide +kernel)
def c817:=mk ⟨131974,34,[(2,1),(19,1),(23,1),(151,1)],2,0,10011016001008009014⟩ [c711] (by decide +kernel)
def c818:=mk ⟨132405,34,[(3,1),(5,1),(7,1),(13,1),(97,1)],2,0,13015007016008010016002010012004013005007013⟩ [c332,c497,c634] (by decide +kernel)
def c819:=mk ⟨133683,34,[(3,1),(11,1),(4051,1)],2,0,10002007⟩ [c635] (by decide +kernel)
def c820:=mk ⟨136927,34,[(7,1),(31,1),(631,1)],2,0,15005009⟩ [c509] (by decide +kernel)
def c821:=mk ⟨136965,34,[(3,1),(5,1),(23,1),(397,1)],2,0,16007012002013004009⟩ [c636] (by decide +kernel)
def c822:=mk ⟨138726,34,[(2,1),(3,3),(7,1),(367,1)],2,0,10013007010004007001014008011005008002005017⟩ [c222,c299,c358,c459,c529,c639,c713] (by decide +kernel)
def c823:=mk ⟨139255,34,[(5,1),(27851,1)],2,0,4⟩ [] (by decide +kernel)
def c824:=mk ⟨139272,34,[(2,3),(3,1),(7,1),(829,1)],2,0,14008011005012006009003010004007001008002005⟩ [c315,c418,c478,c532,c593,c641,c716] (by decide +kernel)
def c825:=mk ⟨140910,34,[(2,1),(3,1),(5,1),(7,1),(11,1),(61,1)],2,0,15016009010012016004012013006014007009013001013014007015008010014002010011016004012005007011⟩ [c537,c642,c719] (by decide +kernel)
def c826:=mk ⟨140911,35,[(29,1),(43,1),(113,1)],3,1000,10011014⟩ [c1,c16,c825] (by decide +kernel)
def c827:=mk ⟨140985,34,[(3,2),(5,1),(13,1),(241,1)],2,0,10013005015007010002012004007015⟩ [c460,c643] (by decide +kernel)
def c828:=mk ⟨143395,34,[(5,1),(7,1),(17,1),(241,1)],2,0,10012004013005008015⟩ [] (by decide +kernel)
def c829:=mk ⟨143510,34,[(2,1),(5,1),(113,1),(127,1)],2,0,6015015001004013013⟩ [c722] (by decide +kernel)
def c830:=mk ⟨144742,34,[(2,1),(13,1),(19,1),(293,1)],2,0,9010001015007008016⟩ [c723] (by decide +kernel)
def c831:=mk ⟨144743,35,[(53,1),(2731,1)],3,1000,12⟩ [c4,c830] (by decide +kernel)
def c832:=mk ⟨145770,34,[(2,1),(3,1),(5,1),(43,1),(113,1)],2,0,9015004006012015001007013016002015004010013⟩ [c542,c646,c725] (by decide +kernel)
def c833:=mk ⟨145797,34,[(3,1),(23,1),(2113,1)],2,0,12002009⟩ [c647] (by decide +kernel)
def c834:=mk ⟨146786,34,[(2,1),(23,1),(3191,1)],2,0,10001009⟩ [c728] (by decide +kernel)
def c835:=mk ⟨148733,34,[(13,1),(17,1),(673,1)],2,0,15007008⟩ [] (by decide +kernel)
def c836:=mk ⟨149796,34,[(2,2),(3,3),(19,1),(73,1)],2,0,12009015006012016003010016007013004010014001008014005011015002008012⟩ [c151,c230,c274,c312,c374,c430,c474,c554,c607,c652,c734] (by decide +kernel)
def c837:=mk ⟨150059,34,[(7,1),(13,1),(17,1),(97,1)],2,0,12013005015007007012⟩ [] (by decide +kernel)
def c838:=mk ⟨150345,34,[(3,2),(5,1),(13,1),(257,1)],2,0,10013005014007010002011004007015⟩ [c475,c653] (by decide +kernel)
def c839:=mk ⟨150851,34,[(251,1),(601,1)],2,0,15⟩ [] (by decide +kernel)
def c840:=mk ⟨152619,34,[(3,1),(50873,1)],2,0,2⟩ [c655] (by decide +kernel)
def c841:=mk ⟨152915,34,[(5,1),(7,1),(17,1),(257,1)],2,0,10012004013005007015⟩ [] (by decide +kernel)
def c842:=mk ⟨152917,34,[(29,1),(5273,1)],2,0,9⟩ [] (by decide +kernel)
def c843:=mk ⟨154273,34,[(7,1),(22039,1)],2,0,5⟩ [] (by decide +kernel)
def c844:=mk ⟨154728,34,[(2,3),(3,2),(7,1),(307,1)],2,0,11014008011005015009012006009003013007010004007001011005008002005016⟩ [c207,c278,c339,c379,c436,c477,c501,c559,c615,c656,c738] (by decide +kernel)
def c845:=mk ⟨155666,34,[(2,1),(7,1),(11119,1)],2,0,7001005⟩ [c741] (by decide +kernel)
def c846:=mk ⟨156067,34,[(239,1),(653,1)],2,0,15⟩ [] (by decide +kernel)
def c847:=mk ⟨156527,34,[(7,1),(59,1),(379,1)],2,0,5011016⟩ [] (by decide +kernel)
def c848:=mk ⟨156818,34,[(2,1),(89,1),(881,1)],2,0,14001012⟩ [c743] (by decide +kernel)
def c849:=mk ⟨157038,34,[(2,1),(3,1),(7,1),(3739,1)],2,0,10004007001008002005⟩ [c563,c657,c744] (by decide +kernel)
def c850:=mk ⟨158368,34,[(2,5),(7,2),(101,1)],2,0,15009013007016011005014009003012007014001010005012⟩ [] (by decide +kernel)
def c851:=mk ⟨158369,35,[(29,1),(43,1),(127,1)],3,1000,10011014⟩ [c1,c24,c850] (by decide +kernel)
def c852:=mk ⟨158992,34,[(2,4),(19,1),(523,1)],2,0,15007013005012003010001008⟩ [] (by decide +kernel)
def c853:=mk ⟨159783,34,[(3,1),(13,1),(17,1),(241,1)],2,0,10010002015007007015⟩ [c659] (by decide +kernel)
def c854:=mk ⟨161910,34,[(2,1),(3,2),(5,1),(7,1),(257,1)],2,0,12013007014009010004011006007001015010011005012007008002009004005015⟩ [c479,c661] (by decide +kernel)
def c855:=mk ⟨162193,34,[(241,1),(673,1)],2,0,15⟩ [] (by decide +kernel)
def c856:=mk ⟨162796,34,[(2,2),(40699,1)],2,0,3001⟩ [] (by decide +kernel)
def c857:=mk ⟨163177,34,[(7,1),(23311,1)],2,0,5⟩ [] (by decide +kernel)
def c858:=mk ⟨163639,34,[(7,1),(97,1),(241,1)],2,0,5012015⟩ [] (by decide +kernel)
def c859:=mk ⟨163820,34,[(2,2),(5,1),(8191,1)],2,0,8003006001004⟩ [] (by decide +kernel)
def c860:=mk ⟨163830,34,[(2,1),(3,1),(5,1),(43,1),(127,1)],2,0,9015004006012015001007013016002015004010013⟩ [c662] (by decide +kernel)
def c861:=mk ⟨165206,34,[(2,1),(17,1),(43,1),(113,1)],2,0,9012014001007010012⟩ [] (by decide +kernel)
def c862:=mk ⟨166420,34,[(2,2),(5,1),(53,1),(157,1)],2,0,8014003006012015001015004010013⟩ [] (by decide +kernel)
def c863:=mk ⟨167126,34,[(2,1),(83563,1)],2,0,1⟩ [] (by decide +kernel)
def c864:=mk ⟨167127,35,[(3,1),(17,1),(29,1),(113,1)],3,1000,11013017002008010014⟩ [c1,c11,c16,c54,c671,c863] (by decide +kernel)
def c865:=mk ⟨167492,34,[(2,2),(13,1),(3221,1)],2,0,10003009001007⟩ [] (by decide +kernel)
def c866:=mk ⟨167493,35,[(3,1),(31,1),(1801,1)],3,1000,13002010⟩ [c2,c13,c673,c865] (by decide +kernel)
def c867:=mk ⟨168267,34,[(3,1),(11,1),(5099,1)],2,0,9002006⟩ [c677] (by decide +kernel)
def c868:=mk ⟨169681,34,[(169681,1)],2,0,0⟩ [] (by decide +kernel)
def c869:=mk ⟨170391,34,[(3,1),(13,1),(17,1),(257,1)],2,0,10010002014007007015⟩ [c681] (by decide +kernel)
def c870:=mk ⟨170679,34,[(3,1),(56893,1)],2,0,2⟩ [c682] (by decide +kernel)
def c871:=mk ⟨170978,34,[(2,1),(53,1),(1613,1)],2,0,12001010⟩ [] (by decide +kernel)
def c872:=mk ⟨171182,34,[(2,1),(11,1),(31,1),(251,1)],2,0,8011001016006009015⟩ [] (by decide +kernel)
def c873:=mk ⟨171615,34,[(3,1),(5,1),(17,1),(673,1)],2,0,15007010002012004007⟩ [c683] (by decide +kernel)
def c874:=mk ⟨171678,34,[(2,1),(3,1),(13,1),(31,1),(71,1)],2,0,11014004008011013001009012014002016006009011⟩ [c684] (by decide +kernel)
def c875:=mk ⟨172074,34,[(2,1),(3,1),(7,1),(17,1),(241,1)],2,0,10012004015007009001016008010002013005007015⟩ [c685] (by decide +kernel)
def c876:=mk ⟨172961,34,[(257,1),(673,1)],2,0,15⟩ [] (by decide +kernel)
def c877:=mk ⟨173145,34,[(3,1),(5,1),(7,1),(17,1),(97,1)],2,0,12015007016008010015002009012004013005007012⟩ [c689] (by decide +kernel)
def c878:=mk ⟨174262,34,[(2,1),(11,1),(89,2)],2,0,8014001006012⟩ [] (by decide +kernel)
def c879:=mk ⟨174422,34,[(2,1),(87211,1)],2,0,1⟩ [] (by decide +kernel)
def c880:=mk ⟨174503,34,[(7,1),(97,1),(257,1)],2,0,5012015⟩ [] (by decide +kernel)
def c881:=mk ⟨174761,34,[(174761,1)],2,0,0⟩ [] (by decide +kernel)
def c882:=mk ⟨174762,35,[(2,1),(3,2),(7,1),(19,1),(73,1)],3,1000,13016007010013004016007010014001011014005017008011015002014005008012⟩ [c79,c125,c151,c166,c230,c237,c274,c289,c374,c385,c389,c430,c503,c554,c573,c692,c757,c881] (by decide +kernel)
def c883:=mk ⟨174763,34,[(174763,1)],2,0,0⟩ [] (by decide +kernel)
def c884:=mk ⟨174843,34,[(3,2),(19427,1)],2,0,5002⟩ [c504,c693] (by decide +kernel)
def c885:=mk ⟨174980,34,[(2,2),(5,1),(13,1),(673,1)],2,0,15008010003013006008001011004006⟩ [] (by decide +kernel)
def c886:=mk ⟨175448,34,[(2,3),(7,1),(13,1),(241,1)],2,0,10012005016009010003014007008001012005006015⟩ [] (by decide +kernel)
def c887:=mk ⟨176540,34,[(2,2),(5,1),(7,1),(13,1),(97,1)],2,0,13015007016009010016003011013006014007008014001009011004012005006012⟩ [] (by decide +kernel)
def c888:=mk ⟨176665,34,[(5,1),(89,1),(397,1)],2,0,4012016⟩ [] (by decide +kernel)
def c889:=mk ⟨179950,35,[(2,1),(5,2),(59,1),(61,1)],2,0,11006013013001009016016004011011⟩ [c480,c597,c758] (by decide +kernel)
def c890:=mk ⟨179951,36,[(179951,1)],3,1000,0⟩ [c889] (by decide +kernel)
def c891:=mk ⟨184365,35,[(3,2),(5,1),(17,1),(241,1)],2,0,10014005016007011002013004008015⟩ [c271,c425,c516,c604,c696] (by decide +kernel)
def c892:=mk ⟨184876,35,[(2,2),(46219,1)],2,0,3001⟩ [c638,c760] (by decide +kernel)
def c893:=mk ⟨185674,35,[(2,1),(17,1),(43,1),(127,1)],2,0,10013015001008011013⟩ [c762] (by decide +kernel)
def c894:=mk ⟨185811,35,[(3,1),(241,1),(257,1)],2,0,2015016⟩ [c698] (by decide +kernel)
def c895:=mk ⟨187833,35,[(3,1),(17,1),(29,1),(127,1)],2,0,11013017002008010014⟩ [c1,c11,c24,c61,c699] (by decide +kernel)
def c896:=mk ⟨192749,35,[(192749,1)],2,0,0⟩ [] (by decide +kernel)
def c897:=mk ⟨192933,35,[(3,2),(13,1),(17,1),(97,1)],2,0,13014005010011016002015007008013⟩ [c519,c702] (by decide +kernel)
def c898:=mk ⟨194270,35,[(2,1),(5,1),(19427,1)],2,0,6001004⟩ [c504,c617,c765] (by decide +kernel)
def c899:=mk ⟨195230,35,[(2,1),(5,1),(7,1),(2789,1)],2,0,12006007001010004005⟩ [c508,c619,c767] (by decide +kernel)
def c900:=mk ⟨195231,36,[(3,1),(59,1),(1103,1)],3,1000,15002012⟩ [c6,c31,c706,c899] (by decide +kernel)
def c901:=mk ⟨195843,35,[(3,1),(97,1),(673,1)],2,0,16002013⟩ [c707] (by decide +kernel)
def c902:=mk ⟨196605,35,[(3,2),(5,1),(17,1),(257,1)],2,0,10014005015007011002012004008015⟩ [c285,c441,c524,c621,c708] (by decide +kernel)
def c903:=mk ⟨197379,35,[(3,2),(7,1),(13,1),(241,1)],2,0,11013005016008010002013005007015⟩ [c526,c710] (by decide +kernel)
def c904:=mk ⟨197842,35,[(2,1),(31,1),(3191,1)],2,0,11001010⟩ [c2,c770] (by decide +kernel)
def c905:=mk ⟨197961,35,[(3,1),(19,1),(23,1),(151,1)],2,0,11012002017008009014⟩ [c711] (by decide +kernel)
def c906:=mk ⟨201960,35,[(2,3),(3,3),(5,1),(11,1),(17,1)],2,0,14016011013015017008017010012014005012014016009011013015006015016008010012003015010012014016007016009011013004013014006017008010001013016008010013014005014015007010011002011012004015007008⟩ [c119,c182,c232,c257,c313,c355,c376,c412,c476,c528,c556,c590,c654,c712,c771] (by decide +kernel)
def c907:=mk ⟨201961,36,[(201961,1)],3,1000,0⟩ [c906] (by decide +kernel)
def c908:=mk ⟨202141,35,[(19,1),(10639,1)],2,0,8⟩ [] (by decide +kernel)
def c909:=mk ⟨203492,35,[(2,2),(50873,1)],2,0,3001⟩ [c655,c772] (by decide +kernel)
def c910:=mk ⟨204941,35,[(11,1),(31,1),(601,1)],2,0,16007009⟩ [] (by decide +kernel)
def c911:=mk ⟨206507,35,[(7,1),(29501,1)],2,0,5⟩ [] (by decide +kernel)
def c912:=mk ⟨208089,35,[(3,4),(7,1),(367,1)],2,0,11014008011005008002005017⟩ [c222,c358,c529,c713] (by decide +kernel)
def c913:=mk ⟨209384,35,[(2,3),(7,1),(3739,1)],2,0,11005009003007001005⟩ [c563,c657,c775] (by decide +kernel)
def c914:=mk ⟨210393,35,[(3,2),(97,1),(241,1)],2,0,5016002013015⟩ [c535,c717] (by decide +kernel)
def c915:=mk ⟨210483,35,[(3,2),(7,1),(13,1),(257,1)],2,0,11013005015008010002012005007015⟩ [c536,c718] (by decide +kernel)
def c916:=mk ⟨211366,35,[(2,1),(105683,1)],2,0,1⟩ [c776] (by decide +kernel)
def c917:=mk ⟨211990,35,[(2,1),(5,1),(17,1),(29,1),(43,1)],2,0,14015017006010011012001012013015004008009010⟩ [c778] (by decide +kernel)
def c918:=mk ⟨211995,35,[(3,2),(5,1),(7,1),(673,1)],2,0,16010011005013007008002010004005⟩ [c538,c720] (by decide +kernel)
def c919:=mk ⟨215264,35,[(2,5),(7,1),(31,2)],2,0,15009013007011015005009013003017007011001015005009⟩ [c660,c781] (by decide +kernel)
def c920:=mk ⟨215265,36,[(3,1),(5,1),(113,1),(127,1)],3,1000,7017017002004014014⟩ [c16,c24,c54,c61,c450,c632,c722,c919] (by decide +kernel)
def c921:=mk ⟨217061,35,[(13,1),(59,1),(283,1)],2,0,7011015⟩ [] (by decide +kernel)
def c922:=mk ⟨217114,35,[(2,1),(108557,1)],2,0,1⟩ [c783] (by decide +kernel)
def c923:=mk ⟨218658,35,[(2,1),(3,1),(11,1),(3313,1)],2,0,11004008001009002006⟩ [c599,c726,c785] (by decide +kernel)
def c924:=mk ⟨219310,35,[(2,1),(5,1),(7,1),(13,1),(241,1)],2,0,11013006014007009001017010011004012005007015⟩ [c786] (by decide +kernel)
def c925:=mk ⟨220728,35,[(2,3),(3,1),(17,1),(541,1)],2,0,16008013005014006011003013004010001011002008⟩ [c484,c602,c665,c729,c787] (by decide +kernel)
def c926:=mk ⟨220729,36,[(103,1),(2143,1)],3,1000,14⟩ [c14,c925] (by decide +kernel)
def c927:=mk ⟨221971,35,[(67,1),(3313,1)],2,0,11⟩ [] (by decide +kernel)
def c928:=mk ⟨222836,35,[(2,2),(17,1),(29,1),(113,1)],2,0,11013017003010011015001008009013⟩ [c671,c789] (by decide +kernel)
def c929:=mk ⟨223324,35,[(2,2),(31,1),(1801,1)],2,0,13003011001009⟩ [c673,c790] (by decide +kernel)
def c930:=mk ⟨224356,35,[(2,2),(11,1),(5099,1)],2,0,10003008001006⟩ [c677,c792] (by decide +kernel)
def c931:=mk ⟨224361,35,[(3,2),(97,1),(257,1)],2,0,5015002012015⟩ [c550,c733] (by decide +kernel)
def c932:=mk ⟨224694,35,[(2,1),(3,4),(19,1),(73,1)],2,0,13010016007013017004010014001011008014005011015002008012⟩ [c151,c230,c274,c374,c430,c554,c607,c734,c793] (by decide +kernel)
def c933:=mk ⟨226638,35,[(2,1),(3,4),(1399,1)],2,0,13010007004001011008005002⟩ [c153,c231,c276,c375,c433,c555,c609,c735,c794] (by decide +kernel)
def c934:=mk ⟨226639,36,[(7,1),(32377,1)],3,1000,5⟩ [c581,c933] (by decide +kernel)
def c935:=mk ⟨228719,35,[(439,1),(521,1)],2,0,16⟩ [] (by decide +kernel)
def c936:=mk ⟨232092,35,[(2,2),(3,3),(7,1),(307,1)],2,0,12015009012006009003016010013007010004007001014008011005008002005016⟩ [c207,c278,c339,c379,c436,c501,c559,c615,c690,c738,c802] (by decide +kernel)
def c937:=mk ⟨233017,35,[(43,1),(5419,1)],2,0,10⟩ [] (by decide +kernel)
def c938:=mk ⟨233124,35,[(2,2),(3,1),(19427,1)],2,0,6003004001002⟩ [c504,c617,c693,c739,c804] (by decide +kernel)
def c939:=mk ⟨234791,35,[(234791,1)],2,0,0⟩ [] (by decide +kernel)
def c940:=mk ⟨235635,35,[(3,1),(5,1),(23,1),(683,1)],2,0,16007011002013004008⟩ [c745] (by decide +kernel)
def c941:=mk ⟨243967,36,[(17,1),(113,1),(127,1)],2,0,8014014⟩ [c16,c24] (by decide +kernel)
def c942:=mk ⟨246502,36,[(2,1),(59,1),(2089,1)],2,0,14001012⟩ [c6,c19,c809] (by decide +kernel)
def c943:=mk ⟨247809,36,[(3,1),(17,1),(43,1),(113,1)],2,0,11014016002008011013⟩ [c749] (by decide +kernel)
def c944:=mk ⟨253241,36,[(157,1),(1613,1)],2,0,14⟩ [] (by decide +kernel)
def c945:=mk ⟨256467,36,[(3,1),(53,1),(1613,1)],2,0,14002011⟩ [c751] (by decide +kernel)
def c946:=mk ⟨256773,36,[(3,1),(11,1),(31,1),(251,1)],2,0,10013002017007010015⟩ [c2,c13,c752] (by decide +kernel)
def c947:=mk ⟨256998,36,[(2,1),(3,1),(7,1),(29,1),(211,1)],2,0,10014004017007011017001008012002015005009015⟩ [c320,c423,c483,c601,c630,c753,c814] (by decide +kernel)
def c948:=mk ⟨256999,37,[(233,1),(1103,1)],3,1000,16⟩ [c41,c947] (by decide +kernel)
def c949:=mk ⟨258111,36,[(3,2),(7,1),(17,1),(241,1)],2,0,11014005017008011002014005008016⟩ [c20,c43,c59,c271,c425,c570,c604,c754] (by decide +kernel)
def c950:=mk ⟨261633,36,[(3,1),(87211,1)],2,0,2⟩ [c756] (by decide +kernel)
def c951:=mk ⟨262143,36,[(3,3),(7,1),(19,1),(73,1)],2,0,14008011014005017008011015002014018005008012⟩ [c79,c151,c166,c274,c289,c389,c430,c446,c573,c607,c757] (by decide +kernel)
def c952:=mk ⟨262657,36,[(262657,1)],2,0,0⟩ [] (by decide +kernel)
def c953:=mk ⟨263948,36,[(2,2),(19,1),(23,1),(151,1)],2,0,12013003010011016001017008009014⟩ [c711,c817] (by decide +kernel)
def c954:=mk ⟨266305,36,[(5,1),(13,1),(17,1),(241,1)],2,0,12012004015007008015⟩ [c659] (by decide +kernel)
def c955:=mk ⟨275247,36,[(3,2),(7,1),(17,1),(257,1)],2,0,11014005016008011002013005008016⟩ [c285,c441,c578,c621,c759] (by decide +kernel)
def c956:=mk ⟨278510,36,[(2,1),(5,1),(27851,1)],2,0,6001004⟩ [c669,c823] (by decide +kernel)
def c957:=mk ⟨278511,37,[(3,1),(17,1),(43,1),(127,1)],3,1000,11014017002008011014⟩ [c24,c61,c209,c307,c342,c470,c762,c956] (by decide +kernel)
def c958:=mk ⟨278544,36,[(2,4),(3,1),(7,1),(829,1)],2,0,16010013007014008011005012006009003010004007001008002005⟩ [c315,c418,c478,c532,c593,c641,c716,c763,c824] (by decide +kernel)
def c959:=mk ⟨278545,37,[(5,1),(17,1),(29,1),(113,1)],3,1000,13014004018008010014⟩ [c1,c16,c74,c184,c471,c671,c958] (by decide +kernel)
def c960:=mk ⟨281822,36,[(2,1),(29,1),(43,1),(113,1)],2,0,11012015001009011013⟩ [c826] (by decide +kernel)
def c961:=mk ⟨283985,36,[(5,1),(13,1),(17,1),(257,1)],2,0,12012004015007008015⟩ [c681] (by decide +kernel)
def c962:=mk ⟨283999,36,[(89,1),(3191,1)],2,0,12⟩ [] (by decide +kernel)
def c963:=mk ⟨287020,36,[(2,2),(5,1),(113,1),(127,1)],2,0,8017017003006015015001004013013⟩ [c687,c722,c829] (by decide +kernel)
def c964:=mk ⟨289486,36,[(2,1),(53,1),(2731,1)],2,0,13001011⟩ [c831] (by decide +kernel)
def c965:=mk ⟨291405,36,[(3,1),(5,1),(19427,1)],2,0,7002004⟩ [c504,c693,c765] (by decide +kernel)
def c966:=mk ⟨303901,36,[(13,1),(97,1),(241,1)],2,0,7012015⟩ [] (by decide +kernel)
def c967:=mk ⟨305238,36,[(2,1),(3,1),(50873,1)],2,0,4001002⟩ [c655,c772,c840] (by decide +kernel)
def c968:=mk ⟨305834,36,[(2,1),(29,1),(5273,1)],2,0,11001009⟩ [c842] (by decide +kernel)
def c969:=mk ⟨306215,36,[(5,1),(7,1),(13,1),(673,1)],2,0,17010011004012005007⟩ [] (by decide +kernel)
def c970:=mk ⟨306433,36,[(181,1),(1693,1)],2,0,14⟩ [] (by decide +kernel)
def c971:=mk ⟨308546,36,[(2,1),(7,1),(22039,1)],2,0,7001005⟩ [c843] (by decide +kernel)
def c972:=mk ⟨309685,36,[(5,1),(241,1),(257,1)],2,0,4015015⟩ [] (by decide +kernel)
def c973:=mk ⟨309761,36,[(157,1),(1973,1)],2,0,14⟩ [] (by decide +kernel)
def c974:=mk ⟨312134,36,[(2,1),(239,1),(653,1)],2,0,17001015⟩ [c846] (by decide +kernel)
def c975:=mk ⟨313054,36,[(2,1),(7,1),(59,1),(379,1)],2,0,7013001016005011016⟩ [c847] (by decide +kernel)
def c976:=mk ⟨313055,37,[(5,1),(17,1),(29,1),(127,1)],3,1000,13014004018008010014⟩ [c1,c24,c74,c209,c487,c699,c975] (by decide +kernel)
def c977:=mk ⟨314076,36,[(2,2),(3,1),(7,1),(3739,1)],2,0,12006009003010004007001008002005⟩ [c563,c657,c744,c775,c849] (by decide +kernel)
def c978:=mk ⟨316738,36,[(2,1),(29,1),(43,1),(127,1)],2,0,11012015001009010013⟩ [c851] (by decide +kernel)
def c979:=mk ⟨317984,36,[(2,5),(19,1),(523,1)],2,0,9015007014005012003010001008017⟩ [c852] (by decide +kernel)
def c980:=mk ⟨317985,37,[(3,1),(5,1),(17,1),(29,1),(43,1)],3,1000,16017007011013014002013014016004018008010011⟩ [c1,c11,c36,c74,c329,c494,c518,c701,c778,c979] (by decide +kernel)
def c981:=mk ⟨321555,36,[(3,1),(5,1),(13,1),(17,1),(97,1)],2,0,14015007010011015002011012017004015007008012⟩ [c780] (by decide +kernel)
def c982:=mk ⟨322441,36,[(7,1),(73,1),(631,1)],2,0,17005011⟩ [] (by decide +kernel)
def c983:=mk ⟨324077,36,[(13,1),(97,1),(257,1)],2,0,7012015⟩ [] (by decide +kernel)
def c984:=mk ⟨324386,36,[(2,1),(241,1),(673,1)],2,0,17001015⟩ [c855] (by decide +kernel)
def c985:=mk ⟨325592,36,[(2,3),(40699,1)],2,0,5003001⟩ [c856] (by decide +kernel)
def c986:=mk ⟨326405,36,[(5,1),(97,1),(673,1)],2,0,17004012⟩ [] (by decide +kernel)
def c987:=mk ⟨327278,36,[(2,1),(7,1),(97,1),(241,1)],2,0,7014017001005012015⟩ [c858] (by decide +kernel)
def c988:=mk ⟨328965,36,[(3,1),(5,1),(7,1),(13,1),(241,1)],2,0,12014007015008010002017009011004012005007015⟩ [c786] (by decide +kernel)
def c989:=mk ⟨330412,36,[(2,2),(17,1),(43,1),(113,1)],2,0,11014016003009012014001008010012⟩ [c861] (by decide +kernel)
def c990:=mk ⟨334254,36,[(2,1),(3,1),(17,1),(29,1),(113,1)],2,0,12014004009011015001011012016002017008009013⟩ [c671,c789,c864] (by decide +kernel)
def c991:=mk ⟨334986,36,[(2,1),(3,1),(31,1),(1801,1)],2,0,14004011001012002009⟩ [c673,c790,c866] (by decide +kernel)
def c992:=mk ⟨336533,36,[(336533,1)],2,0,0⟩ [] (by decide +kernel)
def c993:=mk ⟨336534,36,[(2,1),(3,1),(11,1),(5099,1)],2,0,11004008001009002006⟩ [c677,c792,c867] (by decide +kernel)
def c994:=mk ⟨339362,36,[(2,1),(169681,1)],2,0,1⟩ [c868] (by decide +kernel)
def c995:=mk ⟨340782,36,[(2,1),(3,1),(13,1),(17,1),(257,1)],2,0,12012004016009009017001010010002014007007015⟩ [c681,c795,c869] (by decide +kernel)
def c996:=mk ⟨341397,36,[(3,2),(7,1),(5419,1)],2,0,11005008002005⟩ [c611,c796] (by decide +kernel)
def c997:=mk ⟨341713,36,[(31,1),(73,1),(151,1)],2,0,9011013⟩ [] (by decide +kernel)
def c998:=mk ⟨341956,36,[(2,2),(53,1),(1613,1)],2,0,14003012001011⟩ [c871] (by decide +kernel)
def c999:=mk ⟨342364,36,[(2,2),(11,1),(31,1),(251,1)],2,0,10013003008011017001016006009015⟩ [c872] (by decide +kernel)
def c1000:=mk ⟨343230,36,[(2,1),(3,1),(5,1),(17,1),(673,1)],2,0,17009012004014006009001015007010002012004007⟩ [c683,c797,c873] (by decide +kernel)
def c1001:=mk ⟨344043,36,[(3,2),(7,1),(43,1),(127,1)],2,0,11016005008013016002016005010013⟩ [c612,c798] (by decide +kernel)
def c1002:=mk ⟨344148,36,[(2,2),(3,1),(7,1),(17,1),(241,1)],2,0,12014006017009011003010012004015007009017001016008010002013005007015⟩ [c685,c799,c875] (by decide +kernel)
def c1003:=mk ⟨345625,36,[(5,4),(7,1),(79,1)],2,0,13014008009016004017005012⟩ [] (by decide +kernel)
def c1004:=mk ⟨345922,36,[(2,1),(257,1),(673,1)],2,0,17001015⟩ [c876] (by decide +kernel)
def c1005:=mk ⟨346290,36,[(2,1),(3,1),(5,1),(7,1),(17,1),(97,1)],2,0,14017009010012017004011014006015007009014001012015007016008010015002009012017004013005007012⟩ [c689,c801,c877] (by decide +kernel)
def c1006:=mk ⟨348844,36,[(2,2),(87211,1)],2,0,3001⟩ [c879] (by decide +kernel)
def c1007:=mk ⟨349006,36,[(2,1),(7,1),(97,1),(257,1)],2,0,7014017001005012015⟩ [c880] (by decide +kernel)
def c1008:=mk ⟨349524,36,[(2,2),(3,2),(7,1),(19,1),(73,1)],2,0,15009012015006017009012015003013016007010013016004015007010013001011014005016008011014002013017005008011⟩ [c503,c616,c692,c803,c882] (by decide +kernel)
def c1009:=mk ⟨349525,36,[(5,2),(11,1),(31,1),(41,1)],2,0,15008011013014004015016006009010⟩ [] (by decide +kernel)
def c1010:=mk ⟨349686,36,[(2,1),(3,2),(19427,1)],2,0,7004001005002⟩ [c504,c617,c693,c804,c884] (by decide +kernel)
def c1011:=mk ⟨350655,36,[(3,1),(5,1),(97,1),(241,1)],2,0,7015002017004012015⟩ [c805] (by decide +kernel)
def c1012:=mk ⟨350805,36,[(3,1),(5,1),(7,1),(13,1),(257,1)],2,0,12014007015008009002016009011004012005006015⟩ [c806] (by decide +kernel)
def c1013:=mk ⟨350896,36,[(2,4),(7,1),(13,1),(241,1)],2,0,12014007011012005016009010003014007008017001012005006015⟩ [c886] (by decide +kernel)
def c1014:=mk ⟨351931,36,[(351931,1)],2,0,0⟩ [] (by decide +kernel)
def c1015:=mk ⟨352277,36,[(37,1),(9521,1)],2,0,9⟩ [] (by decide +kernel)
def c1016:=mk ⟨353689,36,[(7,1),(50527,1)],2,0,5⟩ [] (by decide +kernel)
def c1017:=mk ⟨353747,36,[(353747,1)],2,0,0⟩ [] (by decide +kernel)
def c1018:=mk ⟨369752,37,[(2,3),(46219,1)],2,0,5003001⟩ [c638,c760,c892] (by decide +kernel)
def c1019:=mk ⟨369753,38,[(3,1),(59,1),(2089,1)],3,1000,16002013⟩ [c6,c31,c809,c1018] (by decide +kernel)
def c1020:=mk ⟨371348,37,[(2,2),(17,1),(43,1),(127,1)],2,0,12015017003010013015001008011013⟩ [c762,c893] (by decide +kernel)
def c1021:=mk ⟨372827,37,[(7,1),(13,1),(17,1),(241,1)],2,0,13013005015007008015⟩ [c659] (by decide +kernel)
def c1022:=mk ⟨373935,37,[(3,1),(5,1),(97,1),(257,1)],2,0,7016002017004013016⟩ [c550,c733,c810] (by decide +kernel)
def c1023:=mk ⟨376743,37,[(3,1),(31,1),(4051,1)],2,0,13002010⟩ [c2,c13,c813] (by decide +kernel)
def c1024:=mk ⟨385498,37,[(2,1),(192749,1)],2,0,1⟩ [c896] (by decide +kernel)
def c1025:=mk ⟨388540,37,[(2,2),(5,1),(19427,1)],2,0,8003006001004⟩ [c504,c617,c739,c765,c898] (by decide +kernel)
def c1026:=mk ⟨390462,37,[(2,1),(3,1),(59,1),(1103,1)],2,0,16004013001014002011⟩ [c706,c815,c900] (by decide +kernel)
def c1027:=mk ⟨395922,37,[(2,1),(3,1),(19,1),(23,1),(151,1)],2,0,13014004010011016001011012017002017008009014⟩ [c711,c817,c905] (by decide +kernel)
def c1028:=mk ⟨397215,37,[(3,2),(5,1),(7,1),(13,1),(97,1)],2,0,16018010011013005013015007016008010016002017010012017004013005007013⟩ [c332,c497,c634,c680,c818] (by decide +kernel)
def c1029:=mk ⟨397409,37,[(17,1),(97,1),(241,1)],2,0,8013015⟩ [] (by decide +kernel)
def c1030:=mk ⟨397579,37,[(7,1),(13,1),(17,1),(257,1)],2,0,13013005015007008015⟩ [c681] (by decide +kernel)
def c1031:=mk ⟨400435,37,[(5,1),(7,1),(17,1),(673,1)],2,0,18010012004013005008⟩ [c683] (by decide +kernel)
def c1032:=mk ⟨403922,37,[(2,1),(201961,1)],2,0,1⟩ [c907] (by decide +kernel)
def c1033:=mk ⟨404282,37,[(2,1),(19,1),(10639,1)],2,0,10001008⟩ [c908] (by decide +kernel)
def c1034:=mk ⟨413014,37,[(2,1),(7,1),(29501,1)],2,0,7001005⟩ [c694,c911] (by decide +kernel)
def c1035:=mk ⟨413015,38,[(5,1),(17,1),(43,1),(113,1)],3,1000,13016018004008011014⟩ [c16,c36,c542,c749,c1034] (by decide +kernel)
def c1036:=mk ⟨416178,37,[(2,1),(3,4),(7,1),(367,1)],2,0,13016010013007010004007001017011014008011005008002005017⟩ [c222,c299,c358,c459,c529,c639,c713,c822,c912] (by decide +kernel)
def c1037:=mk ⟨416179,38,[(29,1),(113,1),(127,1)],3,1000,10014014⟩ [c1,c16,c24,c1036] (by decide +kernel)
def c1038:=mk ⟨417817,37,[(151,1),(2767,1)],2,0,14⟩ [] (by decide +kernel)
def c1039:=mk ⟨422732,37,[(2,2),(105683,1)],2,0,3001⟩ [c776,c916] (by decide +kernel)
def c1040:=mk ⟨422733,38,[(3,1),(29,1),(43,1),(113,1)],3,1000,13014017002010011014⟩ [c1,c11,c16,c54,c826,c1039] (by decide +kernel)
def c1041:=mk ⟨423793,37,[(17,1),(97,1),(257,1)],2,0,8013015⟩ [] (by decide +kernel)
def c1042:=mk ⟨423980,37,[(2,2),(5,1),(17,1),(29,1),(43,1)],2,0,16017008012013014003014015017006010011012001012013015004017008009010⟩ [c778,c917] (by decide +kernel)
def c1043:=mk ⟨427445,37,[(5,1),(53,1),(1613,1)],2,0,15004011⟩ [] (by decide +kernel)
def c1044:=mk ⟨428767,37,[(157,1),(2731,1)],2,0,14⟩ [] (by decide +kernel)
def c1045:=mk ⟨430185,37,[(3,1),(5,1),(7,1),(17,1),(241,1)],2,0,13015007016008011002018010012004013005008015⟩ [c828] (by decide +kernel)
def c1046:=mk ⟨430530,37,[(2,1),(3,1),(5,1),(113,1),(127,1)],2,0,9004006015015001007016016002018018004013013⟩ [c722,c829,c920] (by decide +kernel)
def c1047:=mk ⟨433559,37,[(7,1),(241,1),(257,1)],2,0,5015015⟩ [] (by decide +kernel)
def c1048:=mk ⟨434122,37,[(2,1),(13,1),(59,1),(283,1)],2,0,9013017001007011015⟩ [c921] (by decide +kernel)
def c1049:=mk ⟨434123,38,[(53,1),(8191,1)],3,1000,12⟩ [c4,c1048] (by decide +kernel)
def c1050:=mk ⟨434228,37,[(2,2),(108557,1)],2,0,3001⟩ [c783,c922] (by decide +kernel)
def c1051:=mk ⟨434229,38,[(3,1),(53,1),(2731,1)],3,1000,15002012⟩ [c4,c29,c831,c1050] (by decide +kernel)
def c1052:=mk ⟨438620,37,[(2,2),(5,1),(7,1),(13,1),(241,1)],2,0,13015008016009011003012013006014007009017001017010011004012005007015⟩ [c786,c924] (by decide +kernel)
def c1053:=mk ⟨441458,37,[(2,1),(103,1),(2143,1)],2,0,15001013⟩ [c926] (by decide +kernel)
def c1054:=mk ⟨443942,37,[(2,1),(67,1),(3313,1)],2,0,13001011⟩ [c927] (by decide +kernel)
def c1055:=mk ⟨446199,37,[(3,1),(13,1),(17,1),(673,1)],2,0,18010011002015007008⟩ [c835] (by decide +kernel)
def c1056:=mk ⟨448712,37,[(2,3),(11,1),(5099,1)],2,0,12005010003008001006⟩ [c677,c792,c930] (by decide +kernel)
def c1057:=mk ⟨450177,37,[(3,1),(7,1),(13,1),(17,1),(97,1)],2,0,15016008018010010015002012013005015007007012⟩ [c837] (by decide +kernel)
def c1058:=mk ⟨452051,37,[(251,1),(1801,1)],2,0,15⟩ [] (by decide +kernel)
def c1059:=mk ⟨452553,37,[(3,1),(251,1),(601,1)],2,0,2015018⟩ [c839] (by decide +kernel)
def c1060:=mk ⟨453278,37,[(2,1),(7,1),(32377,1)],2,0,7001005⟩ [c934] (by decide +kernel)
def c1061:=mk ⟨456967,37,[(7,1),(97,1),(673,1)],2,0,5012018⟩ [] (by decide +kernel)
def c1062:=mk ⟨457438,37,[(2,1),(439,1),(521,1)],2,0,1016017⟩ [c935] (by decide +kernel)
def c1063:=mk ⟨458745,37,[(3,1),(5,1),(7,1),(17,1),(257,1)],2,0,13015007016008010002017010012004013005007015⟩ [c841] (by decide +kernel)
def c1064:=mk ⟨458751,37,[(3,1),(29,1),(5273,1)],2,0,12002009⟩ [c842] (by decide +kernel)
def c1065:=mk ⟨464184,37,[(2,3),(3,3),(7,1),(307,1)],2,0,14017011014008011005012015009012006009003016010013007010004007018001014008011005008002005016⟩ [c207,c278,c339,c379,c436,c477,c501,c559,c615,c656,c690,c738,c802,c844,c936] (by decide +kernel)
def c1066:=mk ⟨464185,38,[(5,1),(17,1),(43,1),(127,1)],3,1000,13016018004008011014⟩ [c24,c36,c762,c1065] (by decide +kernel)
def c1067:=mk ⟨468545,37,[(5,1),(7,1),(11,1),(1217,1)],2,0,16009011004012005006⟩ [] (by decide +kernel)
def c1068:=mk ⟨469582,37,[(2,1),(234791,1)],2,0,1⟩ [c939] (by decide +kernel)
def c1069:=mk ⟨475106,37,[(2,1),(31,1),(79,1),(97,1)],2,0,11013014001009012012⟩ [] (by decide +kernel)
def c1070:=mk ⟨475107,38,[(3,1),(29,1),(43,1),(127,1)],3,1000,13014017002010011014⟩ [c1,c11,c24,c61,c851,c1069] (by decide +kernel)
def c1071:=mk ⟨479349,37,[(3,2),(13,1),(17,1),(241,1)],2,0,13013005018010010002015007007015⟩ [c659,c853] (by decide +kernel)
def c1072:=mk ⟨486579,37,[(3,1),(241,1),(673,1)],2,0,2015018⟩ [c855] (by decide +kernel)
def c1073:=mk ⟨486736,37,[(2,4),(29,1),(1049,1)],2,0,16007015005013003011001009⟩ [] (by decide +kernel)
def c1074:=mk ⟨486737,38,[(233,1),(2089,1)],3,1000,16⟩ [c41,c1073] (by decide +kernel)
def c1075:=mk ⟨487934,37,[(2,1),(17,1),(113,1),(127,1)],2,0,9015015001007013013⟩ [] (by decide +kernel)
def c1076:=mk ⟨490917,37,[(3,1),(7,1),(97,1),(241,1)],2,0,8015002018005012015⟩ [c858] (by decide +kernel)
def c1077:=mk ⟨493750,37,[(2,1),(5,5),(79,1)],2,0,15010006013001017013008016004012⟩ [] (by decide +kernel)
def c1078:=mk ⟨495618,37,[(2,1),(3,1),(17,1),(43,1),(113,1)],2,0,12015017004009012014001010013015002007010012⟩ [c861] (by decide +kernel)
def c1079:=mk ⟨498580,37,[(2,2),(5,1),(97,1),(257,1)],2,0,8016003006014017001016004012015⟩ [] (by decide +kernel)
def c1080:=mk ⟨502324,37,[(2,2),(31,1),(4051,1)],2,0,13003011001009⟩ [] (by decide +kernel)
def c1081:=mk ⟨505528,37,[(2,3),(29,1),(2179,1)],2,0,15005013003011001009⟩ [] (by decide +kernel)
def c1082:=mk ⟨506482,37,[(2,1),(157,1),(1613,1)],2,0,15001013⟩ [] (by decide +kernel)
def c1083:=mk ⟨508400,37,[(2,4),(5,2),(31,1),(41,1)],2,0,16012016017007014010015015005012017008013013003010015016006011012001008013014004009010⟩ [] (by decide +kernel)
def c1084:=mk ⟨511173,37,[(3,2),(13,1),(17,1),(257,1)],2,0,13013005017010010002014007007015⟩ [c681,c869] (by decide +kernel)
def c1085:=mk ⟨512037,37,[(3,2),(56893,1)],2,0,5002⟩ [c682,c870] (by decide +kernel)
def c1086:=mk ⟨512934,37,[(2,1),(3,1),(53,1),(1613,1)],2,0,15004012001013002010⟩ [c871] (by decide +kernel)
def c1087:=mk ⟨513546,37,[(2,1),(3,1),(11,1),(31,1),(251,1)],2,0,11014004018008011016001009012002016006009015⟩ [c872] (by decide +kernel)
def c1088:=mk ⟨513997,37,[(11,1),(46727,1)],2,0,6⟩ [] (by decide +kernel)
def c1089:=mk ⟨513998,38,[(2,1),(233,1),(1103,1)],3,1000,17001015⟩ [c948,c1088] (by decide +kernel)
def c1090:=mk ⟨514244,37,[(2,2),(59,1),(2179,1)],2,0,15003013001011⟩ [] (by decide +kernel)
def c1091:=mk ⟨514845,37,[(3,2),(5,1),(17,1),(673,1)],2,0,10013005015007010002012004007017⟩ [c683,c873] (by decide +kernel)
def c1092:=mk ⟨515034,37,[(2,1),(3,2),(13,1),(31,1),(71,1)],2,0,14017007011014016004008011013001012015017005009012014002016006009011⟩ [c684,c874] (by decide +kernel)
def c1093:=mk ⟨516222,37,[(2,1),(3,2),(7,1),(17,1),(241,1)],2,0,13015007018010012004015007009017001011013005016008010002013005007015⟩ [c685,c875] (by decide +kernel)
def c1094:=mk ⟨518883,37,[(3,1),(257,1),(673,1)],2,0,2015017⟩ [c876] (by decide +kernel)
def c1095:=mk ⟨519435,37,[(3,2),(5,1),(7,1),(17,1),(97,1)],2,0,15010011013005012015007016008010015002017009012017004013017005007012⟩ [c689,c877] (by decide +kernel)
def c1096:=mk ⟨523266,37,[(2,1),(3,1),(87211,1)],2,0,4001002⟩ [c879] (by decide +kernel)
def c1097:=mk ⟨523509,37,[(3,1),(7,1),(97,1),(257,1)],2,0,8015002017005012015⟩ [c880] (by decide +kernel)
def c1098:=mk ⟨524285,37,[(5,1),(23,1),(47,1),(97,1)],2,0,12014016004008010012⟩ [] (by decide +kernel)
def c1099:=mk ⟨524286,38,[(2,1),(3,3),(7,1),(19,1),(73,1)],3,1000,16010013016007010013017004016007010014001014017008011014018005017008011015002014018005008012⟩ [c79,c125,c151,c166,c230,c237,c274,c289,c374,c385,c389,c430,c446,c503,c554,c568,c573,c607,c692,c734,c757,c882,c951,c1098] (by decide +kernel)
def c1100:=mk ⟨524287,39,[(524287,1)],4,2001000,0⟩ [c1098,c1099] (by decide +kernel)
def c1101:=mk ⟨524288,37,[(2,19)],2,0,17015013011009007005003001⟩ [] (by decide +kernel)
def c1102:=mk ⟨524529,37,[(3,3),(19427,1)],2,0,8005002⟩ [c504,c693,c884] (by decide +kernel)
def c1103:=mk ⟨524940,37,[(2,2),(3,1),(5,1),(13,1),(673,1)],2,0,11013006015008010003016009011004013006008001014007009002011004006017⟩ [c885] (by decide +kernel)
def c1104:=mk ⟨525314,37,[(2,1),(262657,1)],2,0,1⟩ [] (by decide +kernel)
def c1105:=mk ⟨526344,37,[(2,3),(3,1),(7,1),(13,1),(241,1)],2,0,13015008010012005012013006016009010003017010011004014007008016001015008009018002012005006015⟩ [c886] (by decide +kernel)
def c1106:=mk ⟨528416,37,[(2,5),(7,2),(337,1)],2,0,14009012007016010005014009003012007017001010005015⟩ [] (by decide +kernel)
def c1107:=mk ⟨529620,37,[(2,2),(3,1),(5,1),(7,1),(13,1),(97,1)],2,0,16010012013006013015007016009010016003014016009017010011017004011013006014007008014001012014007015008009015002016009011016004012017005006012⟩ [c887] (by decide +kernel)
def c1108:=mk ⟨529995,37,[(3,1),(5,1),(89,1),(397,1)],2,0,7015002016004012016⟩ [c888] (by decide +kernel)
def c1109:=mk ⟨557022,38,[(2,1),(3,1),(17,1),(43,1),(127,1)],2,0,13016004010013015001011014016002019008011013⟩ [c762,c893,c957] (by decide +kernel)
def c1110:=mk ⟨557090,38,[(2,1),(5,1),(17,1),(29,1),(113,1)],2,0,14016006010011015001013014018004017008010013⟩ [c1,c671,c789,c959] (by decide +kernel)
def c1111:=mk ⟨557433,38,[(3,2),(241,1),(257,1)],2,0,5018002015016⟩ [c698,c894] (by decide +kernel)
def c1112:=mk ⟨563644,38,[(2,2),(29,1),(43,1),(113,1)],2,0,13014017003011013015001010011013⟩ [c1,c826,c960] (by decide +kernel)
def c1113:=mk ⟨578972,38,[(2,2),(53,1),(2731,1)],2,0,15003013001011⟩ [c831,c964] (by decide +kernel)
def c1114:=mk ⟨582810,38,[(2,1),(3,1),(5,1),(19427,1)],2,0,9004006001007002004⟩ [c504,c617,c693,c765,c804,c898,c965] (by decide +kernel)
def c1115:=mk ⟨587529,38,[(3,2),(97,1),(673,1)],2,0,5016002013018⟩ [c707,c901] (by decide +kernel)
def c1116:=mk ⟨606423,38,[(3,1),(19,1),(10639,1)],2,0,11002008⟩ [c908] (by decide +kernel)
def c1117:=mk ⟨609917,38,[(7,1),(11,1),(89,2)],2,0,12018005007012⟩ [] (by decide +kernel)
def c1118:=mk ⟨610476,38,[(2,2),(3,1),(50873,1)],2,0,6003004001002⟩ [c655,c772,c840,c909,c967] (by decide +kernel)
def c1119:=mk ⟨610477,39,[(7,1),(87211,1)],3,1000,5⟩ [c756,c1118] (by decide +kernel)
def c1120:=mk ⟨611668,38,[(2,2),(29,1),(5273,1)],2,0,13003011001009⟩ [c842,c968] (by decide +kernel)
def c1121:=mk ⟨612866,38,[(2,1),(181,1),(1693,1)],2,0,16001014⟩ [c970] (by decide +kernel)
def c1122:=mk ⟨614141,38,[(11,1),(31,1),(1801,1)],2,0,16007009⟩ [] (by decide +kernel)
def c1123:=mk ⟨614823,38,[(3,1),(11,1),(31,1),(601,1)],2,0,10012002016007009017⟩ [c910] (by decide +kernel)
def c1124:=mk ⟨617092,38,[(2,2),(7,1),(22039,1)],2,0,9003007001005⟩ [c843,c971] (by decide +kernel)
def c1125:=mk ⟨617093,39,[(43,1),(113,1),(127,1)],3,1000,11014014⟩ [c16,c24,c1124] (by decide +kernel)
def c1126:=mk ⟨619522,38,[(2,1),(157,1),(1973,1)],2,0,16001014⟩ [c973] (by decide +kernel)
def c1127:=mk ⟨624268,38,[(2,2),(239,1),(653,1)],2,0,3017001015018⟩ [c846,c974] (by decide +kernel)
def c1128:=mk ⟨626110,38,[(2,1),(5,1),(17,1),(29,1),(127,1)],2,0,14016006010011015001012014018004017008009013⟩ [c976] (by decide +kernel)
def c1129:=mk ⟨628152,38,[(2,3),(3,1),(7,1),(3739,1)],2,0,14008011005012006009003010004007001008002005⟩ [c563,c657,c744,c775,c849,c913,c977] (by decide +kernel)
def c1130:=mk ⟨628153,39,[(23,1),(31,1),(881,1)],3,1000,19009010⟩ [c2,c103,c1129] (by decide +kernel)
def c1131:=mk ⟨633476,38,[(2,2),(29,1),(43,1),(127,1)],2,0,13014017003011012015001009010013⟩ [c851,c978] (by decide +kernel)
def c1132:=mk ⟨635970,38,[(2,1),(3,1),(5,1),(17,1),(29,1),(43,1)],2,0,17009013014015004014015017006010011012001015016018007011012013002012013015004017018008009010⟩ [c778,c917,c980] (by decide +kernel)
def c1133:=mk ⟨651184,38,[(2,4),(40699,1)],2,0,7005003001⟩ [c856,c985] (by decide +kernel)
def c1134:=mk ⟨657930,38,[(2,1),(3,1),(5,1),(7,1),(13,1),(241,1)],2,0,14016009017010012004011013006014007009017001013014007015008010018002017010011004012005007015⟩ [c786,c924,c988] (by decide +kernel)
def c1135:=mk ⟨665413,38,[(7,1),(23,1),(4133,1)],2,0,14005008⟩ [] (by decide +kernel)
def c1136:=mk ⟨665913,38,[(3,1),(67,1),(3313,1)],2,0,14002011⟩ [c927] (by decide +kernel)
def c1137:=mk ⟨666967,38,[(7,1),(151,1),(631,1)],2,0,5013017⟩ [] (by decide +kernel)
def c1138:=mk ⟨673066,38,[(2,1),(336533,1)],2,0,1⟩ [c992] (by decide +kernel)
def c1139:=mk ⟨673068,38,[(2,2),(3,1),(11,1),(5099,1)],2,0,13006010003011004008001009002006⟩ [c677,c792,c867,c930,c993] (by decide +kernel)
def c1140:=mk ⟨691250,38,[(2,1),(5,4),(7,1),(79,1)],2,0,15016010011018006007014001017013014008009016004017005012⟩ [c1003] (by decide +kernel)
def c1141:=mk ⟨696277,38,[(149,1),(4673,1)],2,0,13⟩ [] (by decide +kernel)
def c1142:=mk ⟨697688,38,[(2,3),(87211,1)],2,0,5003001⟩ [c879,c1006] (by decide +kernel)
def c1143:=mk ⟨699051,38,[(3,1),(43,1),(5419,1)],2,0,13002010⟩ [c937] (by decide +kernel)
def c1144:=mk ⟨699372,38,[(2,2),(3,2),(19427,1)],2,0,9006003007004001005002⟩ [c504,c617,c693,c739,c804,c884,c938,c1010] (by decide +kernel)
def c1145:=mk ⟨704554,38,[(2,1),(37,1),(9521,1)],2,0,11001010⟩ [c1015] (by decide +kernel)
def c1146:=mk ⟨704555,39,[(5,1),(29,1),(43,1),(113,1)],3,1000,14015018004010011014⟩ [c1,c16,c826,c1145] (by decide +kernel)
def c1147:=mk ⟨707378,38,[(2,1),(7,1),(50527,1)],2,0,7001005⟩ [c1016] (by decide +kernel)
def c1148:=mk ⟨707494,38,[(2,1),(353747,1)],2,0,1⟩ [c1017] (by decide +kernel)
def c1149:=mk ⟨723715,39,[(5,1),(53,1),(2731,1)],2,0,16004011⟩ [c831] (by decide +kernel)
def c1150:=mk ⟨731901,39,[(3,1),(17,1),(113,1),(127,1)],2,0,11017017002008014014⟩ [c16,c24,c54,c61,c941] (by decide +kernel)
def c1151:=mk ⟨739506,39,[(2,1),(3,1),(59,1),(2089,1)],2,0,17004014001015002012⟩ [c6,c19,c31,c58,c809,c942,c1019] (by decide +kernel)
def c1152:=mk ⟨743665,39,[(5,1),(13,1),(17,1),(673,1)],2,0,12013004015007008018⟩ [c683,c835] (by decide +kernel)
def c1153:=mk ⟨750295,39,[(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,17018010012012017004013014018005015007008013⟩ [c20,c689,c780,c837] (by decide +kernel)
def c1154:=mk ⟨759723,39,[(3,1),(157,1),(1613,1)],2,0,17002014⟩ [c944] (by decide +kernel)
def c1155:=mk ⟨770996,39,[(2,2),(192749,1)],2,0,3001⟩ [c896,c1024] (by decide +kernel)
def c1156:=mk ⟨770997,40,[(3,1),(233,1),(1103,1)],3,1000,19002016⟩ [c41,c100,c948,c1155] (by decide +kernel)
def c1157:=mk ⟨784899,39,[(3,2),(87211,1)],2,0,5002⟩ [c756,c950] (by decide +kernel)
def c1158:=mk ⟨786429,39,[(3,4),(7,1),(19,1),(73,1)],2,0,17011014017008011014018005017008011015002014018005008012⟩ [c79,c151,c166,c274,c289,c389,c430,c446,c573,c607,c626,c757,c793,c951] (by decide +kernel)
def c1159:=mk ⟨787971,39,[(3,1),(262657,1)],2,0,2⟩ [c952] (by decide +kernel)
def c1160:=mk ⟨791844,39,[(2,2),(3,1),(19,1),(23,1),(151,1)],2,0,15016006012013018003013014004019010011016001011012017002017008009014⟩ [c711,c817,c905,c953,c1027] (by decide +kernel)
def c1161:=mk ⟨791845,40,[(5,1),(29,1),(43,1),(127,1)],3,1000,14016019004010011014⟩ [c1,c24,c36,c88,c307,c329,c487,c851,c1160] (by decide +kernel)
def c1162:=mk ⟨798915,39,[(3,1),(5,1),(13,1),(17,1),(241,1)],2,0,15015007018010011018002012012004015007008015⟩ [c659,c853,c954] (by decide +kernel)
def c1163:=mk ⟨805181,39,[(13,1),(241,1),(257,1)],2,0,7015015⟩ [] (by decide +kernel)
def c1164:=mk ⟨810965,39,[(5,1),(241,1),(673,1)],2,0,4015018⟩ [c855] (by decide +kernel)
def c1165:=mk ⟨818195,39,[(5,1),(7,1),(97,1),(241,1)],2,0,10017004018005013015⟩ [c805,c858] (by decide +kernel)
def c1166:=mk ⟨826030,39,[(2,1),(5,1),(17,1),(43,1),(113,1)],2,0,14017006010012015001012015017004018008011013⟩ [c861,c1035] (by decide +kernel)
def c1167:=mk ⟨832358,39,[(2,1),(29,1),(113,1),(127,1)],2,0,11015015001009013014⟩ [c24,c1037] (by decide +kernel)
def c1168:=mk ⟨835634,39,[(2,1),(151,1),(2767,1)],2,0,16001014⟩ [c1038] (by decide +kernel)
def c1169:=mk ⟨835635,40,[(3,1),(5,1),(17,1),(29,1),(113,1)],3,1000,16017007011013017002013014019004018008010014⟩ [c1,c11,c16,c54,c74,c82,c184,c314,c471,c649,c671,c864,c959,c1168] (by decide +kernel)
def c1170:=mk ⟨845466,39,[(2,1),(3,1),(29,1),(43,1),(113,1)],2,0,14015018004011012015001012014016002009011013⟩ [c826,c960,c1040] (by decide +kernel)
def c1171:=mk ⟨848653,39,[(13,1),(97,1),(673,1)],2,0,7013018⟩ [] (by decide +kernel)
def c1172:=mk ⟨851955,39,[(3,1),(5,1),(13,1),(17,1),(257,1)],2,0,15015007018010011018002012012004015007008015⟩ [c681,c869,c961] (by decide +kernel)
def c1173:=mk ⟨864805,39,[(5,1),(257,1),(673,1)],2,0,4015018⟩ [c876] (by decide +kernel)
def c1174:=mk ⟨868246,39,[(2,1),(53,1),(8191,1)],2,0,13001011⟩ [c1049] (by decide +kernel)
def c1175:=mk ⟨868458,39,[(2,1),(3,1),(53,1),(2731,1)],2,0,16004013001014002011⟩ [c831,c964,c1051] (by decide +kernel)
def c1176:=mk ⟨872515,39,[(5,1),(7,1),(97,1),(257,1)],2,0,10017004018005012015⟩ [c880] (by decide +kernel)
def c1177:=mk ⟨874215,39,[(3,2),(5,1),(19427,1)],2,0,10005007002004⟩ [c504,c693,c765,c884,c965] (by decide +kernel)
def c1178:=mk ⟨877240,39,[(2,3),(5,1),(7,1),(13,1),(241,1)],2,0,15017010018011013005014015008016009011003019012013006014007009017001017010011004012005007015⟩ [c786,c886,c924,c1052] (by decide +kernel)
def c1179:=mk ⟨897424,39,[(2,4),(11,1),(5099,1)],2,0,14007012005010003008001006⟩ [c677,c792,c930,c1056] (by decide +kernel)
def c1180:=mk ⟨901703,39,[(11,1),(81973,1)],2,0,6⟩ [] (by decide +kernel)
def c1181:=mk ⟨911703,39,[(3,1),(13,1),(97,1),(241,1)],2,0,10015018002007012015⟩ [c966] (by decide +kernel)
def c1182:=mk ⟨914876,39,[(2,2),(439,1),(521,1)],2,0,3018001017017⟩ [c935,c1062] (by decide +kernel)
def c1183:=mk ⟨915715,39,[(5,1),(373,1),(491,1)],2,0,4016017⟩ [] (by decide +kernel)
def c1184:=mk ⟨917497,39,[(7,1),(131071,1)],2,0,5⟩ [] (by decide +kernel)
def c1185:=mk ⟨917502,39,[(2,1),(3,1),(29,1),(5273,1)],2,0,14004011001012002009⟩ [c842,c968,c1064] (by decide +kernel)
def c1186:=mk ⟨918645,39,[(3,1),(5,1),(7,1),(13,1),(673,1)],2,0,13014007015008010002017010011004012005007018⟩ [c969] (by decide +kernel)
def c1187:=mk ⟨919299,39,[(3,1),(181,1),(1693,1)],2,0,17002014⟩ [c970] (by decide +kernel)
def c1188:=mk ⟨925639,39,[(11,1),(13,1),(6473,1)],2,0,14006007⟩ [] (by decide +kernel)
def c1189:=mk ⟨928370,39,[(2,1),(5,1),(17,1),(43,1),(127,1)],2,0,14017006009012015001012015017004018008010013⟩ [c1066] (by decide +kernel)
def c1190:=mk ⟨929055,39,[(3,1),(5,1),(241,1),(257,1)],2,0,7018018002004015015⟩ [c972] (by decide +kernel)
def c1191:=mk ⟨937090,39,[(2,1),(5,1),(7,1),(11,1),(1217,1)],2,0,18011013006014007008001016009011004012005006⟩ [c1067] (by decide +kernel)
def c1192:=mk ⟨939164,39,[(2,2),(234791,1)],2,0,3001⟩ [c939,c1068] (by decide +kernel)
def c1193:=mk ⟨939165,40,[(3,1),(5,1),(17,1),(29,1),(127,1)],3,1000,16017007011013017002013014019004018008010014⟩ [c1,c11,c24,c61,c74,c88,c209,c342,c487,c668,c699,c895,c976,c1192] (by decide +kernel)
def c1194:=mk ⟨940285,39,[(5,1),(89,1),(2113,1)],2,0,17004012⟩ [] (by decide +kernel)
def c1195:=mk ⟨950214,39,[(2,1),(3,1),(29,1),(43,1),(127,1)],2,0,14015018004011012015001012013016002009010013⟩ [c851,c978,c1070] (by decide +kernel)
def c1196:=mk ⟨964665,39,[(3,2),(5,1),(13,1),(17,1),(97,1)],2,0,17018010013014018005014015007018010011015002011012017004015007008012⟩ [c780,c981] (by decide +kernel)
def c1197:=mk ⟨972231,39,[(3,1),(13,1),(97,1),(257,1)],2,0,10015018002007012015⟩ [c983] (by decide +kernel)
def c1198:=mk ⟨973158,39,[(2,1),(3,1),(241,1),(673,1)],2,0,4017001018002015018⟩ [c855,c984,c1072] (by decide +kernel)
def c1199:=mk ⟨973474,39,[(2,1),(233,1),(2089,1)],2,0,17001015⟩ [c1074] (by decide +kernel)
def c1200:=mk ⟨975868,39,[(2,2),(17,1),(113,1),(127,1)],2,0,11017017003009015015001008013013⟩ [c1075] (by decide +kernel)
def c1201:=mk ⟨979215,39,[(3,1),(5,1),(97,1),(673,1)],2,0,7015002017004012018⟩ [c986] (by decide +kernel)
def c1202:=mk ⟨981834,39,[(2,1),(3,1),(7,1),(97,1),(241,1)],2,0,10017004007014017001008015018002018005012015⟩ [c858,c987,c1076] (by decide +kernel)
def c1203:=mk ⟨986895,39,[(3,2),(5,1),(7,1),(13,1),(241,1)],2,0,15017010018011013005012014007015008010018002017009011004012005007015⟩ [c786,c988] (by decide +kernel)
def c1204:=mk ⟨987500,39,[(2,2),(5,5),(79,1)],2,0,17012008015003015010018006014001017013008016004012⟩ [c1077] (by decide +kernel)
def c1205:=mk ⟨1011056,39,[(2,4),(29,1),(2179,1)],2,0,17007015005013003011001009⟩ [c1081] (by decide +kernel)
def c1206:=mk ⟨1012964,39,[(2,2),(157,1),(1613,1)],2,0,17003015001014⟩ [c1082] (by decide +kernel)
def c1207:=mk ⟨1016800,39,[(2,5),(5,2),(31,1),(41,1)],2,0,18014018009016012017017007014010015015005012017018008013014003010015016006011012001018008014014004009010⟩ [c1083] (by decide +kernel)
def c1208:=mk ⟨1016801,40,[(251,1),(4051,1)],3,1000,16⟩ [c47,c1207] (by decide +kernel)
def c1209:=mk ⟨1028488,39,[(2,3),(59,1),(2179,1)],2,0,17005015003013001011⟩ [c1090] (by decide +kernel)
def c1210:=mk ⟨1037766,39,[(2,1),(3,1),(257,1),(673,1)],2,0,4017001018002015017⟩ [c876,c1004,c1094] (by decide +kernel)
def c1211:=mk ⟨1040447,39,[(1040447,1)],2,0,0⟩ [] (by decide +kernel)
def c1212:=mk ⟨1041131,39,[(7,1),(13,1),(17,1),(673,1)],2,0,12013005014006007017⟩ [] (by decide +kernel)
def c1213:=mk ⟨1043465,39,[(5,1),(181,1),(1153,1)],2,0,18004014⟩ [] (by decide +kernel)
def c1214:=mk ⟨1046532,39,[(2,2),(3,1),(87211,1)],2,0,6003004001002⟩ [c879,c1006,c1096] (by decide +kernel)
def c1215:=mk ⟨1047018,39,[(2,1),(3,1),(7,1),(97,1),(257,1)],2,0,10017004007014017001008015018002017005012015⟩ [c880,c1007,c1097] (by decide +kernel)
def c1216:=mk ⟨1048572,39,[(2,2),(3,3),(7,1),(19,1),(73,1)],2,0,18012015018009012015018006017009012015003016010013016007018010013016004015019007010013001014017008011014017005016008011014002013017005008011⟩ [c503,c616,c692,c803,c882,c1008,c1099] (by decide +kernel)
def c1217:=mk ⟨1048573,39,[(1048573,1)],2,0,0⟩ [] (by decide +kernel)
def c1218:=mk ⟨1048574,40,[(2,1),(524287,1)],3,1000,1⟩ [c1100,c1217] (by decide +kernel)
def c1219:=mk ⟨1048576,39,[(2,20)],2,0,19017015013011009007005003001⟩ [c1101] (by decide +kernel)
def c1220:=mk ⟨1048577,39,[(17,1),(61681,1)],2,0,7⟩ [] (by decide +kernel)
def c1221:=mk ⟨1049058,39,[(2,1),(3,3),(19427,1)],2,0,10007004001008005002⟩ [c504,c617,c693,c804,c884,c1010,c1102] (by decide +kernel)
def c1222:=mk ⟨1050628,39,[(2,2),(262657,1)],2,0,3001⟩ [c1104] (by decide +kernel)
def c1223:=mk ⟨1051965,39,[(3,2),(5,1),(97,1),(241,1)],2,0,10018005007015018002017004012015⟩ [c805,c1011] (by decide +kernel)
def c1224:=mk ⟨1052415,39,[(3,2),(5,1),(7,1),(13,1),(257,1)],2,0,15017010018011012005012014007015008009018002016009011004012005006015⟩ [c806,c1012] (by decide +kernel)
def c1225:=mk ⟨1052688,39,[(2,4),(3,1),(7,1),(13,1),(241,1)],2,0,15017010012014007014015008018011012005012013006016009010018003017010011004014007008017001015008009018002012005006015⟩ [c886,c1013,c1105] (by decide +kernel)
def c1226:=mk ⟨1052929,39,[(17,1),(241,1),(257,1)],2,0,7015015⟩ [] (by decide +kernel)
def c1227:=mk ⟨1055793,39,[(3,1),(351931,1)],2,0,2⟩ [c1014] (by decide +kernel)
def c1228:=mk ⟨1056832,39,[(2,6),(7,2),(337,1)],2,0,16011014009018012007016011005014009003012007017001010005015⟩ [c1106] (by decide +kernel)
def c1229:=mk ⟨1061067,39,[(3,1),(7,1),(50527,1)],2,0,8002005⟩ [c1016] (by decide +kernel)
def c1230:=mk ⟨1061241,39,[(3,1),(353747,1)],2,0,2⟩ [c1017] (by decide +kernel)
def c1231:=mk ⟨1082401,40,[(601,1),(1801,1)],2,0,18⟩ [] (by decide +kernel)
def c1232:=mk ⟨1109777,40,[(17,1),(97,1),(673,1)],2,0,8013018⟩ [] (by decide +kernel)
def c1233:=mk ⟨1114180,40,[(2,2),(5,1),(17,1),(29,1),(113,1)],2,0,16018008012013017003015016006019010012015001013014018004017008010013⟩ [c1,c5,c671,c789,c928,c959,c1110] (by decide +kernel)
def c1234:=mk ⟨1118481,40,[(3,1),(7,1),(13,1),(17,1),(241,1)],2,0,16016008018010011018002013013005015007008015⟩ [c659,c853,c1021] (by decide +kernel)
def c1235:=mk ⟨1121805,40,[(3,2),(5,1),(97,1),(257,1)],2,0,10019005007016019002017004013016⟩ [c550,c733,c810,c931,c1022] (by decide +kernel)
def c1236:=mk ⟨1135351,40,[(7,1),(241,1),(673,1)],2,0,5015018⟩ [c855] (by decide +kernel)
def c1237:=mk ⟨1145257,40,[(103,1),(11119,1)],2,0,13⟩ [] (by decide +kernel)
def c1238:=mk ⟨1152083,40,[(29,1),(39727,1)],2,0,9⟩ [] (by decide +kernel)
def c1239:=mk ⟨1165620,40,[(2,2),(3,1),(5,1),(19427,1)],2,0,11006008003009004006001007002004⟩ [c504,c617,c693,c739,c765,c804,c898,c938,c965,c1025,c1114] (by decide +kernel)
def c1240:=mk ⟨1187767,40,[(7,1),(169681,1)],2,0,5⟩ [c868] (by decide +kernel)
def c1241:=mk ⟨1192227,40,[(3,1),(17,1),(97,1),(241,1)],2,0,11016018002008013015⟩ [c1029] (by decide +kernel)
def c1242:=mk ⟨1192737,40,[(3,1),(7,1),(13,1),(17,1),(257,1)],2,0,16016008018010011018002013013005015007008015⟩ [c681,c869,c1030] (by decide +kernel)
def c1243:=mk ⟨1197743,40,[(1197743,1)],2,0,0⟩ [] (by decide +kernel)
def c1244:=mk ⟨1201305,40,[(3,1),(5,1),(7,1),(17,1),(673,1)],2,0,13015007016008011002018010012004013005008018⟩ [c683,c873,c1031] (by decide +kernel)
def c1245:=mk ⟨1210727,40,[(7,1),(257,1),(673,1)],2,0,5015018⟩ [c876] (by decide +kernel)
def c1246:=mk ⟨1212846,40,[(2,1),(3,1),(19,1),(10639,1)],2,0,13004010001011002008⟩ [c908,c1033,c1116] (by decide +kernel)
def c1247:=mk ⟨1212847,41,[(1212847,1)],3,1000,0⟩ [c1246] (by decide +kernel)
def c1248:=mk ⟨1219834,40,[(2,1),(7,1),(11,1),(89,2)],2,0,14007009014001012018005019007012⟩ [c878,c1117] (by decide +kernel)
def c1249:=mk ⟨1219835,41,[(5,1),(17,1),(113,1),(127,1)],3,1000,13019019004008014014⟩ [c16,c24,c82,c88,c722,c941,c1248] (by decide +kernel)
def c1250:=mk ⟨1220954,40,[(2,1),(7,1),(87211,1)],2,0,7001005⟩ [c879,c1119] (by decide +kernel)
def c1251:=mk ⟨1223336,40,[(2,3),(29,1),(5273,1)],2,0,15005013003011001009⟩ [c842,c968,c1120] (by decide +kernel)
def c1252:=mk ⟨1234186,40,[(2,1),(43,1),(113,1),(127,1)],2,0,12015015001010013013⟩ [c1125] (by decide +kernel)
def c1253:=mk ⟨1239044,40,[(2,2),(157,1),(1973,1)],2,0,18003016001014⟩ [c973,c1126] (by decide +kernel)
def c1254:=mk ⟨1239045,41,[(3,1),(5,1),(17,1),(43,1),(113,1)],3,1000,16019007011014017002013016018004019008011014⟩ [c16,c36,c54,c89,c542,c725,c749,c943,c1035,c1253] (by decide +kernel)
def c1255:=mk ⟨1248536,40,[(2,3),(239,1),(653,1)],2,0,5019003017001015018⟩ [c846,c974,c1127] (by decide +kernel)
def c1256:=mk ⟨1248537,41,[(3,1),(29,1),(113,1),(127,1)],3,1000,13017017002010014014⟩ [c1,c11,c16,c24,c54,c61,c1037,c1255] (by decide +kernel)
def c1257:=mk ⟨1252220,40,[(2,2),(5,1),(17,1),(29,1),(127,1)],2,0,16018008012013017003014016006019010011015001012014018004017008009013⟩ [c976,c1128] (by decide +kernel)
def c1258:=mk ⟨1256306,40,[(2,1),(23,1),(31,1),(881,1)],2,0,10011001018009009019⟩ [c1130] (by decide +kernel)
def c1259:=mk ⟨1266205,40,[(5,1),(157,1),(1613,1)],2,0,18004014⟩ [] (by decide +kernel)
def c1260:=mk ⟨1271379,40,[(3,1),(17,1),(97,1),(257,1)],2,0,11016018002008013015⟩ [c1041] (by decide +kernel)
def c1261:=mk ⟨1282335,40,[(3,1),(5,1),(53,1),(1613,1)],2,0,18007014002015004011⟩ [c1043] (by decide +kernel)
def c1262:=mk ⟨1285987,40,[(157,1),(8191,1)],2,0,14⟩ [] (by decide +kernel)
def c1263:=mk ⟨1286301,40,[(3,1),(157,1),(2731,1)],2,0,17002014⟩ [c1044] (by decide +kernel)
def c1264:=mk ⟨1290555,40,[(3,2),(5,1),(7,1),(17,1),(241,1)],2,0,16018010019011014005013015007016008011018002018010012004013005008015⟩ [c828,c1045] (by decide +kernel)
def c1265:=mk ⟨1300677,40,[(3,1),(7,1),(241,1),(257,1)],2,0,8018018002005015015⟩ [c1047] (by decide +kernel)
def c1266:=mk ⟨1302368,40,[(2,5),(40699,1)],2,0,9007005003001⟩ [c856,c985,c1133] (by decide +kernel)
def c1267:=mk ⟨1302369,41,[(3,1),(53,1),(8191,1)],3,1000,15002012⟩ [c4,c29,c1049,c1266] (by decide +kernel)
def c1268:=mk ⟨1315860,40,[(2,2),(3,1),(5,1),(7,1),(13,1),(241,1)],2,0,16018011019012014006013015008016009011019003015016009017010012004019012013006014007009017001013014007015008010018002017010011004012005007015⟩ [c786,c924,c988,c1052,c1134] (by decide +kernel)
def c1269:=mk ⟨1330826,40,[(2,1),(7,1),(23,1),(4133,1)],2,0,16007010001014005009⟩ [c1135] (by decide +kernel)
def c1270:=mk ⟨1331826,40,[(2,1),(3,1),(67,1),(3313,1)],2,0,16004013001014002011⟩ [c927,c1054,c1136] (by decide +kernel)
def c1271:=mk ⟨1338597,40,[(3,2),(13,1),(17,1),(673,1)],2,0,13014005018010011002015007008018⟩ [c835,c1055] (by decide +kernel)
def c1272:=mk ⟨1346132,40,[(2,2),(336533,1)],2,0,3001⟩ [c992,c1138] (by decide +kernel)
def c1273:=mk ⟨1346136,40,[(2,3),(3,1),(11,1),(5099,1)],2,0,15008012005013006010003011004008001009002006⟩ [c677,c792,c867,c930,c993,c1056,c1139] (by decide +kernel)
def c1274:=mk ⟨1350531,40,[(3,2),(7,1),(13,1),(17,1),(97,1)],2,0,18019011013013018005015016008018010010015002012013018005015007007012⟩ [c837,c1057] (by decide +kernel)
def c1275:=mk ⟨1355755,40,[(5,1),(397,1),(683,1)],2,0,4016018⟩ [] (by decide +kernel)
def c1276:=mk ⟨1356153,40,[(3,1),(251,1),(1801,1)],2,0,18002015⟩ [c1058] (by decide +kernel)
def c1277:=mk ⟨1370901,40,[(3,1),(7,1),(97,1),(673,1)],2,0,8015002018005012018⟩ [c1061] (by decide +kernel)
def c1278:=mk ⟨1373573,40,[(79,1),(17387,1)],2,0,12⟩ [] (by decide +kernel)
def c1279:=mk ⟨1376235,40,[(3,2),(5,1),(7,1),(17,1),(257,1)],2,0,16018010019011013005013015007016008010018002017010012004013005007015⟩ [c841,c1063] (by decide +kernel)
def c1280:=mk ⟨1378949,40,[(11,1),(13,1),(9643,1)],2,0,13006007⟩ [] (by decide +kernel)
def c1281:=mk ⟨1381391,40,[(11,1),(31,1),(4051,1)],2,0,16006009⟩ [] (by decide +kernel)
def c1282:=mk ⟨1382500,40,[(2,2),(5,4),(7,1),(79,1)],2,0,17018012013008009016003015016010011018006019007014001017018013014009009016004017005012⟩ [c1003,c1140] (by decide +kernel)
def c1283:=mk ⟨1392554,40,[(2,1),(149,1),(4673,1)],2,0,15001013⟩ [c1141] (by decide +kernel)
def c1284:=mk ⟨1392555,41,[(3,1),(5,1),(17,1),(43,1),(127,1)],3,1000,16019007011014017002013016018004019008011014⟩ [c24,c36,c61,c89,c762,c957,c1066,c1283] (by decide +kernel)
def c1285:=mk ⟨1398101,40,[(23,1),(89,1),(683,1)],2,0,8012018⟩ [] (by decide +kernel)
def c1286:=mk ⟨1405635,40,[(3,1),(5,1),(7,1),(11,1),(1217,1)],2,0,19012014007015008009002016009011004012005006⟩ [c1067] (by decide +kernel)
def c1287:=mk ⟨1409110,40,[(2,1),(5,1),(29,1),(43,1),(113,1)],2,0,15016019006011012015001013015017004009010013⟩ [c1146] (by decide +kernel)
def c1288:=mk ⟨1414988,40,[(2,2),(353747,1)],2,0,3001⟩ [c1017,c1148] (by decide +kernel)
def c1289:=mk ⟨1427953,40,[(31,1),(73,1),(631,1)],2,0,9012017⟩ [] (by decide +kernel)
def c1290:=mk ⟨1437292,40,[(2,2),(359323,1)],2,0,3001⟩ [] (by decide +kernel)
def c1291:=mk ⟨1443179,40,[(683,1),(2113,1)],2,0,18⟩ [] (by decide +kernel)
def c1292:=mk ⟨1447430,40,[(2,1),(5,1),(53,1),(2731,1)],2,0,17006012001015004010⟩ [] (by decide +kernel)
def c1293:=mk ⟨1459737,40,[(3,2),(241,1),(673,1)],2,0,5018002015018⟩ [c855,c1072] (by decide +kernel)
def c1294:=mk ⟨1460210,40,[(2,1),(5,1),(146021,1)],2,0,6001004⟩ [] (by decide +kernel)
def c1295:=mk ⟨1460211,41,[(3,1),(233,1),(2089,1)],3,1000,19002016⟩ [c41,c100,c1074,c1294] (by decide +kernel)
def c1296:=mk ⟨1463802,40,[(2,1),(3,1),(17,1),(113,1),(127,1)],2,0,12018018004009015015001010016016002007013013⟩ [c1075] (by decide +kernel)
def c1297:=mk ⟨1467328,40,[(2,6),(101,1),(227,1)],2,0,11009007018005016018003014016001012015⟩ [] (by decide +kernel)
def c1298:=mk ⟨1472751,40,[(3,2),(7,1),(97,1),(241,1)],2,0,11018005008015018002018005012015⟩ [c858,c1076] (by decide +kernel)
def c1299:=mk ⟨1487330,40,[(2,1),(5,1),(13,1),(17,1),(673,1)],2,0,13014006016009009001019011012004014007007017⟩ [] (by decide +kernel)
def c1300:=mk ⟨1491308,40,[(2,2),(7,1),(13,1),(17,1),(241,1)],2,0,16016009018010011018003014015007016009009016001012013005014007007015⟩ [] (by decide +kernel)
def c1301:=mk ⟨1495740,40,[(2,2),(3,1),(5,1),(97,1),(257,1)],2,0,11019006008016019003009017004018006014017001007015018002016004012015⟩ [c1079] (by decide +kernel)
def c1302:=mk ⟨1500590,40,[(2,1),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,18019011013013018006014015007016009009014001016017009019011012016004012013017005014007007012⟩ [] (by decide +kernel)
def c1303:=mk ⟨1516294,40,[(2,1),(13,1),(29,1),(2011,1)],2,0,18009011001016007009⟩ [] (by decide +kernel)
def c1304:=mk ⟨1516584,40,[(2,3),(3,1),(29,1),(2179,1)],2,0,18008015005016006013003014004011001012002009⟩ [c1081] (by decide +kernel)
def c1305:=mk ⟨1519446,40,[(2,1),(3,1),(157,1),(1613,1)],2,0,18004015001016002013⟩ [c1082] (by decide +kernel)
def c1306:=mk ⟨1519505,40,[(5,1),(13,1),(97,1),(241,1)],2,0,11016019004007012015⟩ [] (by decide +kernel)
def c1307:=mk ⟨1525201,40,[(101,1),(15101,1)],2,0,12⟩ [] (by decide +kernel)
def c1308:=mk ⟨1536111,40,[(3,3),(56893,1)],2,0,8005002⟩ [c682,c870,c1085] (by decide +kernel)
def c1309:=mk ⟨1541993,40,[(547,1),(2819,1)],2,0,17⟩ [] (by decide +kernel)
def c1310:=mk ⟨1541994,41,[(2,1),(3,1),(233,1),(1103,1)],3,1000,4017001018002015020⟩ [c948,c1089,c1156,c1309] (by decide +kernel)
def c1311:=mk ⟨1542732,40,[(2,2),(3,1),(59,1),(2179,1)],2,0,18006015003016004013001014002011⟩ [c1090] (by decide +kernel)
def c1312:=mk ⟨1545102,40,[(2,1),(3,3),(13,1),(31,1),(71,1)],2,0,17010014017007011014016004018008011013001015018008012015017005019009012014002016019006009011⟩ [c684,c874,c1092] (by decide +kernel)
def c1313:=mk ⟨1545103,41,[(7,1),(103,1),(2143,1)],3,1000,19005013⟩ [c105,c926,c1312] (by decide +kernel)
def c1314:=mk ⟨1556649,40,[(3,2),(257,1),(673,1)],2,0,5018002015017⟩ [c876,c1094] (by decide +kernel)
def c1315:=mk ⟨1560671,40,[(7,1),(222953,1)],2,0,5⟩ [] (by decide +kernel)
def c1316:=mk ⟨1569798,40,[(2,1),(3,2),(87211,1)],2,0,7004001005002⟩ [c879,c1096] (by decide +kernel)
def c1317:=mk ⟨1570527,40,[(3,2),(7,1),(97,1),(257,1)],2,0,11018005008015018002017005012015⟩ [c880,c1097] (by decide +kernel)
def c1318:=mk ⟨1572858,40,[(2,1),(3,4),(7,1),(19,1),(73,1)],2,0,19013016019010013016007018010013016004015019007010013001017011014017008019011014017005016008011014002013017005008011⟩ [c503,c692,c882,c1099] (by decide +kernel)
def c1319:=mk ⟨1575942,40,[(2,1),(3,1),(262657,1)],2,0,4001002⟩ [c1104] (by decide +kernel)
def c1320:=mk ⟨1579032,40,[(2,3),(3,2),(7,1),(13,1),(241,1)],2,0,16018011013015008018010012005015016009019012013006016009010018003013014007017010011004014007008016001018011012005015008009018002012005006015⟩ [c886,c1105] (by decide +kernel)
def c1321:=mk ⟨1583689,40,[(1583689,1)],2,0,0⟩ [] (by decide +kernel)
def c1322:=mk ⟨1583690,41,[(2,1),(5,1),(29,1),(43,1),(127,1)],3,1000,16017006011013016001014015018004020010011014⟩ [c1,c24,c49,c851,c978,c1161,c1321] (by decide +kernel)
def c1323:=mk ⟨1589636,40,[(2,2),(17,1),(97,1),(241,1)],2,0,11016018003009014016001007012014⟩ [] (by decide +kernel)
def c1324:=mk ⟨1590316,40,[(2,2),(7,1),(13,1),(17,1),(257,1)],2,0,16016009018010011018003014014007016008009016001012012005014006007015⟩ [] (by decide +kernel)
def c1325:=mk ⟨1652060,41,[(2,2),(5,1),(17,1),(43,1),(113,1)],2,0,16019008012014017003014017019006010013015001013015017004018008011013⟩ [c861,c989,c1035,c1166] (by decide +kernel)
def c1326:=mk ⟨1657009,41,[(19,1),(87211,1)],2,0,8⟩ [] (by decide +kernel)
def c1327:=mk ⟨1659361,41,[(11,1),(251,1),(601,1)],2,0,7015018⟩ [] (by decide +kernel)
def c1328:=mk ⟨1664716,41,[(2,2),(29,1),(113,1),(127,1)],2,0,13017017003011015016001010013014⟩ [c1,c24,c49,c1037,c1167] (by decide +kernel)
def c1329:=mk ⟨1671270,41,[(2,1),(3,1),(5,1),(17,1),(29,1),(113,1)],2,0,17019009013014018004014016020006019010011015001016017007011013016002013014018004017008010013⟩ [c1,c11,c671,c789,c864,c959,c990,c1110,c1169] (by decide +kernel)
def c1330:=mk ⟨1728125,41,[(5,5),(7,1),(79,1)],2,0,18019013014009010017004017005012⟩ [c1003] (by decide +kernel)
def c1331:=mk ⟨1736492,41,[(2,2),(53,1),(8191,1)],2,0,15003013001011⟩ [c1049,c1174] (by decide +kernel)
def c1332:=mk ⟨1748430,41,[(2,1),(3,2),(5,1),(19427,1)],2,0,12007009004006001010005007002004⟩ [c504,c617,c693,c765,c804,c884,c898,c965,c1010,c1114,c1177] (by decide +kernel)
def c1333:=mk ⟨1754480,41,[(2,4),(5,1),(7,1),(13,1),(241,1)],2,0,17019012013015007016017010018011013005014015008016009011019003019012013006014007009017001017010011020004013005007015⟩ [c786,c886,c924,c1013,c1052,c1178] (by decide +kernel)
def c1334:=mk ⟨1796615,41,[(5,1),(359323,1)],2,0,4⟩ [] (by decide +kernel)
def c1335:=mk ⟨1803406,41,[(2,1),(11,1),(81973,1)],2,0,8001007⟩ [c1180] (by decide +kernel)
def c1336:=mk ⟨1803407,42,[(23,1),(89,1),(881,1)],3,1000,10013020⟩ [c0,c116,c1335] (by decide +kernel)
def c1337:=mk ⟨1829752,41,[(2,3),(439,1),(521,1)],2,0,5003019019001017017⟩ [c935,c1062,c1182] (by decide +kernel)
def c1338:=mk ⟨1831430,41,[(2,1),(5,1),(373,1),(491,1)],2,0,6018019001004016017⟩ [c1183] (by decide +kernel)
def c1339:=mk ⟨1831431,42,[(3,1),(7,1),(87211,1)],3,1000,8002005⟩ [c756,c950,c1119,c1338] (by decide +kernel)
def c1340:=mk ⟨1835004,41,[(2,2),(3,1),(29,1),(5273,1)],2,0,16006013003014004011001012002009⟩ [c842,c968,c1064,c1120,c1185] (by decide +kernel)
def c1341:=mk ⟨1838598,41,[(2,1),(3,1),(181,1),(1693,1)],2,0,19004016001017002014⟩ [c970,c1121,c1187] (by decide +kernel)
def c1342:=mk ⟨1838599,42,[(7,1),(262657,1)],3,1000,5⟩ [c952,c1341] (by decide +kernel)
def c1343:=mk ⟨1842423,41,[(3,1),(11,1),(31,1),(1801,1)],2,0,19010012002016007009⟩ [c1122] (by decide +kernel)
def c1344:=mk ⟨1851278,41,[(2,1),(11,1),(13,1),(6473,1)],2,0,16008009001014007007⟩ [c1188] (by decide +kernel)
def c1345:=mk ⟨1851279,42,[(3,1),(43,1),(113,1),(127,1)],3,1000,14017017002011014014⟩ [c16,c24,c54,c61,c1125,c1344] (by decide +kernel)
def c1346:=mk ⟨1856740,41,[(2,2),(5,1),(17,1),(43,1),(127,1)],2,0,16019008011014017003014017019006010012015001012015017004018008010013⟩ [c1066,c1189] (by decide +kernel)
def c1347:=mk ⟨1864135,41,[(5,1),(7,1),(13,1),(17,1),(241,1)],2,0,17017010019011012019004012013005015007008015⟩ [] (by decide +kernel)
def c1348:=mk ⟨1878330,41,[(2,1),(3,1),(5,1),(17,1),(29,1),(127,1)],2,0,17019009013014018004014016020006019010011015001015017007011012016002012014018004017008009013⟩ [c976,c1128,c1193] (by decide +kernel)
def c1349:=mk ⟨1973790,41,[(2,1),(3,2),(5,1),(7,1),(13,1),(241,1)],2,0,17019012013015007014016009017010012004019011013006014007009017001016017010018011013005020013014007015008010018002017010011019004012005007015⟩ [c786,c924,c988,c1134,c1203] (by decide +kernel)
def c1350:=mk ⟨1987045,41,[(5,1),(17,1),(97,1),(241,1)],2,0,12017019004008012015⟩ [] (by decide +kernel)
def c1351:=mk ⟨1987895,41,[(5,1),(7,1),(13,1),(17,1),(257,1)],2,0,17017010019011012019004012013005014007008015⟩ [] (by decide +kernel)
def c1352:=mk ⟨1996239,41,[(3,1),(7,1),(23,1),(4133,1)],2,0,17008011002014005008⟩ [c1135] (by decide +kernel)
def c1353:=mk ⟨2033602,41,[(2,1),(251,1),(4051,1)],2,0,17001015⟩ [c1208] (by decide +kernel)
def c1354:=mk ⟨2080894,41,[(2,1),(1040447,1)],2,0,1⟩ [c1211] (by decide +kernel)
def c1355:=mk ⟨2080895,42,[(5,1),(29,1),(113,1),(127,1)],3,1000,14018018004010014014⟩ [c1,c16,c24,c1037,c1354] (by decide +kernel)
def c1356:=mk ⟨2086930,41,[(2,1),(5,1),(181,1),(1153,1)],2,0,6016001018004014019⟩ [c1213] (by decide +kernel)
def c1357:=mk ⟨2093064,41,[(2,3),(3,1),(87211,1)],2,0,8005006003004001002⟩ [c879,c1006,c1096,c1142,c1214] (by decide +kernel)
def c1358:=mk ⟨2097151,41,[(7,2),(127,1),(337,1)],2,0,10018005013016⟩ [] (by decide +kernel)
def c1359:=mk ⟨2097152,41,[(2,21)],2,0,19017015013011009007005003001⟩ [c1101,c1219] (by decide +kernel)
def c1360:=mk ⟨2098116,41,[(2,2),(3,3),(19427,1)],2,0,12009006003010007004001008005002⟩ [c504,c617,c693,c739,c804,c884,c938,c1010,c1102,c1144,c1221] (by decide +kernel)
def c1361:=mk ⟨2099863,41,[(2099863,1)],2,0,0⟩ [] (by decide +kernel)
def c1362:=mk ⟨2101256,41,[(2,3),(262657,1)],2,0,5003001⟩ [c1104,c1222] (by decide +kernel)
def c1363:=mk ⟨2108509,41,[(13,1),(241,1),(673,1)],2,0,7015017⟩ [] (by decide +kernel)
def c1364:=mk ⟨2113664,41,[(2,7),(7,2),(337,1)],2,0,18013016011014009018013007016011005014009019003012007017001010005016⟩ [c1106,c1228] (by decide +kernel)
def c1365:=mk ⟨2113665,42,[(3,1),(5,1),(29,1),(43,1),(113,1)],3,1000,17018007013014017002014015018004020010011014⟩ [c1,c11,c16,c54,c826,c1040,c1146,c1364] (by decide +kernel)
def c1366:=mk ⟨2118965,41,[(5,1),(17,1),(97,1),(257,1)],2,0,12017019004007012015⟩ [] (by decide +kernel)
def c1367:=mk ⟨2122134,41,[(2,1),(3,1),(7,1),(50527,1)],2,0,10004007001008002005⟩ [c1016,c1147,c1229] (by decide +kernel)
def c1368:=mk ⟨2122482,41,[(2,1),(3,1),(353747,1)],2,0,4001002⟩ [c1017,c1148,c1230] (by decide +kernel)
def c1369:=mk ⟨2143835,42,[(5,1),(157,1),(2731,1)],2,0,19004014⟩ [c1044] (by decide +kernel)
def c1370:=mk ⟨2170615,42,[(5,1),(53,1),(8191,1)],2,0,16004011⟩ [c1049] (by decide +kernel)
def c1371:=mk ⟨2171145,42,[(3,1),(5,1),(53,1),(2731,1)],2,0,19007014002016004011⟩ [c831,c1051,c1149] (by decide +kernel)
def c1372:=mk ⟨2230995,42,[(3,1),(5,1),(13,1),(17,1),(673,1)],2,0,15016007018010011002020012013004015007008018⟩ [c683,c835,c873,c1055,c1152] (by decide +kernel)
def c1373:=mk ⟨2248493,42,[(13,1),(257,1),(673,1)],2,0,7016018⟩ [c876] (by decide +kernel)
def c1374:=mk ⟨2250885,42,[(3,1),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,20013015015020007016017008018010011016002017018010020012012017004013014018005015020007008013⟩ [c20,c59,c689,c780,c837,c877,c981,c1057,c1153] (by decide +kernel)
def c1375:=mk ⟨2268539,42,[(7,1),(13,1),(97,1),(257,1)],2,0,13018005020007013015⟩ [c880,c983] (by decide +kernel)
def c1376:=mk ⟨2275183,42,[(23,1),(31,1),(3191,1)],2,0,18009010⟩ [c2] (by decide +kernel)
def c1377:=mk ⟨2284835,42,[(5,1),(7,1),(97,1),(673,1)],2,0,10017004018005013018⟩ [c986,c1061] (by decide +kernel)
def c1378:=mk ⟨2304166,42,[(2,1),(29,1),(39727,1)],2,0,11001009⟩ [c1238] (by decide +kernel)
def c1379:=mk ⟨2304167,43,[(1103,1),(2089,1)],3,1000,21⟩ [c132,c1378] (by decide +kernel)
def c1380:=mk ⟨2354697,42,[(3,3),(87211,1)],2,0,8005002⟩ [c756,c950,c1157] (by decide +kernel)
def c1381:=mk ⟨2363913,42,[(3,2),(262657,1)],2,0,5002⟩ [c952,c1159] (by decide +kernel)
def c1382:=mk ⟨2375534,42,[(2,1),(7,1),(169681,1)],2,0,7001005⟩ [c868,c994,c1240] (by decide +kernel)
def c1383:=mk ⟨2375535,43,[(3,1),(5,1),(29,1),(43,1),(127,1)],3,1000,17019007013014017002014016019004021010011014⟩ [c1,c11,c24,c36,c61,c88,c89,c138,c307,c329,c470,c487,c494,c668,c851,c1070,c1161,c1382] (by decide +kernel)
def c1384:=mk ⟨2395486,42,[(2,1),(1197743,1)],2,0,1⟩ [c1243] (by decide +kernel)
def c1385:=mk ⟨2395487,43,[(17,1),(29,1),(43,1),(113,1)],3,1000,18019008021010011014⟩ [c1,c16,c74,c138,c671,c826,c1384] (by decide +kernel)
def c1386:=mk ⟨2396745,42,[(3,2),(5,1),(13,1),(17,1),(241,1)],2,0,18018010013014005015015007018010011018002020012012020004015007008015⟩ [c659,c853,c954,c1071,c1162] (by decide +kernel)
def c1387:=mk ⟨2415543,42,[(3,1),(13,1),(241,1),(257,1)],2,0,10018018002007015015⟩ [c1163] (by decide +kernel)
def c1388:=mk ⟨2425694,42,[(2,1),(1212847,1)],2,0,1⟩ [c1247] (by decide +kernel)
def c1389:=mk ⟨2430679,42,[(31,1),(89,1),(881,1)],2,0,10012019⟩ [c2] (by decide +kernel)
def c1390:=mk ⟨2432895,42,[(3,1),(5,1),(241,1),(673,1)],2,0,7018002020004015018⟩ [c855,c1072,c1164] (by decide +kernel)
def c1391:=mk ⟨2434651,42,[(601,1),(4051,1)],2,0,18⟩ [] (by decide +kernel)
def c1392:=mk ⟨2439670,42,[(2,1),(5,1),(17,1),(113,1),(127,1)],2,0,14020020006010015015001012018018004008013014⟩ [c24,c1075,c1249] (by decide +kernel)
def c1393:=mk ⟨2441908,42,[(2,2),(7,1),(87211,1)],2,0,9003007001005⟩ [c879,c1006,c1119,c1250] (by decide +kernel)
def c1394:=mk ⟨2454585,42,[(3,1),(5,1),(7,1),(97,1),(241,1)],2,0,13020007008016018002010017020004018005013015⟩ [c805,c858,c1011,c1076,c1165] (by decide +kernel)
def c1395:=mk ⟨2468372,42,[(2,2),(43,1),(113,1),(127,1)],2,0,14017017003012015015001011013014⟩ [c24,c1125,c1252] (by decide +kernel)
def c1396:=mk ⟨2478090,42,[(2,1),(3,1),(5,1),(17,1),(43,1),(113,1)],2,0,17020009013015018004014017019006020010012015001015018007011014016002012015017004018008011013⟩ [c861,c1035,c1078,c1166,c1254] (by decide +kernel)
def c1397:=mk ⟨2497074,42,[(2,1),(3,1),(29,1),(113,1),(127,1)],2,0,14018018004011015015001012016017002009013014⟩ [c24,c61,c1037,c1167,c1256] (by decide +kernel)
def c1398:=mk ⟨2545959,42,[(3,1),(13,1),(97,1),(673,1)],2,0,10016002020007013018⟩ [c1171] (by decide +kernel)
def c1399:=mk ⟨2555865,42,[(3,2),(5,1),(13,1),(17,1),(257,1)],2,0,18018010013014005015015007018010011018002019012012020004015007008015⟩ [c681,c869,c961,c1084,c1172] (by decide +kernel)
def c1400:=mk ⟨2594415,42,[(3,1),(5,1),(257,1),(673,1)],2,0,7018002020004015018⟩ [c876,c1094,c1173] (by decide +kernel)
def c1401:=mk ⟨2604738,42,[(2,1),(3,1),(53,1),(8191,1)],2,0,16004013001014002011⟩ [c1049,c1174,c1267] (by decide +kernel)
def c1402:=mk ⟨2617545,42,[(3,1),(5,1),(7,1),(97,1),(257,1)],2,0,13020007008015018002010017020004018005012015⟩ [c880,c1097,c1176] (by decide +kernel)
def c1403:=mk ⟨2622645,42,[(3,3),(5,1),(19427,1)],2,0,13008010005007002004⟩ [c504,c693,c765,c884,c965,c1102,c1177] (by decide +kernel)
def c1404:=mk ⟨2631720,42,[(2,3),(3,1),(5,1),(7,1),(13,1),(241,1)],2,0,18020013014016008015017010018011013005017018011019012014006014015008016009011019003015016009017010012020004019012013006014007009017001020013014007015008010018002017010011020004012005007015⟩ [c786,c886,c924,c988,c1052,c1105,c1134,c1178,c1268] (by decide +kernel)
def c1405:=mk ⟨2653141,42,[(19,1),(311,1),(449,1)],2,0,8016017⟩ [] (by decide +kernel)
def c1406:=mk ⟨2692264,42,[(2,3),(336533,1)],2,0,5003001⟩ [c992,c1138,c1272] (by decide +kernel)
def c1407:=mk ⟨2692272,42,[(2,4),(3,1),(11,1),(5099,1)],2,0,17010014007015008012005013006010003011004008001009002006⟩ [c677,c792,c867,c930,c993,c1056,c1139,c1179,c1273] (by decide +kernel)
def c1408:=mk ⟨2692273,43,[(17,1),(29,1),(43,1),(127,1)],3,1000,18019008021010011014⟩ [c1,c24,c74,c138,c851,c1407] (by decide +kernel)
def c1409:=mk ⟨2735109,42,[(3,2),(13,1),(97,1),(241,1)],2,0,13018005010015018002020007012015⟩ [c966,c1181] (by decide +kernel)
def c1410:=mk ⟨2747146,42,[(2,1),(79,1),(17387,1)],2,0,14001012⟩ [c1278] (by decide +kernel)
def c1411:=mk ⟨2755935,42,[(3,2),(5,1),(7,1),(13,1),(673,1)],2,0,16017010018011013005020013014007015008010002017010011004012005007018⟩ [c969,c1186] (by decide +kernel)
def c1412:=mk ⟨2757281,42,[(17,1),(241,1),(673,1)],2,0,8015018⟩ [] (by decide +kernel)
def c1413:=mk ⟨2757898,42,[(2,1),(11,1),(13,1),(9643,1)],2,0,15008009001014006007⟩ [c1280] (by decide +kernel)
def c1414:=mk ⟨2781863,42,[(7,1),(17,1),(97,1),(241,1)],2,0,13018005020008012015⟩ [] (by decide +kernel)
def c1415:=mk ⟨2785110,42,[(2,1),(3,1),(5,1),(17,1),(43,1),(127,1)],2,0,17020009012015018004014017019006020009012015001015018007011013016002012015017004018008010013⟩ [c1066,c1189,c1284] (by decide +kernel)
def c1416:=mk ⟨2787165,42,[(3,2),(5,1),(241,1),(257,1)],2,0,10005007018018002019020004015015⟩ [c972,c1190] (by decide +kernel)
def c1417:=mk ⟨2796203,42,[(2796203,1)],2,0,0⟩ [] (by decide +kernel)
def c1418:=mk ⟨2811270,42,[(2,1),(3,1),(5,1),(7,1),(11,1),(1217,1)],2,0,14016009017010011004018011013006014007008001019012014007015008009002016009011004012005006019⟩ [c1067,c1191,c1286] (by decide +kernel)
def c1419:=mk ⟨2811271,43,[(881,1),(3191,1)],3,1000,19⟩ [c1418] (by decide +kernel)
def c1420:=mk ⟨2818220,42,[(2,2),(5,1),(29,1),(43,1),(113,1)],2,0,17018008013014017003015017019006011012015001014015017004019009010013⟩ [c1146,c1287] (by decide +kernel)
def c1421:=mk ⟨2820855,42,[(3,1),(5,1),(89,1),(2113,1)],2,0,20007015002017004012⟩ [c1194] (by decide +kernel)
def c1422:=mk ⟨2829976,42,[(2,3),(353747,1)],2,0,5003001⟩ [c1017,c1148,c1288] (by decide +kernel)
def c1423:=mk ⟨2894860,42,[(2,2),(5,1),(53,1),(2731,1)],2,0,19008014003017006012001015004011⟩ [c1292] (by decide +kernel)
def c1424:=mk ⟨2911115,42,[(5,1),(582223,1)],2,0,4⟩ [] (by decide +kernel)
def c1425:=mk ⟨2916693,42,[(3,2),(13,1),(97,1),(257,1)],2,0,13018005010015018002019007012015⟩ [c983,c1197] (by decide +kernel)
def c1426:=mk ⟨2920422,42,[(2,1),(3,1),(233,1),(2089,1)],2,0,20004017001018002015⟩ [c1074,c1199,c1295] (by decide +kernel)
def c1427:=mk ⟨2934656,42,[(2,7),(101,1),(227,1)],2,0,13011009020007018005016018003014017001012015⟩ [c1297] (by decide +kernel)
def c1428:=mk ⟨2937645,42,[(3,2),(5,1),(97,1),(673,1)],2,0,10018005020007015002017004012018⟩ [c986,c1201] (by decide +kernel)
def c1429:=mk ⟨2940337,42,[(17,1),(257,1),(673,1)],2,0,8015018⟩ [] (by decide +kernel)
def c1430:=mk ⟨2953711,42,[(31,1),(151,1),(631,1)],2,0,9014017⟩ [] (by decide +kernel)
def c1431:=mk ⟨2966551,42,[(7,1),(17,1),(97,1),(257,1)],2,0,13018005020008012015⟩ [] (by decide +kernel)
def c1432:=mk ⟨2974660,42,[(2,2),(5,1),(13,1),(17,1),(673,1)],2,0,15016008018011011003013014006016009009019001019011012004014007008017⟩ [c1299] (by decide +kernel)
def c1433:=mk ⟨2982616,42,[(2,3),(7,1),(13,1),(17,1),(241,1)],2,0,18018011012013005016017009018011011018003014015007016009009017001020012013020005014007008015⟩ [c1300] (by decide +kernel)
def c1434:=mk ⟨3001180,42,[(2,2),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,13015015008016017009018011011016003018019011013014018006014015019007016009009014001016017009019011012017004020012013017005014019007020008012⟩ [c1302] (by decide +kernel)
def c1435:=mk ⟨3032588,42,[(2,2),(13,1),(29,1),(2011,1)],2,0,20011013003018009011001016007009⟩ [c1303] (by decide +kernel)
def c1436:=mk ⟨3033168,42,[(2,4),(3,1),(29,1),(2179,1)],2,0,20010017007018008015005016006013003014004011001012002009⟩ [c1081,c1205,c1304] (by decide +kernel)
def c1437:=mk ⟨3033169,43,[(3033169,1)],3,1000,0⟩ [c1436] (by decide +kernel)
def c1438:=mk ⟨3039010,42,[(2,1),(5,1),(13,1),(97,1),(241,1)],2,0,13018006009014017001011017019004019007012015⟩ [c1306] (by decide +kernel)
def c1439:=mk ⟨3050402,42,[(2,1),(101,1),(15101,1)],2,0,14001012⟩ [c1307] (by decide +kernel)
def c1440:=mk ⟨3050403,43,[(3,1),(251,1),(4051,1)],3,1000,19002016⟩ [c47,c109,c1208,c1439] (by decide +kernel)
def c1441:=mk ⟨3085464,42,[(2,3),(3,1),(59,1),(2179,1)],2,0,20008017005018006015003016004013001014002011⟩ [c1090,c1209,c1311] (by decide +kernel)
def c1442:=mk ⟨3085465,43,[(5,1),(43,1),(113,1),(127,1)],3,1000,15018018004011013014⟩ [c24,c1125,c1441] (by decide +kernel)
def c1443:=mk ⟨3090206,42,[(2,1),(7,1),(103,1),(2143,1)],2,0,20007014001018005012⟩ [c1313] (by decide +kernel)
def c1444:=mk ⟨3097529,42,[(37,1),(83717,1)],2,0,9⟩ [] (by decide +kernel)
def c1445:=mk ⟨3121342,42,[(2,1),(7,1),(222953,1)],2,0,7001005⟩ [c1315] (by decide +kernel)
def c1446:=mk ⟨3123393,42,[(3,1),(7,1),(13,1),(17,1),(673,1)],2,0,15016008017009010002020012013005014006007017⟩ [c1212] (by decide +kernel)
def c1447:=mk ⟨3130395,42,[(3,1),(5,1),(181,1),(1153,1)],2,0,7017002018004014019⟩ [c1213] (by decide +kernel)
def c1448:=mk ⟨3139596,42,[(2,2),(3,2),(87211,1)],2,0,9006003007004001005002⟩ [c879,c1006,c1096,c1214,c1316] (by decide +kernel)
def c1449:=mk ⟨3151884,42,[(2,2),(3,1),(262657,1)],2,0,6003004001002⟩ [c1104,c1222,c1319] (by decide +kernel)
def c1450:=mk ⟨3158064,42,[(2,4),(3,2),(7,1),(13,1),(241,1)],2,0,18013015017010020012014007017018011014015008018011012005015016009019012013006016009010018003020013014007017010011020004014007008017001018011012005015008009018002012020005006015⟩ [c886,c1013,c1105,c1225,c1320] (by decide +kernel)
def c1451:=mk ⟨3158787,42,[(3,1),(17,1),(241,1),(257,1)],2,0,10018018002007015015⟩ [c1226] (by decide +kernel)
def c1452:=mk ⟨3167379,42,[(3,2),(351931,1)],2,0,5002⟩ [c1014,c1227] (by decide +kernel)
def c1453:=mk ⟨3167380,43,[(2,2),(5,1),(29,1),(43,1),(127,1)],3,1000,18019008013015018003016017020006012013016001014015018004020010011014⟩ [c1,c5,c24,c49,c77,c851,c978,c1131,c1161,c1322,c1452] (by decide +kernel)
def c1454:=mk ⟨3183201,42,[(3,2),(7,1),(50527,1)],2,0,11005008002005⟩ [c1016,c1229] (by decide +kernel)
def c1455:=mk ⟨3247203,43,[(3,1),(601,1),(1801,1)],2,0,2018021⟩ [c1231] (by decide +kernel)
def c1456:=mk ⟨3329331,43,[(3,1),(17,1),(97,1),(673,1)],2,0,11016002021008013018⟩ [c1232] (by decide +kernel)
def c1457:=mk ⟨3355443,43,[(3,2),(7,1),(13,1),(17,1),(241,1)],2,0,19019011013014005016016008018010011018002021013013021005015007008015⟩ [c659,c853,c1021,c1071,c1234] (by decide +kernel)
def c1458:=mk ⟨3406053,43,[(3,1),(7,1),(241,1),(673,1)],2,0,8018002021005015018⟩ [c855,c1072,c1236] (by decide +kernel)
def c1459:=mk ⟨3456250,43,[(2,1),(5,5),(7,1),(79,1)],2,0,20021015016011012019006019007014001018019013014009010017004018005012⟩ [c1003,c1077,c1140,c1330] (by decide +kernel)
def c1460:=mk ⟨3496860,43,[(2,2),(3,2),(5,1),(19427,1)],2,0,14009011006008003012007009004006001010005007002004⟩ [c504,c617,c693,c739,c765,c804,c884,c898,c938,c965,c1010,c1025,c1114,c1144,c1177,c1239,c1332] (by decide +kernel)
def c1461:=mk ⟨3537521,43,[(13,1),(41,1),(6637,1)],2,0,17007010⟩ [] (by decide +kernel)
def c1462:=mk ⟨3576681,43,[(3,2),(17,1),(97,1),(241,1)],2,0,14019005011016018002021008013015⟩ [c1029,c1241] (by decide +kernel)
def c1463:=mk ⟨3578211,43,[(3,2),(7,1),(13,1),(17,1),(257,1)],2,0,19019011013014005016016008018010011018002020013013021005015007008015⟩ [c681,c869,c1030,c1084,c1242] (by decide +kernel)
def c1464:=mk ⟨3593230,43,[(2,1),(5,1),(359323,1)],2,0,6001004⟩ [c1334] (by decide +kernel)
def c1465:=mk ⟨3603915,43,[(3,2),(5,1),(7,1),(17,1),(673,1)],2,0,16018010019011014005021013015007016008011002018010012004013005008018⟩ [c683,c873,c1031,c1091,c1244] (by decide +kernel)
def c1466:=mk ⟨3606814,43,[(2,1),(23,1),(89,1),(881,1)],2,0,11014021001009012019⟩ [c1336] (by decide +kernel)
def c1467:=mk ⟨3632181,43,[(3,1),(7,1),(257,1),(673,1)],2,0,8018002021005015018⟩ [c876,c1094,c1245] (by decide +kernel)
def c1468:=mk ⟨3659504,43,[(2,4),(439,1),(521,1)],2,0,7005021003019019001017017⟩ [c935,c1062,c1182,c1337] (by decide +kernel)
def c1469:=mk ⟨3659505,44,[(3,1),(5,1),(17,1),(113,1),(127,1)],3,1000,16021021007011017017002013019019004008014014⟩ [c16,c24,c54,c61,c82,c88,c184,c209,c722,c920,c941,c1150,c1249,c1468] (by decide +kernel)
def c1470:=mk ⟨3662862,43,[(2,1),(3,1),(7,1),(87211,1)],2,0,10004007001008002005⟩ [c879,c1096,c1119,c1250,c1339] (by decide +kernel)
def c1471:=mk ⟨3670008,43,[(2,3),(3,1),(29,1),(5273,1)],2,0,18008015005016006013003014004011001012002009⟩ [c842,c968,c1064,c1120,c1185,c1251,c1340] (by decide +kernel)
def c1472:=mk ⟨3670009,44,[(7,1),(524287,1)],3,1000,5⟩ [c1100,c1471] (by decide +kernel)
def c1473:=mk ⟨3677198,43,[(2,1),(7,1),(262657,1)],2,0,7001005⟩ [c1104,c1342] (by decide +kernel)
def c1474:=mk ⟨3702558,43,[(2,1),(3,1),(43,1),(113,1),(127,1)],2,0,15018018004012015015001013016016002010013013⟩ [c1125,c1252,c1345] (by decide +kernel)
def c1475:=mk ⟨3790735,43,[(5,1),(13,1),(29,1),(2011,1)],2,0,21012014004016007009⟩ [] (by decide +kernel)
def c1476:=mk ⟨3798615,43,[(3,1),(5,1),(157,1),(1613,1)],2,0,7017002018004014020⟩ [c1259] (by decide +kernel)
def c1477:=mk ⟨3814137,43,[(3,2),(17,1),(97,1),(257,1)],2,0,14019005011016018002020008013015⟩ [c1041,c1260] (by decide +kernel)
def c1478:=mk ⟨3857961,43,[(3,1),(157,1),(8191,1)],2,0,17002014⟩ [c1262] (by decide +kernel)
def c1479:=mk ⟨3902031,43,[(3,2),(7,1),(241,1),(257,1)],2,0,11005008018018002020021005015015⟩ [c1047,c1265] (by decide +kernel)
def c1480:=mk ⟨3947580,43,[(2,2),(3,2),(5,1),(7,1),(13,1),(241,1)],2,0,19014015017009016018011019012014006021013015008016009011019003018019012020013015007015016009017010012020004019012013006014007009017001016017010018011013005020013014007015008010018002017010011019004012020005007015⟩ [c786,c924,c988,c1052,c1134,c1203,c1268,c1349] (by decide +kernel)
def c1481:=mk ⟨3992478,43,[(2,1),(3,1),(7,1),(23,1),(4133,1)],2,0,19010013004016007010001017008012002014005009⟩ [c1135,c1269,c1352] (by decide +kernel)
def c1482:=mk ⟨4025905,43,[(5,1),(13,1),(241,1),(257,1)],2,0,11019019004007015015⟩ [] (by decide +kernel)
def c1483:=mk ⟨4038409,43,[(23,1),(71,1),(2473,1)],2,0,20009012⟩ [] (by decide +kernel)
def c1484:=mk ⟨4063295,43,[(5,1),(23,1),(89,1),(397,1)],2,0,13016021004009012016⟩ [] (by decide +kernel)
def c1485:=mk ⟨4067204,43,[(2,2),(251,1),(4051,1)],2,0,19003017001015⟩ [c1208,c1353] (by decide +kernel)
def c1486:=mk ⟨4112703,43,[(3,2),(7,1),(97,1),(673,1)],2,0,11018005008015021002018005012018⟩ [c1061,c1277] (by decide +kernel)
def c1487:=mk ⟨4144173,43,[(3,1),(11,1),(31,1),(4051,1)],2,0,19009012002016006009⟩ [c1281] (by decide +kernel)
def c1488:=mk ⟨4161790,43,[(2,1),(5,1),(29,1),(113,1),(127,1)],2,0,15019019006011015015001013017018004009013013⟩ [c1355] (by decide +kernel)
def c1489:=mk ⟨4194304,43,[(2,22)],2,0,21019017015013011009007005003001⟩ [c1101,c1219,c1359] (by decide +kernel)
def c1490:=mk ⟨4194305,43,[(5,1),(397,1),(2113,1)],2,0,21004016⟩ [] (by decide +kernel)
def c1491:=mk ⟨4227330,43,[(2,1),(3,1),(5,1),(29,1),(43,1),(113,1)],2,0,18019009014015018004015016019006011012015001016018020007012013016002013015017004019009010013⟩ [c1146,c1287,c1365] (by decide +kernel)
def c1492:=mk ⟨4243265,43,[(5,1),(13,1),(97,1),(673,1)],2,0,11017004019007012018⟩ [] (by decide +kernel)
def c1493:=mk ⟨4244964,43,[(2,2),(3,1),(353747,1)],2,0,6003004001002⟩ [c1017,c1148,c1230,c1288,c1368] (by decide +kernel)
def c1494:=mk ⟨4287670,43,[(2,1),(5,1),(157,1),(2731,1)],2,0,20006015001018004013⟩ [] (by decide +kernel)
def c1495:=mk ⟨4325311,43,[(23,1),(89,1),(2113,1)],2,0,21008012⟩ [] (by decide +kernel)
def c1496:=mk ⟨4329604,43,[(2,2),(601,1),(1801,1)],2,0,3019001017020⟩ [] (by decide +kernel)
def c1497:=mk ⟨4341230,43,[(2,1),(5,1),(53,1),(8191,1)],2,0,17006012001015004010⟩ [] (by decide +kernel)
def c1498:=mk ⟨4342290,43,[(2,1),(3,1),(5,1),(53,1),(2731,1)],2,0,20009015004017006012001018007013002015004010⟩ [c1292] (by decide +kernel)
def c1499:=mk ⟨4401984,43,[(2,6),(3,1),(101,1),(227,1)],2,0,14011012009010020007008018020005019006016018003017019004014016001015018002012015⟩ [c1297] (by decide +kernel)
def c1500:=mk ⟨4405102,43,[(2,1),(13,1),(169427,1)],2,0,9001007⟩ [] (by decide +kernel)
def c1501:=mk ⟨4405103,44,[(1613,1),(2731,1)],3,1000,21⟩ [c1500] (by decide +kernel)
def c1502:=mk ⟨4439108,43,[(2,2),(17,1),(97,1),(673,1)],2,0,11016003009014019001020007012017⟩ [] (by decide +kernel)
def c1503:=mk ⟨4461990,43,[(2,1),(3,1),(5,1),(13,1),(17,1),(673,1)],2,0,16017009019012012004013014006016009009019001014015007017010010020002019011012004014007007017⟩ [c1299] (by decide +kernel)
def c1504:=mk ⟨4473924,43,[(2,2),(3,1),(7,1),(13,1),(17,1),(241,1)],2,0,19019012013014006016016009018010011018003017018010019012012019004014015007016009009016001015016008017010010018002020012013020005014007007015⟩ [c1300] (by decide +kernel)
def c1505:=mk ⟨4491538,43,[(2,1),(53,1),(42373,1)],2,0,12001010⟩ [] (by decide +kernel)
def c1506:=mk ⟨4493632,43,[(2,6),(11,1),(13,1),(491,1)],2,0,18018011016016009014014007019012012005017010010020003015008009018001013006007016⟩ [] (by decide +kernel)
def c1507:=mk ⟨4496986,43,[(2,1),(13,1),(257,1),(673,1)],2,0,9017019001007015017⟩ [] (by decide +kernel)
def c1508:=mk ⟨4500104,43,[(2,3),(7,1),(17,1),(29,1),(163,1)],2,0,18020010013015019005016018009020011013017003015016007018009011015001013014019005016007009013⟩ [] (by decide +kernel)
def c1509:=mk ⟨4501770,43,[(2,1),(3,1),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,14016016009017018010019012012017004018019011013013018006014015019007016009009014001019020012014015019007015016020008017010010015002016017009019011012016004020012013017005014019007020007012⟩ [c1302] (by decide +kernel)
def c1510:=mk ⟨4537078,43,[(2,1),(7,1),(13,1),(97,1),(257,1)],2,0,14019007009014016001012017020005019007012015⟩ [] (by decide +kernel)
def c1511:=mk ⟨4541404,43,[(2,2),(7,1),(241,1),(673,1)],2,0,9018003007016019001020005015017⟩ [] (by decide +kernel)
def c1512:=mk ⟨4549753,43,[(13,1),(349981,1)],2,0,7⟩ [] (by decide +kernel)
def c1513:=mk ⟨4550366,43,[(2,1),(23,1),(31,1),(3191,1)],2,0,19010011001018008009⟩ [] (by decide +kernel)
def c1514:=mk ⟨4558515,43,[(3,1),(5,1),(13,1),(97,1),(241,1)],2,0,14019007010015018002011016019004019007012015⟩ [c1306] (by decide +kernel)
def c1515:=mk ⟨4569670,43,[(2,1),(5,1),(7,1),(97,1),(673,1)],2,0,11018006019007014019001009016004017005012017⟩ [] (by decide +kernel)
def c1516:=mk ⟨4608333,43,[(3,4),(56893,1)],2,0,11008005002⟩ [c682,c870,c1085,c1308] (by decide +kernel)
def c1517:=mk ⟨4608334,44,[(2,1),(1103,1),(2089,1)],3,1000,1020021⟩ [c1379,c1516] (by decide +kernel)
def c1518:=mk ⟨4628197,43,[(7,2),(29,1),(3257,1)],2,0,19010014005009⟩ [] (by decide +kernel)
def c1519:=mk ⟨4645102,43,[(2,1),(7,2),(11,1),(31,1),(139,1)],2,0,19012013016020007017008011015001017019010011014018005015019006009013⟩ [] (by decide +kernel)
def c1520:=mk ⟨4645103,44,[(23,1),(201961,1)],3,1000,9⟩ [c1519] (by decide +kernel)
def c1521:=mk ⟨4676380,43,[(2,2),(5,1),(73,1),(3203,1)],2,0,19008015003018006013001016004011⟩ [] (by decide +kernel)
def c1522:=mk ⟨4676381,44,[(31,1),(251,1),(601,1)],3,1000,10016018⟩ [c2,c47,c1521] (by decide +kernel)
def c1523:=mk ⟨4709394,43,[(2,1),(3,3),(87211,1)],2,0,10007004001008005002⟩ [c879,c1096,c1316] (by decide +kernel)
def c1524:=mk ⟨4716695,43,[(5,1),(79,1),(11941,1)],2,0,16004011⟩ [] (by decide +kernel)
def c1525:=mk ⟨4727826,43,[(2,1),(3,2),(262657,1)],2,0,7004001005002⟩ [c1104,c1319] (by decide +kernel)
def c1526:=mk ⟨4751069,43,[(181,1),(26249,1)],2,0,13⟩ [] (by decide +kernel)
def c1527:=mk ⟨4751070,44,[(2,1),(3,1),(5,1),(29,1),(43,1),(127,1)],3,1000,19020009014016019004016017020006011013016001017018021007013014017002014015018004020010011014⟩ [c1,c11,c24,c49,c61,c110,c851,c978,c1070,c1161,c1195,c1322,c1383,c1526] (by decide +kernel)
def c1528:=mk ⟨4768908,43,[(2,2),(3,1),(17,1),(97,1),(241,1)],2,0,14019006011016018003012017019004009014016001010015017002020007012014⟩ [c1323] (by decide +kernel)
def c1529:=mk ⟨4770948,43,[(2,2),(3,1),(7,1),(13,1),(17,1),(257,1)],2,0,19019012013014006016016009018010011018003017017010019011012019004014014007016008009016001015015008017009010018002019012012020005014006007015⟩ [c1324] (by decide +kernel)
def c1530:=mk ⟨4774802,43,[(2,1),(2387401,1)],2,0,1⟩ [] (by decide +kernel)
def c1531:=mk ⟨4786247,44,[(29,1),(151,1),(1093,1)],2,0,10014019⟩ [c1] (by decide +kernel)
def c1532:=mk ⟨4790974,44,[(2,1),(17,1),(29,1),(43,1),(113,1)],2,0,19020010011013015001017019021008020010011013⟩ [c1,c1385] (by decide +kernel)
def c1533:=mk ⟨4879340,44,[(2,2),(5,1),(17,1),(113,1),(127,1)],2,0,16008012017017003014020020006010015016001013018018004021021008013014⟩ [c24,c49,c1075,c1200,c1249,c1392] (by decide +kernel)
def c1534:=mk ⟨4971027,44,[(3,1),(19,1),(87211,1)],2,0,11002008⟩ [c1326] (by decide +kernel)
def c1535:=mk ⟨4972561,44,[(11,1),(251,1),(1801,1)],2,0,7015021⟩ [] (by decide +kernel)
def c1536:=mk ⟨4978083,44,[(3,1),(11,1),(251,1),(601,1)],2,0,10018021002007015018⟩ [c1327] (by decide +kernel)
def c1537:=mk ⟨4990483,44,[(19,1),(262657,1)],2,0,8⟩ [] (by decide +kernel)
def c1538:=mk ⟨5166317,44,[(13,1),(17,1),(97,1),(241,1)],2,0,15020007020008013015⟩ [] (by decide +kernel)
def c1539:=mk ⟨5205655,44,[(5,1),(7,1),(13,1),(17,1),(673,1)],2,0,17018010019011012004020013013005015007008018⟩ [c1212] (by decide +kernel)
def c1540:=mk ⟨5245290,44,[(2,1),(3,3),(5,1),(19427,1)],2,0,15010012007009004006001013008010005007002004⟩ [c504,c617,c693,c765,c804,c884,c898,c965,c1010,c1102,c1114,c1177,c1221,c1332,c1403] (by decide +kernel)
def c1541:=mk ⟨5263440,44,[(2,4),(3,1),(5,1),(7,1),(13,1),(241,1)],2,0,20015016018010017019012020013015007019020013021014016008016017010018011013021005017018011019012014006021014015008016009011019003015016009017010012020004019012013006014007009017001020013014007016008010018002017010011020004013020005007015⟩ [c786,c886,c924,c988,c1013,c1052,c1105,c1134,c1178,c1225,c1268,c1333,c1404] (by decide +kernel)
def c1542:=mk ⟨5264645,44,[(5,1),(17,1),(241,1),(257,1)],2,0,12020020004008015015⟩ [c1226] (by decide +kernel)
def c1543:=mk ⟨5306282,44,[(2,1),(19,1),(311,1),(449,1)],2,0,10018019001008016017⟩ [c1405] (by decide +kernel)
def c1544:=mk ⟨5384528,44,[(2,4),(336533,1)],2,0,7005003001⟩ [c992,c1138,c1272,c1406] (by decide +kernel)
def c1545:=mk ⟨5384546,44,[(2,1),(17,1),(29,1),(43,1),(127,1)],2,0,19020010011012015001017018021008020009010013⟩ [c1408] (by decide +kernel)
def c1546:=mk ⟨5494292,44,[(2,2),(79,1),(17387,1)],2,0,16003014001012⟩ [c1278,c1410] (by decide +kernel)
def c1547:=mk ⟨5494293,45,[(3,2),(7,1),(87211,1)],3,1000,11005008002005⟩ [c756,c950,c1119,c1157,c1339,c1546] (by decide +kernel)
def c1548:=mk ⟨5509309,44,[(13,1),(17,1),(97,1),(257,1)],2,0,15020007020008013015⟩ [] (by decide +kernel)
def c1549:=mk ⟨5515796,44,[(2,2),(11,1),(13,1),(9643,1)],2,0,17010011003016008009001014007007⟩ [c1280,c1413] (by decide +kernel)
def c1550:=mk ⟨5515797,45,[(3,1),(7,1),(262657,1)],3,1000,8002005⟩ [c952,c1159,c1342,c1549] (by decide +kernel)
def c1551:=mk ⟨5548885,44,[(5,1),(17,1),(97,1),(673,1)],2,0,12017004020008013018⟩ [] (by decide +kernel)
def c1552:=mk ⟨5592405,44,[(3,1),(5,1),(7,1),(13,1),(17,1),(241,1)],2,0,20020013014015007015016008018010011018002017017010019011012019004020012013020005015007008015⟩ [c1347] (by decide +kernel)
def c1553:=mk ⟨5622542,44,[(2,1),(881,1),(3191,1)],2,0,20001019⟩ [c1419] (by decide +kernel)
def c1554:=mk ⟨5636267,44,[(7,1),(13,1),(241,1),(257,1)],2,0,12020020005007015015⟩ [] (by decide +kernel)
def c1555:=mk ⟨5676755,44,[(5,1),(7,1),(241,1),(673,1)],2,0,10019004020005015018⟩ [] (by decide +kernel)
def c1556:=mk ⟨5822230,44,[(2,1),(5,1),(582223,1)],2,0,6001004⟩ [c1424] (by decide +kernel)
def c1557:=mk ⟨5895869,44,[(7,1),(842267,1)],2,0,5⟩ [] (by decide +kernel)
def c1558:=mk ⟨5940571,44,[(7,1),(13,1),(97,1),(673,1)],2,0,12018005019007012017⟩ [] (by decide +kernel)
def c1559:=mk ⟨5961135,44,[(3,1),(5,1),(17,1),(97,1),(241,1)],2,0,15020007011015018002012017019004020008012015⟩ [c1350] (by decide +kernel)
def c1560:=mk ⟨5963685,44,[(3,1),(5,1),(7,1),(13,1),(17,1),(257,1)],2,0,20020013014015007015016008017010011018002017017010019011012019004020012013020005014007008015⟩ [c1351] (by decide +kernel)
def c1561:=mk ⟨5965232,44,[(2,4),(7,1),(13,1),(17,1),(241,1)],2,0,20020013014015007018019011020013013020005016017009018011011019003014015007016009010017001020012013020005014007008015⟩ [c1300,c1433] (by decide +kernel)
def c1562:=mk ⟨5988717,44,[(3,2),(7,1),(23,1),(4133,1)],2,0,20011014005017008011002014005008⟩ [c1135,c1352] (by decide +kernel)
def c1563:=mk ⟨6007889,44,[(97,1),(241,1),(257,1)],2,0,12015015⟩ [] (by decide +kernel)
def c1564:=mk ⟨6053635,44,[(5,1),(7,1),(257,1),(673,1)],2,0,10019004020005015017⟩ [] (by decide +kernel)
def c1565:=mk ⟨6066338,44,[(2,1),(3033169,1)],2,0,1⟩ [c1437] (by decide +kernel)
def c1566:=mk ⟨6100806,44,[(2,1),(3,1),(251,1),(4051,1)],2,0,20004017001018002015⟩ [c1208,c1353,c1440] (by decide +kernel)
def c1567:=mk ⟨6170930,44,[(2,1),(5,1),(43,1),(113,1),(127,1)],2,0,16019019006012014015001014017017004010013013⟩ [c1442] (by decide +kernel)
def c1568:=mk ⟨6242684,44,[(2,2),(7,1),(222953,1)],2,0,9003007001005⟩ [c1315,c1445] (by decide +kernel)
def c1569:=mk ⟨6242685,45,[(3,1),(5,1),(29,1),(113,1),(127,1)],3,1000,17021021007013017017002014018018004010014014⟩ [c1,c11,c16,c24,c54,c61,c1037,c1256,c1355,c1568] (by decide +kernel)
def c1570:=mk ⟨6260790,44,[(2,1),(3,1),(5,1),(181,1),(1153,1)],2,0,9019004020006016021001007017002018004014019⟩ [c1213,c1356,c1447] (by decide +kernel)
def c1571:=mk ⟨6260791,45,[(31,1),(201961,1)],3,1000,10⟩ [c2,c1570] (by decide +kernel)
def c1572:=mk ⟨6279192,44,[(2,3),(3,2),(87211,1)],2,0,11008005009006003007004001005002⟩ [c879,c1006,c1096,c1142,c1214,c1316,c1357,c1448] (by decide +kernel)
def c1573:=mk ⟨6303768,44,[(2,3),(3,1),(262657,1)],2,0,8005006003004001002⟩ [c1104,c1222,c1319,c1362,c1449] (by decide +kernel)
def c1574:=mk ⟨6325527,44,[(3,1),(13,1),(241,1),(673,1)],2,0,10018020002007015017⟩ [c1363] (by decide +kernel)
def c1575:=mk ⟨6356895,44,[(3,1),(5,1),(17,1),(97,1),(257,1)],2,0,15020007010015018002012017019004020007012015⟩ [c1366] (by decide +kernel)
def c1576:=mk ⟨6366402,44,[(2,1),(3,2),(7,1),(50527,1)],2,0,13007010004007001011005008002005⟩ [c1016,c1147,c1229,c1367,c1454] (by decide +kernel)
def c1577:=mk ⟨6366403,45,[(73,1),(87211,1)],3,1000,12⟩ [c1576] (by decide +kernel)
def c1578:=mk ⟨6429935,45,[(5,1),(157,1),(8191,1)],2,0,19004014⟩ [c1262] (by decide +kernel)
def c1579:=mk ⟨6431505,45,[(3,1),(5,1),(157,1),(2731,1)],2,0,22007017002019004014⟩ [c1044,c1263,c1369] (by decide +kernel)
def c1580:=mk ⟨6511845,45,[(3,1),(5,1),(53,1),(8191,1)],2,0,19007014002016004011⟩ [c1049,c1267,c1370] (by decide +kernel)
def c1581:=mk ⟨6531977,45,[(23,1),(89,1),(3191,1)],2,0,21009013⟩ [] (by decide +kernel)
def c1582:=mk ⟨6692985,45,[(3,2),(5,1),(13,1),(17,1),(673,1)],2,0,18019010021013014005015016007018010011021002020012013004015007008018⟩ [c683,c835,c873,c1055,c1091,c1152,c1271,c1372] (by decide +kernel)
def c1583:=mk ⟨6745479,45,[(3,1),(13,1),(257,1),(673,1)],2,0,10019021002007016018⟩ [c876,c1094,c1373] (by decide +kernel)
def c1584:=mk ⟨6752655,45,[(3,2),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,16018018010019020011021013014019005020021013015015020007016017021008018010011016002017018010020012012017004021013014018005015020007021008013⟩ [c20,c59,c129,c689,c780,c837,c877,c981,c1057,c1095,c1153,c1196,c1274,c1374] (by decide +kernel)
def c1585:=mk ⟨6805617,45,[(3,1),(7,1),(13,1),(97,1),(257,1)],2,0,16021008010016018002013018021005020007013015⟩ [c880,c983,c1097,c1197,c1375] (by decide +kernel)
def c1586:=mk ⟨6854505,45,[(3,1),(5,1),(7,1),(97,1),(673,1)],2,0,13020007021008016021002010017004018005013018⟩ [c986,c1061,c1201,c1277,c1377] (by decide +kernel)
def c1587:=mk ⟨6912500,45,[(2,2),(5,5),(7,1),(79,1)],2,0,22017018013014021008021009016003020021015016011012019006020007014001018019014014021009010017004018005012⟩ [c23,c1003,c1077,c1140,c1204,c1282,c1330,c1459] (by decide +kernel)
def c1588:=mk ⟨6912501,46,[(3,1),(1103,1),(2089,1)],3,1000,2021022⟩ [c132,c201,c1379,c1587] (by decide +kernel)
def c1589:=mk ⟨7064091,45,[(3,4),(87211,1)],2,0,11008005002⟩ [c756,c950,c1157,c1380] (by decide +kernel)
def c1590:=mk ⟨7075042,45,[(2,1),(13,1),(41,1),(6637,1)],2,0,19009012001017007011⟩ [c1461] (by decide +kernel)
def c1591:=mk ⟨7075043,46,[(17,1),(29,1),(113,1),(127,1)],3,1000,18022022008010014014⟩ [c1,c16,c24,c74,c184,c209,c671,c1037,c1590] (by decide +kernel)
def c1592:=mk ⟨7091739,45,[(3,3),(262657,1)],2,0,8005002⟩ [c952,c1159,c1381] (by decide +kernel)
def c1593:=mk ⟨7186460,45,[(2,2),(5,1),(359323,1)],2,0,8003006001004⟩ [c1290,c1334,c1464] (by decide +kernel)
def c1594:=mk ⟨7186461,46,[(3,1),(17,1),(29,1),(43,1),(113,1)],3,1000,21022011013014017002018019022008021010011014⟩ [c1,c11,c16,c54,c74,c138,c163,c184,c671,c826,c864,c1040,c1385,c1593] (by decide +kernel)
def c1595:=mk ⟨7246629,45,[(3,2),(13,1),(241,1),(257,1)],2,0,13021021005010018018002007015015⟩ [c1163,c1387] (by decide +kernel)
def c1596:=mk ⟨7295851,45,[(1801,1),(4051,1)],2,0,21⟩ [] (by decide +kernel)
def c1597:=mk ⟨7298685,45,[(3,2),(5,1),(241,1),(673,1)],2,0,10021005007018021002020004015018⟩ [c855,c1072,c1164,c1293,c1390] (by decide +kernel)
def c1598:=mk ⟨7303953,45,[(3,1),(601,1),(4051,1)],2,0,21002018⟩ [c1391] (by decide +kernel)
def c1599:=mk ⟨7319010,45,[(2,1),(3,1),(5,1),(17,1),(113,1),(127,1)],2,0,17009013018018004014020020006010015015001015021021007011016017002012018018004021021008013014⟩ [c24,c61,c1075,c1249,c1296,c1392,c1469] (by decide +kernel)
def c1600:=mk ⟨7325724,45,[(2,2),(3,1),(7,1),(87211,1)],2,0,12006009003010004007001008002005⟩ [c879,c1006,c1096,c1119,c1214,c1250,c1339,c1393,c1470] (by decide +kernel)
def c1601:=mk ⟨7340018,45,[(2,1),(7,1),(524287,1)],2,0,7001005⟩ [c1100,c1218,c1472] (by decide +kernel)
def c1602:=mk ⟨7354396,45,[(2,2),(7,1),(262657,1)],2,0,9003007001005⟩ [c1104,c1222,c1342,c1473] (by decide +kernel)
def c1603:=mk ⟨7363755,45,[(3,2),(5,1),(7,1),(97,1),(241,1)],2,0,16010011019021005013020007021008016018002010017020004018021005013015⟩ [c805,c858,c1011,c1076,c1165,c1223,c1298,c1394] (by decide +kernel)
def c1604:=mk ⟨7370503,45,[(7,1),(17,1),(241,1),(257,1)],2,0,13021021005008015015⟩ [c1226] (by decide +kernel)
def c1605:=mk ⟨7581470,45,[(2,1),(5,1),(13,1),(29,1),(2011,1)],2,0,14016006018009011001021012014004016007009021⟩ [c1303,c1475] (by decide +kernel)
def c1606:=mk ⟨7637877,45,[(3,2),(13,1),(97,1),(673,1)],2,0,13019005010016021002020007013018⟩ [c1171,c1398] (by decide +kernel)
def c1607:=mk ⟨7768439,45,[(7,1),(17,1),(97,1),(673,1)],2,0,13018005020008012018⟩ [] (by decide +kernel)
def c1608:=mk ⟨7783245,45,[(3,2),(5,1),(257,1),(673,1)],2,0,10021005007018021002020004015018⟩ [c876,c1094,c1173,c1314,c1400] (by decide +kernel)
def c1609:=mk ⟨7852635,45,[(3,2),(5,1),(7,1),(97,1),(257,1)],2,0,16010011018021005013020007021008015018002010017020004018021005012015⟩ [c880,c1097,c1176,c1317,c1402] (by decide +kernel)
def c1610:=mk ⟨7895160,45,[(2,3),(3,2),(5,1),(7,1),(13,1),(241,1)],2,0,21016017019011018020013021014016008015017010018011013021005020021014015017009017018011019012014006021014015008016009011019003018019012020013015007022015016009017010012020004019012013021006014007009017001016017010018011013021005020013014007015008010018002017010011020004012020005007015⟩ [c786,c886,c924,c988,c1052,c1105,c1134,c1178,c1203,c1268,c1320,c1349,c1404,c1480] (by decide +kernel)
def c1611:=mk ⟨8016799,45,[(7,1),(103,1),(11119,1)],2,0,18005013⟩ [] (by decide +kernel)
def c1612:=mk ⟨8076818,45,[(2,1),(23,1),(71,1),(2473,1)],2,0,11014001020009012021⟩ [c1483] (by decide +kernel)
def c1613:=mk ⟨8076819,46,[(3,1),(17,1),(29,1),(43,1),(127,1)],3,1000,21022011013014017002018019022008021010011014⟩ [c1,c11,c24,c61,c74,c138,c163,c209,c851,c1070,c1408,c1612] (by decide +kernel)
def c1614:=mk ⟨8241439,45,[(1063,1),(7753,1)],2,0,19⟩ [] (by decide +kernel)
def c1615:=mk ⟨8271843,45,[(3,1),(17,1),(241,1),(673,1)],2,0,11018021002008015018⟩ [c1412] (by decide +kernel)
def c1616:=mk ⟨8273695,45,[(5,1),(1654739,1)],2,0,4⟩ [] (by decide +kernel)
def c1617:=mk ⟨8323580,45,[(2,2),(5,1),(29,1),(113,1),(127,1)],2,0,17021021008013017017003015019020006011015015001014017018004009013013⟩ [c1355,c1488] (by decide +kernel)
def c1618:=mk ⟨8345589,45,[(3,1),(7,1),(17,1),(97,1),(241,1)],2,0,16021008011015018002013018020005020008012015⟩ [c1414] (by decide +kernel)
def c1619:=mk ⟨8388607,45,[(47,1),(178481,1)],2,0,10⟩ [] (by decide +kernel)
def c1620:=mk ⟨8388608,45,[(2,23)],2,0,21019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489] (by decide +kernel)
def c1621:=mk ⟨8489928,45,[(2,3),(3,1),(353747,1)],2,0,8005006003004001002⟩ [c1017,c1148,c1230,c1288,c1368,c1422,c1493] (by decide +kernel)
def c1622:=mk ⟨8489929,46,[(7,1),(1212847,1)],3,1000,5⟩ [c1247,c1621] (by decide +kernel)
def c1623:=mk ⟨8575340,45,[(2,2),(5,1),(157,1),(2731,1)],2,0,8017003020006015001018004014021⟩ [c1494] (by decide +kernel)
def c1624:=mk ⟨8682460,45,[(2,2),(5,1),(53,1),(8191,1)],2,0,19008014003017006012001015004011⟩ [c1497] (by decide +kernel)
def c1625:=mk ⟨8733345,45,[(3,1),(5,1),(582223,1)],2,0,7002004⟩ [c1424] (by decide +kernel)
def c1626:=mk ⟨8803968,45,[(2,7),(3,1),(101,1),(227,1)],2,0,16013014011012009010020007021008018020005019021006016018003017020004014017001015018002012015⟩ [c1297,c1427,c1499] (by decide +kernel)
def c1627:=mk ⟨8803969,46,[(31,1),(89,1),(3191,1)],3,1000,22010013⟩ [c2,c1626] (by decide +kernel)
def c1628:=mk ⟨8810206,45,[(2,1),(1613,1),(2731,1)],2,0,1020021⟩ [c1501] (by decide +kernel)
def c1629:=mk ⟨8821011,45,[(3,1),(17,1),(257,1),(673,1)],2,0,11018021002008015018⟩ [c1429] (by decide +kernel)
def c1630:=mk ⟨8899653,45,[(3,1),(7,1),(17,1),(97,1),(257,1)],2,0,16021008011015018002013018020005020008012015⟩ [c1431] (by decide +kernel)
def c1631:=mk ⟨8923980,45,[(2,2),(3,1),(5,1),(13,1),(17,1),(673,1)],2,0,18019011021014014006015016008018011011021003016017009019012012004021013014006016009009019001014015007017010011020002019011012004014007008017⟩ [c1299,c1432,c1503] (by decide +kernel)
def c1632:=mk ⟨8947848,45,[(2,3),(3,1),(7,1),(13,1),(17,1),(241,1)],2,0,21021014015016008018018011020012013020005019020012021014014021006016017009018011011018003017018010019012012020004014015007016009009017001015016008017010011018002020012013020005014007008015⟩ [c1300,c1433,c1504] (by decide +kernel)
def c1633:=mk ⟨8983076,45,[(2,2),(53,1),(42373,1)],2,0,14003012001011⟩ [c1505] (by decide +kernel)
def c1634:=mk ⟨8987264,45,[(2,7),(11,1),(13,1),(491,1)],2,0,20020013018018011016016009021014014007019012012005017010011020003015008009018001013006007017⟩ [c1506] (by decide +kernel)
def c1635:=mk ⟨8993972,45,[(2,2),(13,1),(257,1),(673,1)],2,0,11019021003009017019001007015017⟩ [c1507] (by decide +kernel)
def c1636:=mk ⟨9003540,45,[(2,2),(3,1),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,16018018011019020012021014014019006020021013015015020008016017021009018011011016003021014016017021009017018010019012012017004018019011021013014018006014015019007016021009009014001019020012014015020007015016020008017010011015002016017009019011012017004020012013017005014019007020008012⟩ [c1302,c1434,c1509] (by decide +kernel)
def c1637:=mk ⟨9074156,45,[(2,2),(7,1),(13,1),(97,1),(257,1)],2,0,16021009011016018003014019007021009014017001012017020005019007012015⟩ [c1510] (by decide +kernel)
def c1638:=mk ⟨9099506,45,[(2,1),(13,1),(349981,1)],2,0,9001007⟩ [c1512] (by decide +kernel)
def c1639:=mk ⟨9099507,46,[(3,1),(3033169,1)],3,1000,2⟩ [c1437,c1638] (by decide +kernel)
def c1640:=mk ⟨9117030,45,[(2,1),(3,1),(5,1),(13,1),(97,1),(241,1)],2,0,16021009012017020004013018021006021009014017001014020007010015018002011017019004019007012015⟩ [c1306,c1438,c1514] (by decide +kernel)
def c1641:=mk ⟨9139340,45,[(2,2),(5,1),(7,1),(97,1),(673,1)],2,0,13020008021009016021003011018006019007014019001009017004017005012017⟩ [c1515] (by decide +kernel)
def c1642:=mk ⟨9256394,45,[(2,1),(7,2),(29,1),(3257,1)],2,0,21012016007011001020010014005009⟩ [c1518] (by decide +kernel)
def c1643:=mk ⟨9256395,46,[(3,1),(5,1),(43,1),(113,1),(127,1)],3,1000,18021021007014016017002015018018004011013014⟩ [c24,c61,c1125,c1345,c1442,c1642] (by decide +kernel)
def c1644:=mk ⟨9290206,45,[(2,1),(23,1),(201961,1)],2,0,10001008⟩ [c1520] (by decide +kernel)
def c1645:=mk ⟨9292587,45,[(3,1),(37,1),(83717,1)],2,0,12002009⟩ [c1444] (by decide +kernel)
def c1646:=mk ⟨9352762,45,[(2,1),(31,1),(251,1),(601,1)],2,0,11017019001009015017⟩ [c1522] (by decide +kernel)
def c1647:=mk ⟨9370179,45,[(3,2),(7,1),(13,1),(17,1),(673,1)],2,0,18019011020012013005015016008017009010020002020012013005014006007017⟩ [c1212,c1446] (by decide +kernel)
def c1648:=mk ⟨9418788,45,[(2,2),(3,3),(87211,1)],2,0,12009006003010007004001008005002⟩ [c879,c1006,c1096,c1214,c1316,c1448,c1523] (by decide +kernel)
def c1649:=mk ⟨9455652,45,[(2,2),(3,2),(262657,1)],2,0,9006003007004001005002⟩ [c1104,c1222,c1319,c1449,c1525] (by decide +kernel)
def c1650:=mk ⟨9476361,45,[(3,2),(17,1),(241,1),(257,1)],2,0,13021021005010018018002007015015⟩ [c1226,c1451] (by decide +kernel)
def c1651:=mk ⟨9549604,45,[(2,2),(2387401,1)],2,0,3001⟩ [c1530] (by decide +kernel)
def c1652:=mk ⟨9572494,46,[(2,1),(29,1),(151,1),(1093,1)],2,0,12016021001010014019⟩ [c1,c5,c1531] (by decide +kernel)
def c1653:=mk ⟨9581948,46,[(2,2),(17,1),(29,1),(43,1),(113,1)],2,0,21022012013015017003019021010022012013015001018019021008020010011013⟩ [c1,c5,c74,c1385,c1532] (by decide +kernel)
def c1654:=mk ⟨9987993,46,[(3,2),(17,1),(97,1),(673,1)],2,0,14019005011016021002021008013018⟩ [c1232,c1456] (by decide +kernel)
def c1655:=mk ⟨10218159,46,[(3,2),(7,1),(241,1),(673,1)],2,0,11021005008018021002021005015018⟩ [c855,c1072,c1236,c1293,c1458] (by decide +kernel)
def c1656:=mk ⟨10490580,46,[(2,2),(3,3),(5,1),(19427,1)],2,0,17012014009011006008003015010012007009004006001013008010005007002004⟩ [c504,c617,c693,c739,c765,c804,c884,c898,c938,c965,c1010,c1025,c1102,c1114,c1144,c1177,c1221,c1239,c1332,c1360,c1403,c1460,c1540] (by decide +kernel)
def c1657:=mk ⟨10490581,47,[(17,1),(43,1),(113,1),(127,1)],3,1000,19022022008011014014⟩ [c16,c24,c184,c209,c1125,c1656] (by decide +kernel)
def c1658:=mk ⟨10542545,46,[(5,1),(13,1),(241,1),(673,1)],2,0,12020004022007015018⟩ [c1363] (by decide +kernel)
def c1659:=mk ⟨10612564,46,[(2,2),(19,1),(311,1),(449,1)],2,0,12020021003010018019001008016017⟩ [c1405,c1543] (by decide +kernel)
def c1660:=mk ⟨10636535,46,[(5,1),(7,1),(13,1),(97,1),(241,1)],2,0,17010012017019004013018021005020022007013015⟩ [c1306] (by decide +kernel)
def c1661:=mk ⟨10769056,46,[(2,5),(336533,1)],2,0,9007005003001⟩ [c992,c1138,c1272,c1406,c1544] (by decide +kernel)
def c1662:=mk ⟨10769092,46,[(2,2),(17,1),(29,1),(43,1),(127,1)],2,0,21022012013014017003019020010022011012015001017018021008020009010013⟩ [c1408,c1545] (by decide +kernel)
def c1663:=mk ⟨10896543,46,[(3,2),(7,1),(257,1),(673,1)],2,0,11021005008018021002021005015018⟩ [c876,c1094,c1245,c1314,c1467] (by decide +kernel)
def c1664:=mk ⟨10988586,46,[(2,1),(3,2),(7,1),(87211,1)],2,0,13007010004007001011005008002005⟩ [c879,c1096,c1119,c1250,c1316,c1339,c1470,c1547] (by decide +kernel)
def c1665:=mk ⟨11031594,46,[(2,1),(3,1),(7,1),(262657,1)],2,0,10004007001008002005⟩ [c1104,c1319,c1342,c1473,c1550] (by decide +kernel)
def c1666:=mk ⟨11184811,46,[(11,1),(251,1),(4051,1)],2,0,22007015⟩ [] (by decide +kernel)
def c1667:=mk ⟨11242465,46,[(5,1),(13,1),(257,1),(673,1)],2,0,12020004022007015018⟩ [] (by decide +kernel)
def c1668:=mk ⟨11328821,46,[(7,1),(29,1),(55807,1)],2,0,15005009⟩ [] (by decide +kernel)
def c1669:=mk ⟨11342695,46,[(5,1),(7,1),(13,1),(97,1),(257,1)],2,0,17010012017019004012018021005019022007013015⟩ [] (by decide +kernel)
def c1670:=mk ⟨11599063,46,[(7,1),(19,1),(87211,1)],2,0,13005008⟩ [] (by decide +kernel)
def c1671:=mk ⟨11644460,46,[(2,2),(5,1),(582223,1)],2,0,8003006001004⟩ [c1424,c1556] (by decide +kernel)
def c1672:=mk ⟨11791738,46,[(2,1),(7,1),(842267,1)],2,0,7001005⟩ [c1557] (by decide +kernel)
def c1673:=mk ⟨11906411,46,[(11,1),(601,1),(1801,1)],2,0,6017020⟩ [] (by decide +kernel)
def c1674:=mk ⟨11977434,46,[(2,1),(3,2),(7,1),(23,1),(4133,1)],2,0,22013016007019010013004016007010001020011015005017008012002014005009⟩ [c1135,c1269,c1352,c1481,c1562] (by decide +kernel)
def c1675:=mk ⟨11977435,47,[(5,1),(17,1),(29,1),(43,1),(113,1)],3,1000,22013014016018004018019022008020023010011014⟩ [c1,c16,c36,c74,c184,c1146,c1385,c1674] (by decide +kernel)
def c1676:=mk ⟨12077715,46,[(3,1),(5,1),(13,1),(241,1),(257,1)],2,0,14007010018018002011019019004022022007015015⟩ [c1482] (by decide +kernel)
def c1677:=mk ⟨12341860,46,[(2,2),(5,1),(43,1),(113,1),(127,1)],2,0,18021021008014016017003016019019006012015015001015017018004010013013⟩ [c1442,c1567] (by decide +kernel)
def c1678:=mk ⟨12362159,46,[(12362159,1)],2,0,0⟩ [] (by decide +kernel)
def c1679:=mk ⟨12410543,46,[(643,1),(19301,1)],2,0,18⟩ [] (by decide +kernel)
def c1680:=mk ⟨12485370,46,[(2,1),(3,1),(5,1),(29,1),(113,1),(127,1)],2,0,18022009014018018004015019019006011015015001016020021007012016016002013017018004022009013013⟩ [c1355,c1488,c1569] (by decide +kernel)
def c1681:=mk ⟨12521582,46,[(2,1),(31,1),(201961,1)],2,0,11001009⟩ [c1571] (by decide +kernel)
def c1682:=mk ⟨12729795,46,[(3,1),(5,1),(13,1),(97,1),(673,1)],2,0,14020007010015021002011017022004019007012018⟩ [c1492] (by decide +kernel)
def c1683:=mk ⟨12732806,46,[(2,1),(73,1),(87211,1)],2,0,13001012⟩ [c1577] (by decide +kernel)
def c1684:=mk ⟨12859870,46,[(2,1),(5,1),(157,1),(8191,1)],2,0,20006015001018004013⟩ [] (by decide +kernel)
def c1685:=mk ⟨12863010,46,[(2,1),(3,1),(5,1),(157,1),(2731,1)],2,0,9018004020006015001021007016002018004013021⟩ [c1494] (by decide +kernel)
def c1686:=mk ⟨13023690,46,[(2,1),(3,1),(5,1),(53,1),(8191,1)],2,0,20009015004017006012001018007013002015004010⟩ [c1497] (by decide +kernel)
def c1687:=mk ⟨13063954,46,[(2,1),(23,1),(89,1),(3191,1)],2,0,10014001021008012022⟩ [] (by decide +kernel)
def c1688:=mk ⟨13113226,46,[(2,1),(7,1),(936659,1)],2,0,7001005⟩ [] (by decide +kernel)
def c1689:=mk ⟨13212082,46,[(2,1),(13,2),(39089,1)],2,0,16009001014007⟩ [] (by decide +kernel)
def c1690:=mk ⟨13212083,47,[(1613,1),(8191,1)],3,1000,21⟩ [c1689] (by decide +kernel)
def c1691:=mk ⟨13215308,46,[(2,2),(3303827,1)],2,0,3001⟩ [] (by decide +kernel)
def c1692:=mk ⟨13215309,47,[(3,1),(1613,1),(2731,1)],3,1000,2021022⟩ [c1501,c1691] (by decide +kernel)
def c1693:=mk ⟨13264529,46,[(13264529,1)],2,0,0⟩ [] (by decide +kernel)
def c1694:=mk ⟨13317324,46,[(2,2),(3,1),(17,1),(97,1),(673,1)],2,0,14019006011016021003012017004022009014019001010015020002020007012017⟩ [c1502] (by decide +kernel)
def c1695:=mk ⟨13385970,46,[(2,1),(3,2),(5,1),(13,1),(17,1),(673,1)],2,0,19020012015015007016017009019012012004021013014006016009009019001017018010020013013005022014015007017010010020002019011012022004014007007017⟩ [c1299,c1503] (by decide +kernel)
def c1696:=mk ⟨13421772,46,[(2,2),(3,2),(7,1),(13,1),(17,1),(241,1)],2,0,22015016017009019019012021013014021006016016009018010011018003020021013015015007017018010019012012019004022014015022007016009009016001018019011020013013021005015016008017010010018002020012013020005014022007007015⟩ [c1300,c1504] (by decide +kernel)
def c1697:=mk ⟨13421773,47,[(53,1),(157,1),(1613,1)],3,1000,11014021⟩ [c1696] (by decide +kernel)
def c1698:=mk ⟨13461364,46,[(2,2),(7,1),(47,1),(53,1),(193,1)],2,0,19019009014014018003017018021007012012016001015016019005021010010014⟩ [] (by decide +kernel)
def c1699:=mk ⟨13461365,47,[(5,1),(17,1),(29,1),(43,1),(127,1)],3,1000,22023013014015018004017019022008020010011014⟩ [c1,c24,c209,c1408,c1698] (by decide +kernel)
def c1700:=mk ⟨13490958,46,[(2,1),(3,1),(13,1),(257,1),(673,1)],2,0,12020004009017019001010018020002022007015017⟩ [c1507] (by decide +kernel)
def c1701:=mk ⟨13500312,46,[(2,3),(3,1),(7,1),(17,1),(29,1),(163,1)],2,0,21013016018008018020010013015019005019021012014016020006016018009020011013017003018019010021012014018004015016021007018009011015001016017022008019010012016002022013014019005016021007009013⟩ [c1508] (by decide +kernel)
def c1702:=mk ⟨13500313,47,[(103,1),(131071,1)],3,1000,13⟩ [c1701] (by decide +kernel)
def c1703:=mk ⟨13505310,46,[(2,1),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1)],2,0,17019019012020021013015015020007021022014016016021009017018010019012012017004018019011021013013018006022014015019007016021009022009014001015017018010018019011020013013018005019020012022014015019007015016020008017010010015002016017022009019011012016004020012013017005014019007020007012⟩ [c1302,c1509] (by decide +kernel)
def c1704:=mk ⟨13611234,46,[(2,1),(3,1),(7,1),(13,1),(97,1),(257,1)],2,0,17010012017019004014019022007021009014016001015020008010015018002012017020005019022007012015⟩ [c1510] (by decide +kernel)
def c1705:=mk ⟨13624212,46,[(2,2),(3,1),(7,1),(241,1),(673,1)],2,0,12021006009018021003010019004022007016019001008018020002020005015017⟩ [c1511] (by decide +kernel)
def c1706:=mk ⟨13675545,46,[(3,2),(5,1),(13,1),(97,1),(241,1)],2,0,17010013018021005014019022007010015018002011016019004019022007012015⟩ [c1306,c1514] (by decide +kernel)
def c1707:=mk ⟨13688077,46,[(13,1),(17,1),(241,1),(257,1)],2,0,14022022007007015015⟩ [] (by decide +kernel)
def c1708:=mk ⟨13709010,46,[(2,1),(3,1),(5,1),(7,1),(97,1),(673,1)],2,0,14021009010017004011018006019007014019001012019007020008015020002022009016022004017005012017⟩ [c1515] (by decide +kernel)
def c1709:=mk ⟨13786405,46,[(5,1),(17,1),(241,1),(673,1)],2,0,12019022004007015017⟩ [] (by decide +kernel)
def c1710:=mk ⟨13825001,46,[(23,1),(743,1),(809,1)],2,0,8018018⟩ [] (by decide +kernel)
def c1711:=mk ⟨13825002,47,[(2,1),(3,1),(1103,1),(2089,1)],3,1000,4022001023002020021⟩ [c1379,c1517,c1588,c1710] (by decide +kernel)
def c1712:=mk ⟨13909315,46,[(5,1),(7,1),(17,1),(97,1),(241,1)],2,0,17022009012016019004013017020005020007012015⟩ [] (by decide +kernel)
def c1713:=mk ⟨13976404,46,[(2,2),(13,1),(268777,1)],2,0,10003008001006⟩ [] (by decide +kernel)
def c1714:=mk ⟨13987441,46,[(13,1),(1075957,1)],2,0,6⟩ [] (by decide +kernel)
def c1715:=mk ⟨14013580,46,[(2,2),(5,1),(7,1),(199,1),(503,1)],2,0,13008009018020003011020006021007016018001009018021004019022005014016⟩ [] (by decide +kernel)
def c1716:=mk ⟨14013581,47,[(31,1),(251,1),(1801,1)],3,1000,10016021⟩ [c2,c47,c1715] (by decide +kernel)
def c1717:=mk ⟨14029142,46,[(2,1),(37,1),(189583,1)],2,0,11001009⟩ [] (by decide +kernel)
def c1718:=mk ⟨14029143,47,[(3,1),(31,1),(251,1),(601,1)],3,1000,13019021002010016018⟩ [c2,c13,c47,c109,c1522,c1717] (by decide +kernel)
def c1719:=mk ⟨14128182,46,[(2,1),(3,4),(87211,1)],2,0,13010007004001011008005002⟩ [c879,c1096,c1316,c1523] (by decide +kernel)
def c1720:=mk ⟨14150085,46,[(3,1),(5,1),(79,1),(11941,1)],2,0,19007014002016004011⟩ [c1524] (by decide +kernel)
def c1721:=mk ⟨14150086,47,[(2,1),(17,1),(29,1),(113,1),(127,1)],3,1000,19010011015016001017021022008023023010013014⟩ [c1,c24,c49,c209,c1591,c1720] (by decide +kernel)
def c1722:=mk ⟨14183478,46,[(2,1),(3,3),(262657,1)],2,0,10007004001008005002⟩ [c1104,c1319,c1525] (by decide +kernel)
def c1723:=mk ⟨14358741,47,[(3,1),(29,1),(151,1),(1093,1)],2,0,13017022002010014019⟩ [c1,c11,c1531] (by decide +kernel)
def c1724:=mk ⟨14372922,47,[(2,1),(3,1),(17,1),(29,1),(43,1),(113,1)],2,0,22013014016018004019020010022011013015001020022011023013014016002017019021008020022010011013⟩ [c1,c11,c1385,c1532,c1594] (by decide +kernel)
def c1725:=mk ⟨14759563,47,[(7,1),(13,1),(241,1),(673,1)],2,0,13021005022007015018⟩ [c1363] (by decide +kernel)
def c1726:=mk ⟨14913081,47,[(3,2),(19,1),(87211,1)],2,0,14005011002008⟩ [c1326,c1534] (by decide +kernel)
def c1727:=mk ⟨14917683,47,[(3,1),(11,1),(251,1),(1801,1)],2,0,10018002022007015021⟩ [c1535] (by decide +kernel)
def c1728:=mk ⟨14971449,47,[(3,1),(19,1),(262657,1)],2,0,11002008⟩ [c1537] (by decide +kernel)
def c1729:=mk ⟨15162940,47,[(2,2),(5,1),(13,1),(29,1),(2011,1)],2,0,16018008020011013003023014016006018009011001021012014004016007010021⟩ [c1,c1303,c1435,c1475,c1605] (by decide +kernel)
def c1730:=mk ⟨15162941,48,[(59,1),(233,1),(1103,1)],3,1000,12016020⟩ [c6,c41,c1729] (by decide +kernel)
def c1731:=mk ⟨15732721,47,[(97,1),(241,1),(673,1)],2,0,13015018⟩ [] (by decide +kernel)
def c1732:=mk ⟨15735871,47,[(15735871,1)],2,0,0⟩ [] (by decide +kernel)
def c1733:=mk ⟨15739451,47,[(7,1),(13,1),(257,1),(673,1)],2,0,13021005022007015018⟩ [] (by decide +kernel)
def c1734:=mk ⟨15790320,47,[(2,4),(3,2),(5,1),(7,1),(13,1),(241,1)],2,0,18019021013020022015016018010017019012020013015023007022016017019011019020013021014016008023016017010018011013021005020021014022015017009017018011019012014022006021014015008016009011019003018019012020013015007022015016009017010012020004019012013022006014022007009017001016017010019011013021005020013014023007016008010018002017010011020004013020005022007015⟩ [c786,c886,c924,c988,c1013,c1052,c1105,c1134,c1178,c1203,c1225,c1268,c1320,c1333,c1349,c1404,c1450,c1480,c1541,c1610] (by decide +kernel)
def c1735:=mk ⟨15790321,48,[(15790321,1)],3,1000,0⟩ [c1734] (by decide +kernel)
def c1736:=mk ⟨16153638,47,[(2,1),(3,1),(17,1),(29,1),(43,1),(127,1)],2,0,22013014015018004019020010022011012015001020021011023012013016002017018021008020022009010013⟩ [c1408,c1545,c1613] (by decide +kernel)
def c1737:=mk ⟨16482878,47,[(2,1),(1063,1),(7753,1)],2,0,21001019⟩ [c1614] (by decide +kernel)
def c1738:=mk ⟨16482879,48,[(3,3),(7,1),(87211,1)],3,1000,14008011005008002005⟩ [c756,c950,c1119,c1157,c1339,c1380,c1547,c1737] (by decide +kernel)
def c1739:=mk ⟨16547390,47,[(2,1),(5,1),(1654739,1)],2,0,6001004⟩ [c1616] (by decide +kernel)
def c1740:=mk ⟨16547391,48,[(3,2),(7,1),(262657,1)],3,1000,11005008002005⟩ [c952,c1159,c1342,c1381,c1550,c1739] (by decide +kernel)
def c1741:=mk ⟨16777216,47,[(2,24)],2,0,23021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620] (by decide +kernel)
def c1742:=mk ⟨16777217,47,[(97,1),(257,1),(673,1)],2,0,13015018⟩ [] (by decide +kernel)
def c1743:=mk ⟨16908801,47,[(3,1),(7,1),(13,1),(241,1),(257,1)],2,0,15008010018018002012020020005022022007015015⟩ [c1554] (by decide +kernel)
def c1744:=mk ⟨16979858,47,[(2,1),(7,1),(1212847,1)],2,0,7001005⟩ [c1622] (by decide +kernel)
def c1745:=mk ⟨17030265,47,[(3,1),(5,1),(7,1),(241,1),(673,1)],2,0,13022007008018021002010019022004020005015018⟩ [c1555] (by decide +kernel)
def c1746:=mk ⟨17466690,47,[(2,1),(3,1),(5,1),(582223,1)],2,0,9004006001007002004⟩ [c1424,c1556,c1625] (by decide +kernel)
def c1747:=mk ⟨17607938,47,[(2,1),(31,1),(89,1),(3191,1)],2,0,11014001022009012022⟩ [c1627] (by decide +kernel)
def c1748:=mk ⟨17620412,47,[(2,2),(1613,1),(2731,1)],2,0,3022001020022⟩ [c1501,c1628] (by decide +kernel)
def c1749:=mk ⟨17687607,47,[(3,1),(7,1),(842267,1)],2,0,8002005⟩ [c1557] (by decide +kernel)
def c1750:=mk ⟨17821713,47,[(3,1),(7,1),(13,1),(97,1),(673,1)],2,0,15021008022010015020002012018005019007012017⟩ [c1558] (by decide +kernel)
def c1751:=mk ⟨17895696,47,[(2,4),(3,1),(7,1),(13,1),(17,1),(241,1)],2,0,16017018010020020013022014015022007021022014016016008018019011020013013020005019020012021014014022006016017009018011011019003017018010019012013020004022014015022007016009010017001015016008017010011018002020012013020005014022007023008015⟩ [c1300,c1433,c1504,c1561,c1632] (by decide +kernel)
def c1752:=mk ⟨17895697,48,[(29,1),(43,1),(113,1),(127,1)],3,1000,20023023010011014014⟩ [c1,c16,c24,c1751] (by decide +kernel)
def c1753:=mk ⟨17966152,47,[(2,3),(53,1),(42373,1)],2,0,16005014003013001011⟩ [c1505,c1633] (by decide +kernel)
def c1754:=mk ⟨17974528,47,[(2,8),(11,1),(13,1),(491,1)],2,0,22022015020020013018018011016016009021014014007019012013022005017010011020003015008009019001013006007017⟩ [c1506,c1634] (by decide +kernel)
def c1755:=mk ⟨17974529,48,[(89,1),(201961,1)],3,1000,13⟩ [c1754] (by decide +kernel)
def c1756:=mk ⟨18023667,47,[(3,1),(97,1),(241,1),(257,1)],2,0,15018018002012015015⟩ [c1563] (by decide +kernel)
def c1757:=mk ⟨18160905,47,[(3,1),(5,1),(7,1),(257,1),(673,1)],2,0,13022007008018020002010019022004020005015017⟩ [c1564] (by decide +kernel)
def c1758:=mk ⟨18199014,47,[(2,1),(3,1),(3033169,1)],2,0,4001002⟩ [c1437,c1565,c1639] (by decide +kernel)
def c1759:=mk ⟨18512790,47,[(2,1),(3,1),(5,1),(43,1),(113,1),(127,1)],2,0,19022022009015017018004016019019006012014015001017020020007013016016002014017017004010013013⟩ [c1442,c1567,c1643] (by decide +kernel)
def c1760:=mk ⟨18705524,47,[(2,2),(31,1),(251,1),(601,1)],2,0,13019021003011017019001009015017⟩ [c1522,c1646] (by decide +kernel)
def c1761:=mk ⟨18837576,47,[(2,3),(3,3),(87211,1)],2,0,14011008005012009006003010007004001008005002⟩ [c879,c1006,c1096,c1142,c1214,c1316,c1357,c1448,c1523,c1572,c1648] (by decide +kernel)
def c1762:=mk ⟨18911304,47,[(2,3),(3,2),(262657,1)],2,0,11008005009006003007004001005002⟩ [c1104,c1222,c1319,c1362,c1449,c1525,c1573,c1649] (by decide +kernel)
def c1763:=mk ⟨18976581,47,[(3,2),(13,1),(241,1),(673,1)],2,0,13021005010018020002022007015017⟩ [c1363,c1574] (by decide +kernel)
def c1764:=mk ⟨19099208,47,[(2,3),(2387401,1)],2,0,5003001⟩ [c1530,c1651] (by decide +kernel)
def c1765:=mk ⟨19099209,48,[(3,1),(73,1),(87211,1)],3,1000,15002012⟩ [c1577,c1764] (by decide +kernel)
def c1766:=mk ⟨19173961,48,[(73,1),(262657,1)],2,0,12⟩ [] (by decide +kernel)
def c1767:=mk ⟨19289805,48,[(3,1),(5,1),(157,1),(8191,1)],2,0,22007017002019004014⟩ [c1262,c1478,c1578] (by decide +kernel)
def c1768:=mk ⟨20394401,48,[(20394401,1)],2,0,0⟩ [] (by decide +kernel)
def c1769:=mk ⟨20981162,48,[(2,1),(17,1),(43,1),(113,1),(127,1)],2,0,20023023010012015015001018021021008011013014⟩ [c24,c1657] (by decide +kernel)
def c1770:=mk ⟨21225128,48,[(2,3),(19,1),(311,1),(449,1)],2,0,14022023005012020021003010018019001008016017⟩ [c1405,c1543,c1659] (by decide +kernel)
def c1771:=mk ⟨21225129,49,[(3,1),(17,1),(29,1),(113,1),(127,1)],3,1000,21011013017017002018022022008024024010014014⟩ [c1,c11,c16,c24,c54,c61,c74,c163,c184,c209,c243,c256,c671,c864,c1037,c1256,c1591,c1770] (by decide +kernel)
def c1772:=mk ⟨21275217,48,[(3,4),(262657,1)],2,0,11008005002⟩ [c952,c1159,c1381,c1592] (by decide +kernel)
def c1773:=mk ⟨21538112,48,[(2,6),(336533,1)],2,0,11009007005003001⟩ [c992,c1138,c1272,c1406,c1544,c1661] (by decide +kernel)
def c1774:=mk ⟨21887553,48,[(3,1),(1801,1),(4051,1)],2,0,2021023⟩ [c1596] (by decide +kernel)
def c1775:=mk ⟨21977172,48,[(2,2),(3,2),(7,1),(87211,1)],2,0,15009012006009003013007010004007001011005008002005⟩ [c879,c1006,c1096,c1119,c1214,c1250,c1316,c1339,c1393,c1448,c1470,c1547,c1600,c1664] (by decide +kernel)
def c1776:=mk ⟨22025515,48,[(5,1),(1613,1),(2731,1)],2,0,4020022⟩ [c1501] (by decide +kernel)
def c1777:=mk ⟨22063188,48,[(2,2),(3,1),(7,1),(262657,1)],2,0,12006009003010004007001008002005⟩ [c1104,c1222,c1319,c1342,c1449,c1473,c1550,c1602,c1665] (by decide +kernel)
def c1778:=mk ⟨22369621,48,[(2731,1),(8191,1)],2,0,22⟩ [] (by decide +kernel)
def c1779:=mk ⟨22657642,48,[(2,1),(7,1),(29,1),(55807,1)],2,0,17007011001015005009⟩ [c1668] (by decide +kernel)
def c1780:=mk ⟨22724651,48,[(53,1),(157,1),(2731,1)],2,0,11014022⟩ [] (by decide +kernel)
def c1781:=mk ⟨22744411,48,[(22744411,1)],2,0,0⟩ [] (by decide +kernel)
def c1782:=mk ⟨23198126,48,[(2,1),(7,1),(19,1),(87211,1)],2,0,15007010001014005008⟩ [c1670] (by decide +kernel)
def c1783:=mk ⟨23685481,48,[(89,1),(266129,1)],2,0,12⟩ [] (by decide +kernel)
def c1784:=mk ⟨23828017,48,[(2143,1),(11119,1)],2,0,21⟩ [] (by decide +kernel)
def c1785:=mk ⟨23954870,48,[(2,1),(5,1),(17,1),(29,1),(43,1),(113,1)],2,0,14015017019006019020023010021011012015001021023012014015017004017018021008020022009023010013⟩ [c1675] (by decide +kernel)
def c1786:=mk ⟨24724318,48,[(2,1),(12362159,1)],2,0,1⟩ [c1678] (by decide +kernel)
def c1787:=mk ⟨24821086,48,[(2,1),(643,1),(19301,1)],2,0,20001018⟩ [c1679] (by decide +kernel)
def c1788:=mk ⟨25465612,48,[(2,2),(73,1),(87211,1)],2,0,15003014001012⟩ [c1577,c1683] (by decide +kernel)
def c1789:=mk ⟨25719740,48,[(2,2),(5,1),(157,1),(8191,1)],2,0,22008017003020006015001018004014⟩ [c1684] (by decide +kernel)
def c1790:=mk ⟨26226452,48,[(2,2),(7,1),(936659,1)],2,0,9003007001005⟩ [c1688] (by decide +kernel)
def c1791:=mk ⟨26424166,48,[(2,1),(1613,1),(8191,1)],2,0,22001020⟩ [c1690] (by decide +kernel)
def c1792:=mk ⟨26430618,48,[(2,1),(3,1),(1613,1),(2731,1)],2,0,4022001023002020021⟩ [c1501,c1628,c1692] (by decide +kernel)
def c1793:=mk ⟨26531411,48,[(3251,1),(8161,1)],2,0,22⟩ [] (by decide +kernel)
def c1794:=mk ⟨26781161,48,[(11,1),(601,1),(4051,1)],2,0,6017022⟩ [] (by decide +kernel)
def c1795:=mk ⟨26843545,48,[(5,1),(173,1),(31033,1)],2,0,18004014⟩ [] (by decide +kernel)
def c1796:=mk ⟨26843546,48,[(2,1),(53,1),(157,1),(1613,1)],2,0,12015022001011014020⟩ [c1697] (by decide +kernel)
def c1797:=mk ⟨26922730,48,[(2,1),(5,1),(17,1),(29,1),(43,1),(127,1)],2,0,23014015016019006018020023009021011012015001021022012013014017004017018021008019022009010013⟩ [c1699] (by decide +kernel)
def c1798:=mk ⟨27000626,48,[(2,1),(103,1),(131071,1)],2,0,14001012⟩ [c1702] (by decide +kernel)
def c1799:=mk ⟨27877761,48,[(3,2),(37,1),(83717,1)],2,0,15005012002009⟩ [c1444,c1645] (by decide +kernel)
def c1800:=mk ⟨27952808,48,[(2,3),(13,1),(268777,1)],2,0,12005010003008001006⟩ [c1713] (by decide +kernel)
def c1801:=mk ⟨28027162,48,[(2,1),(31,1),(251,1),(1801,1)],2,0,11017022001009015020⟩ [c1716] (by decide +kernel)
def c1802:=mk ⟨28058286,48,[(2,1),(3,1),(31,1),(251,1),(601,1)],2,0,14020022004011017019001012018020002009015017⟩ [c1522,c1646,c1718] (by decide +kernel)
def c1803:=mk ⟨28256364,48,[(2,2),(3,4),(87211,1)],2,0,15012009006003013010007004001011008005002⟩ [c879,c1006,c1096,c1214,c1316,c1448,c1523,c1648,c1719] (by decide +kernel)
def c1804:=mk ⟨28300171,48,[(3209,1),(8819,1)],2,0,21⟩ [] (by decide +kernel)
def c1805:=mk ⟨28300172,49,[(2,2),(17,1),(29,1),(113,1),(127,1)],3,1000,21012013017018003019023024010012015016001018021022008023023010013014⟩ [c1,c5,c24,c49,c74,c77,c209,c280,c1591,c1721,c1804] (by decide +kernel)
def c1806:=mk ⟨28366956,48,[(2,2),(3,3),(262657,1)],2,0,12009006003010007004001008005002⟩ [c1104,c1222,c1319,c1449,c1525,c1649,c1722] (by decide +kernel)
def c1807:=mk ⟨28648813,48,[(739,1),(38767,1)],2,0,18⟩ [] (by decide +kernel)
def c1808:=mk ⟨28717482,49,[(2,1),(3,1),(29,1),(151,1),(1093,1)],2,0,15019004012016021001013017022002024010014019⟩ [c1,c5,c11,c30,c1531,c1652,c1723] (by decide +kernel)
def c1809:=mk ⟨28717483,50,[(59,1),(233,1),(2089,1)],3,1000,13016022⟩ [c6,c41,c201,c1808] (by decide +kernel)
def c1810:=mk ⟨30325882,49,[(2,1),(59,1),(233,1),(1103,1)],2,0,13017021001012015019⟩ [c6,c1730] (by decide +kernel)
def c1811:=mk ⟨31471742,49,[(2,1),(15735871,1)],2,0,1⟩ [c1732] (by decide +kernel)
def c1812:=mk ⟨31471743,50,[(3,1),(17,1),(43,1),(113,1),(127,1)],3,1000,22011014017017002019022022008025025011014014⟩ [c16,c24,c54,c61,c184,c209,c294,c307,c1125,c1345,c1657,c1811] (by decide +kernel)
def c1813:=mk ⟨31520831,49,[(31,1),(251,1),(4051,1)],2,0,10015023⟩ [c2] (by decide +kernel)
def c1814:=mk ⟨31580642,49,[(2,1),(15790321,1)],2,0,1⟩ [c1735] (by decide +kernel)
def c1815:=mk ⟨32965758,49,[(2,1),(3,3),(7,1),(87211,1)],2,0,16010013007010004007001014008011005008002005⟩ [c879,c1096,c1119,c1250,c1316,c1339,c1470,c1523,c1547,c1664,c1738] (by decide +kernel)
def c1816:=mk ⟨33094782,49,[(2,1),(3,2),(7,1),(262657,1)],2,0,13007010004007001011005008002005⟩ [c1104,c1319,c1342,c1473,c1525,c1550,c1665,c1740] (by decide +kernel)
def c1817:=mk ⟨33554431,49,[(31,1),(601,1),(1801,1)],2,0,9018021⟩ [] (by decide +kernel)
def c1818:=mk ⟨33554432,49,[(2,25)],2,0,23021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741] (by decide +kernel)
def c1819:=mk ⟨33986463,49,[(3,1),(7,1),(29,1),(55807,1)],2,0,18008012002015005009⟩ [c1668] (by decide +kernel)
def c1820:=mk ⟨34797189,49,[(3,1),(7,1),(19,1),(87211,1)],2,0,16008011002013005008⟩ [c1670] (by decide +kernel)
def c1821:=mk ⟨34933380,49,[(2,2),(3,1),(5,1),(582223,1)],2,0,11006008003009004006001007002004⟩ [c1424,c1556,c1625,c1671,c1746] (by decide +kernel)
def c1822:=mk ⟨34933381,50,[(7,1),(19,1),(262657,1)],3,1000,14005008⟩ [c1342,c1537,c1821] (by decide +kernel)
def c1823:=mk ⟨35375214,49,[(2,1),(3,1),(7,1),(842267,1)],2,0,10004007001008002005⟩ [c1557,c1672,c1749] (by decide +kernel)
def c1824:=mk ⟨35375215,50,[(5,1),(17,1),(29,1),(113,1),(127,1)],3,1000,22013014018019004018022022008023023010014014⟩ [c1,c16,c24,c74,c88,c184,c209,c1355,c1591,c1823] (by decide +kernel)
def c1825:=mk ⟨35791394,49,[(2,1),(29,1),(43,1),(113,1),(127,1)],2,0,21011012015015001019022022009023024010013013⟩ [c1752] (by decide +kernel)
def c1826:=mk ⟨35932304,49,[(2,4),(53,1),(42373,1)],2,0,18007016005015003013001011⟩ [c1505,c1633,c1753] (by decide +kernel)
def c1827:=mk ⟨35932305,50,[(3,1),(5,1),(17,1),(29,1),(43,1),(113,1)],3,1000,16017019021007021022024011023013014017002022023013014016018004018019022008020023010024011014⟩ [c1,c11,c16,c36,c54,c74,c89,c163,c184,c329,c1146,c1365,c1385,c1594,c1675,c1826] (by decide +kernel)
def c1828:=mk ⟨35949058,49,[(2,1),(89,1),(201961,1)],2,0,14001012⟩ [c1755] (by decide +kernel)
def c1829:=mk ⟨38198418,49,[(2,1),(3,1),(73,1),(87211,1)],2,0,16004013001015002012⟩ [c1577,c1683,c1765] (by decide +kernel)
def c1830:=mk ⟨38347922,49,[(2,1),(73,1),(262657,1)],2,0,13001012⟩ [] (by decide +kernel)
def c1831:=mk ⟨38579610,49,[(2,1),(3,1),(5,1),(157,1),(8191,1)],2,0,23009018004020006015001021007016002018004013⟩ [c1684] (by decide +kernel)
def c1832:=mk ⟨39475802,49,[(2,1),(17,1),(131,1),(8863,1)],2,0,22009015001021007013⟩ [] (by decide +kernel)
def c1833:=mk ⟨39636248,49,[(2,3),(17,1),(291443,1)],2,0,13005011003009001007⟩ [] (by decide +kernel)
def c1834:=mk ⟨39636249,50,[(3,1),(1613,1),(8191,1)],3,1000,24002021⟩ [c1690,c1833] (by decide +kernel)
def c1835:=mk ⟨39923864,49,[(2,3),(19,1),(262657,1)],2,0,13005012003010001008⟩ [] (by decide +kernel)
def c1836:=mk ⟨40265318,49,[(2,1),(23,1),(875333,1)],2,0,10001008⟩ [] (by decide +kernel)
def c1837:=mk ⟨40265319,50,[(3,1),(53,1),(157,1),(1613,1)],3,1000,14017024002011014021⟩ [c1697,c1836] (by decide +kernel)
def c1838:=mk ⟨40384094,49,[(2,1),(37,1),(545731,1)],2,0,11001009⟩ [] (by decide +kernel)
def c1839:=mk ⟨40384095,50,[(3,1),(5,1),(17,1),(29,1),(43,1),(127,1)],3,1000,16017018021007020022011023013014017002022023013025014015018004017019022008020023010024011014⟩ [c1,c11,c24,c61,c209,c329,c1408,c1613,c1699,c1838] (by decide +kernel)
def c1840:=mk ⟨40788802,49,[(2,1),(20394401,1)],2,0,1⟩ [] (by decide +kernel)
def c1841:=mk ⟨41962323,49,[(3,1),(13,1),(1075957,1)],2,0,9002006⟩ [c1714] (by decide +kernel)
def c1842:=mk ⟨41962324,50,[(2,2),(17,1),(43,1),(113,1),(127,1)],3,1000,22012014017017003020023023010013015016001019021022008024024011013014⟩ [c24,c49,c209,c1657,c1769,c1841] (by decide +kernel)
def c1843:=mk ⟨42040743,49,[(3,1),(31,1),(251,1),(1801,1)],2,0,12018023002009015020⟩ [c1716] (by decide +kernel)
def c1844:=mk ⟨42450257,49,[(727,1),(58391,1)],2,0,18⟩ [] (by decide +kernel)
def c1845:=mk ⟨42450258,50,[(2,1),(3,1),(17,1),(29,1),(113,1),(127,1)],3,1000,22013014018019004019023023010011015016001020024024011013016017002017021022008023023010013014⟩ [c1,c11,c24,c49,c61,c110,c209,c346,c1591,c1721,c1771,c1844] (by decide +kernel)
def c1846:=mk ⟨42550434,49,[(2,1),(3,4),(262657,1)],2,0,13010007004001011008005002⟩ [c1104,c1319,c1525,c1722] (by decide +kernel)
def c1847:=mk ⟨43076224,50,[(2,7),(336533,1)],2,0,13011009007005003001⟩ [c992,c1138,c1272,c1406,c1544,c1661,c1773] (by decide +kernel)
def c1848:=mk ⟨44564821,50,[(7,1),(73,1),(87211,1)],2,0,17005012⟩ [c1577] (by decide +kernel)
def c1849:=mk ⟨44739243,50,[(3,3),(19,1),(87211,1)],2,0,17008014005011002008⟩ [c1326,c1534,c1726] (by decide +kernel)
def c1850:=mk ⟨44914347,50,[(3,2),(19,1),(262657,1)],2,0,14005011002008⟩ [c1537,c1728] (by decide +kernel)
def c1851:=mk ⟨45315284,50,[(2,2),(7,1),(29,1),(55807,1)],2,0,19009013003017007011001015005010⟩ [c1,c1668,c1779] (by decide +kernel)
def c1852:=mk ⟨45488822,50,[(2,1),(22744411,1)],2,0,1⟩ [c1781] (by decide +kernel)
def c1853:=mk ⟨45488823,51,[(3,1),(59,1),(233,1),(1103,1)],3,1000,15019023002012016020⟩ [c6,c31,c41,c100,c1730,c1852] (by decide +kernel)
def c1854:=mk ⟨47370962,50,[(2,1),(89,1),(266129,1)],2,0,14001012⟩ [c1783] (by decide +kernel)
def c1855:=mk ⟨47370963,51,[(3,1),(15790321,1)],3,1000,2⟩ [c1735,c1854] (by decide +kernel)
def c1856:=mk ⟨47909740,50,[(2,2),(5,1),(17,1),(29,1),(43,1),(113,1)],2,0,16017019021008021022012023013014017003023014016017019006019020023010022024011012015001022023012024014015017004017018021008020022009023010013⟩ [c1675,c1785] (by decide +kernel)
def c1857:=mk ⟨49448636,50,[(2,2),(12362159,1)],2,0,3001⟩ [c1678,c1786] (by decide +kernel)
def c1858:=mk ⟨49448637,51,[(3,4),(7,1),(87211,1)],3,1000,17011014008011005008002005⟩ [c756,c950,c1119,c1157,c1339,c1380,c1547,c1589,c1738,c1857] (by decide +kernel)
def c1859:=mk ⟨49642172,50,[(2,2),(643,1),(19301,1)],2,0,22003020001018⟩ [c1679,c1787] (by decide +kernel)
def c1860:=mk ⟨49642173,51,[(3,3),(7,1),(262657,1)],3,1000,14008011005008002005⟩ [c952,c1159,c1342,c1381,c1550,c1592,c1740,c1859] (by decide +kernel)
def c1861:=mk ⟨52452904,50,[(2,3),(7,1),(936659,1)],2,0,11005009003007001005⟩ [c1688,c1790] (by decide +kernel)
def c1862:=mk ⟨52452905,51,[(5,1),(17,1),(43,1),(113,1),(127,1)],3,1000,23013015018018004019021022008024024011014014⟩ [c16,c24,c209,c1442,c1657,c1861] (by decide +kernel)
def c1863:=mk ⟨52848332,50,[(2,2),(1613,1),(8191,1)],2,0,24003022001020⟩ [c1690,c1791] (by decide +kernel)
def c1864:=mk ⟨53062822,50,[(2,1),(3251,1),(8161,1)],2,0,24001022⟩ [c1793] (by decide +kernel)
def c1865:=mk ⟨53687090,50,[(2,1),(5,1),(173,1),(31033,1)],2,0,20006016001018004014⟩ [c1795] (by decide +kernel)
def c1866:=mk ⟨53687091,51,[(3,1),(29,1),(43,1),(113,1),(127,1)],3,1000,23013014017017002020023023010024024011014014⟩ [c1,c11,c16,c24,c54,c61,c1752,c1865] (by decide +kernel)
def c1867:=mk ⟨53687092,50,[(2,2),(53,1),(157,1),(1613,1)],2,0,14017024003013016022001011014020⟩ [c1697,c1796] (by decide +kernel)
def c1868:=mk ⟨53845460,50,[(2,2),(5,1),(17,1),(29,1),(43,1),(127,1)],2,0,16017018021008020022011023013014017003023024014015016019006019020023010021011012015001021022012024013014017004017018021008019022009023010013⟩ [c1699,c1797] (by decide +kernel)
def c1869:=mk ⟨55905616,50,[(2,4),(13,1),(268777,1)],2,0,14007012005010003008001007⟩ [c1713,c1800] (by decide +kernel)
def c1870:=mk ⟨55905617,51,[(23,1),(31,1),(89,1),(881,1)],3,1000,19021009022010013019⟩ [c2,c103,c1869] (by decide +kernel)
def c1871:=mk ⟨56512728,50,[(2,3),(3,4),(87211,1)],2,0,17014011008005015012009006003013010007004001011008005002⟩ [c879,c1006,c1096,c1142,c1214,c1316,c1357,c1448,c1523,c1572,c1648,c1719,c1761,c1803] (by decide +kernel)
def c1872:=mk ⟨56733912,50,[(2,3),(3,3),(262657,1)],2,0,14011008005012009006003010007004001008005002⟩ [c1104,c1222,c1319,c1362,c1449,c1525,c1573,c1649,c1722,c1762,c1806] (by decide +kernel)
def c1873:=mk ⟨57297626,50,[(2,1),(739,1),(38767,1)],2,0,20001018⟩ [c1807] (by decide +kernel)
def c1874:=mk ⟨57297627,51,[(3,2),(73,1),(87211,1)],3,1000,18005015002012⟩ [c1577,c1765,c1873] (by decide +kernel)
def c1875:=mk ⟨57434966,51,[(2,1),(59,1),(233,1),(2089,1)],2,0,14017023001012015021⟩ [c6,c19,c1809] (by decide +kernel)
def c1876:=mk ⟨57521883,51,[(3,1),(73,1),(262657,1)],2,0,15002012⟩ [c1766] (by decide +kernel)
def c1877:=mk ⟨62943486,51,[(2,1),(3,1),(17,1),(43,1),(113,1),(127,1)],2,0,23013015018018004020023023010012015015001021024024011014016017002018021021008024024011013014⟩ [c24,c61,c1657,c1769,c1812] (by decide +kernel)
def c1878:=mk ⟨63161284,51,[(2,2),(15790321,1)],2,0,3001⟩ [c1735,c1814] (by decide +kernel)
def c1879:=mk ⟨64659233,51,[(23,1),(881,1),(3191,1)],2,0,9019022⟩ [] (by decide +kernel)
def c1880:=mk ⟨65931516,51,[(2,2),(3,3),(7,1),(87211,1)],2,0,18012015009012006009003016010013007010004007001014008011005008002005⟩ [c879,c1006,c1096,c1119,c1214,c1250,c1316,c1339,c1393,c1448,c1470,c1523,c1547,c1600,c1648,c1664,c1738,c1775,c1815] (by decide +kernel)
def c1881:=mk ⟨66189564,51,[(2,2),(3,2),(7,1),(262657,1)],2,0,15009012006009003013007010004007001011005008002005⟩ [c1104,c1222,c1319,c1342,c1449,c1473,c1525,c1550,c1602,c1649,c1665,c1740,c1777,c1816] (by decide +kernel)
def c1882:=mk ⟨67108864,51,[(2,26)],2,0,25023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818] (by decide +kernel)
def c1883:=mk ⟨67108865,51,[(5,1),(53,1),(157,1),(1613,1)],2,0,15018025004011014020⟩ [c1697] (by decide +kernel)
def c1884:=mk ⟨67972926,51,[(2,1),(3,1),(7,1),(29,1),(55807,1)],2,0,20010014004017007011001018008012002015005009⟩ [c1668,c1779,c1819] (by decide +kernel)
def c1885:=mk ⟨68157311,51,[(53,1),(157,1),(8191,1)],2,0,11014025⟩ [] (by decide +kernel)
def c1886:=mk ⟨68173953,51,[(3,1),(53,1),(157,1),(2731,1)],2,0,14017025002011014022⟩ [c1780] (by decide +kernel)
def c1887:=mk ⟨69594378,51,[(2,1),(3,1),(7,1),(19,1),(87211,1)],2,0,18010013004015007010001017008011002014005008⟩ [c1670,c1782,c1820] (by decide +kernel)
def c1888:=mk ⟨69866762,51,[(2,1),(7,1),(19,1),(262657,1)],2,0,15007010001014005008⟩ [c1822] (by decide +kernel)
def c1889:=mk ⟨70750430,51,[(2,1),(5,1),(17,1),(29,1),(113,1),(127,1)],2,0,23014015019020006019023023010024024011015015001021012014017018004017021021008022023009013013⟩ [c1721,c1824] (by decide +kernel)
def c1890:=mk ⟨71582788,51,[(2,2),(29,1),(43,1),(113,1),(127,1)],2,0,23013014017017003021024024011012015015001020022023009023024010013013⟩ [c1752,c1825] (by decide +kernel)
def c1891:=mk ⟨71864610,51,[(2,1),(3,1),(5,1),(17,1),(29,1),(43,1),(113,1)],2,0,17018020022009022023013024014015018004023024014015017019006019020023010021024011012015001024015017018020007020021024011023012013016002021023012024014015017004017018021008020022009023010013⟩ [c1675,c1785,c1827] (by decide +kernel)
def c1892:=mk ⟨76396836,51,[(2,2),(3,1),(73,1),(87211,1)],2,0,18006015003017004014001015002012⟩ [c1577,c1683,c1765,c1788,c1829] (by decide +kernel)
def c1893:=mk ⟨76695844,51,[(2,2),(73,1),(262657,1)],2,0,15003014001012⟩ [c1830] (by decide +kernel)
def c1894:=mk ⟨78679357,51,[(277,1),(284041,1)],2,0,15⟩ [] (by decide +kernel)
def c1895:=mk ⟨78951604,51,[(2,2),(17,1),(131,1),(8863,1)],2,0,11017003023009015001021008013024⟩ [c1832] (by decide +kernel)
def c1896:=mk ⟨78951605,52,[(5,1),(15790321,1)],3,1000,4⟩ [c1735,c1895] (by decide +kernel)
def c1897:=mk ⟨79272498,51,[(2,1),(3,1),(1613,1),(8191,1)],2,0,4022001023002020024⟩ [c1690,c1791,c1834] (by decide +kernel)
def c1898:=mk ⟨80530638,51,[(2,1),(3,1),(53,1),(157,1),(1613,1)],2,0,15018004012015022001014017023002024011014020⟩ [c1697,c1796,c1837] (by decide +kernel)
def c1899:=mk ⟨80768190,51,[(2,1),(3,1),(5,1),(17,1),(29,1),(43,1),(127,1)],2,0,17018019022009021023012024014015018004023024014015016019006018020023009021024011012015001024015016017020007020021024011022012013016002021022012024013014017004017018021008019022009023010013⟩ [c1699,c1797,c1839] (by decide +kernel)
def c1900:=mk ⟨85100868,51,[(2,2),(3,4),(262657,1)],2,0,15012009006003013010007004001011008005002⟩ [c1104,c1222,c1319,c1449,c1525,c1649,c1722,c1806,c1846] (by decide +kernel)
def c1901:=mk ⟨86152448,52,[(2,8),(336533,1)],2,0,15013011009007005003001⟩ [c992,c1138,c1272,c1406,c1544,c1661,c1773,c1847] (by decide +kernel)
def c1902:=mk ⟨86152449,53,[(3,1),(59,1),(233,1),(2089,1)],3,1000,16019025002013016022⟩ [c6,c31,c41,c100,c201,c331,c1809,c1901] (by decide +kernel)
def c1903:=mk ⟨87149401,52,[(31,1),(881,1),(3191,1)],2,0,10019022⟩ [c2] (by decide +kernel)
def c1904:=mk ⟨89478485,52,[(5,1),(29,1),(43,1),(113,1),(127,1)],2,0,24014015018018004020022023010024024011013014⟩ [c1,c24,c1752] (by decide +kernel)
def c1905:=mk ⟨90977646,52,[(2,1),(3,1),(59,1),(233,1),(1103,1)],2,0,16020024004013017021001015018022002012015019⟩ [c6,c31,c1730,c1810,c1853] (by decide +kernel)
def c1906:=mk ⟨94741926,52,[(2,1),(3,1),(15790321,1)],2,0,4001002⟩ [c1735,c1814,c1855] (by decide +kernel)
def c1907:=mk ⟨98897274,52,[(2,1),(3,4),(7,1),(87211,1)],2,0,19013016010013007010004007001017011014008011005008002005⟩ [c879,c1096,c1119,c1250,c1316,c1339,c1470,c1523,c1547,c1664,c1719,c1738,c1815,c1858] (by decide +kernel)
def c1908:=mk ⟨99284346,52,[(2,1),(3,3),(7,1),(262657,1)],2,0,16010013007010004007001014008011005008002005⟩ [c1104,c1319,c1342,c1473,c1525,c1550,c1665,c1722,c1740,c1816,c1860] (by decide +kernel)
def c1909:=mk ⟨104391567,52,[(3,2),(7,1),(19,1),(87211,1)],2,0,19011014005016008011002013005008⟩ [c1670,c1820] (by decide +kernel)
def c1910:=mk ⟨104800143,52,[(3,1),(7,1),(19,1),(262657,1)],2,0,16008011002013005008⟩ [c1822] (by decide +kernel)
def c1911:=mk ⟨104905810,52,[(2,1),(5,1),(17,1),(43,1),(113,1),(127,1)],2,0,24014016019019006020022023010025012015015001022025012015017018004018021021008023024010013013⟩ [c1862] (by decide +kernel)
def c1912:=mk ⟨106125644,52,[(2,2),(3251,1),(8161,1)],2,0,3024001022025⟩ [c1793,c1864] (by decide +kernel)
def c1913:=mk ⟨106125645,53,[(3,1),(5,1),(17,1),(29,1),(113,1),(127,1)],3,1000,25016017021022007021025025011026013017017002022026013014018019004018022022008023023010014014⟩ [c1,c11,c16,c24,c54,c61,c74,c88,c163,c183,c184,c209,c314,c342,c1355,c1569,c1591,c1771,c1824,c1912] (by decide +kernel)
def c1914:=mk ⟨107374182,52,[(2,1),(3,1),(29,1),(43,1),(113,1),(127,1)],2,0,24014015018018004021024024011025012015015001022025012013016016002019022022009023024010013013⟩ [c1752,c1825,c1866] (by decide +kernel)
def c1915:=mk ⟨111811234,52,[(2,1),(23,1),(31,1),(89,1),(881,1)],2,0,20022010023011014020001018021008021009012018⟩ [c1870] (by decide +kernel)
def c1916:=mk ⟨114595254,52,[(2,1),(3,2),(73,1),(87211,1)],2,0,19007016004013001018005015002012⟩ [c1577,c1683,c1765,c1829,c1874] (by decide +kernel)
def c1917:=mk ⟨115043766,52,[(2,1),(3,1),(73,1),(262657,1)],2,0,16004013001015002012⟩ [c1830] (by decide +kernel)
def c1918:=mk ⟨119304647,52,[(7,1),(11,1),(31,1),(151,1),(331,1)],2,0,21012014019021005016020022006023025009013015⟩ [] (by decide +kernel)
def c1919:=mk ⟨119771592,52,[(2,3),(3,1),(19,1),(262657,1)],2,0,16008013005015006012003013004010001011002008⟩ [c1835] (by decide +kernel)
def c1920:=mk ⟨120961657,52,[(19,1),(73,1),(87211,1)],2,0,19008011⟩ [] (by decide +kernel)
def c1921:=mk ⟨134217727,53,[(7,1),(73,1),(262657,1)],2,0,17005012⟩ [] (by decide +kernel)
def c1922:=mk ⟨134217728,53,[(2,27)],2,0,25023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882] (by decide +kernel)
def c1923:=mk ⟨134743041,53,[(3,3),(19,1),(262657,1)],2,0,17008014005011002008⟩ [c1537,c1728,c1850] (by decide +kernel)
def c1924:=mk ⟨135945852,53,[(2,2),(3,1),(7,1),(29,1),(55807,1)],2,0,22012016006019009013003020010014004017007011001018008013002015005010⟩ [c1,c11,c1668,c1779,c1819,c1851,c1884] (by decide +kernel)
def c1925:=mk ⟨135945853,54,[(59,1),(1103,1),(2089,1)],3,1000,12020022⟩ [c6,c201,c1924] (by decide +kernel)
def c1926:=mk ⟨139733524,53,[(2,2),(7,1),(19,1),(262657,1)],2,0,17009012003016007010001014005008⟩ [c1822,c1888] (by decide +kernel)
def c1927:=mk ⟨141500860,53,[(2,2),(5,1),(17,1),(29,1),(113,1),(127,1)],2,0,25016017021022008021025025012013017017003023014016019020006019023023010024025011015015001022025026012014017018004017021021008022023009013013⟩ [c1721,c1805,c1824,c1889] (by decide +kernel)
def c1928:=mk ⟨143998193,53,[(23,1),(31,1),(201961,1)],2,0,18009010⟩ [c2] (by decide +kernel)
def c1929:=mk ⟨148926519,53,[(3,4),(7,1),(262657,1)],2,0,17011014008011005008002005⟩ [c1342,c1550,c1740,c1860] (by decide +kernel)
def c1930:=mk ⟨157358714,53,[(2,1),(277,1),(284041,1)],2,0,17001015⟩ [c1894] (by decide +kernel)
def c1931:=mk ⟨157358715,54,[(3,1),(5,1),(17,1),(43,1),(113,1),(127,1)],3,1000,26016018021021007022024025011014017017002023026026013015018018004019021022008024024011014014⟩ [c16,c24,c54,c61,c209,c342,c1442,c1643,c1657,c1812,c1862,c1930] (by decide +kernel)
def c1932:=mk ⟨157903210,53,[(2,1),(5,1),(15790321,1)],2,0,6001004⟩ [c1896] (by decide +kernel)
def c1933:=mk ⟨171892881,53,[(3,3),(73,1),(87211,1)],2,0,20008017005014002011⟩ [c1577,c1765,c1874] (by decide +kernel)
def c1934:=mk ⟨172304898,54,[(2,1),(3,1),(59,1),(233,1),(2089,1)],2,0,17020026004014017023001015018024002012015021⟩ [c6,c19,c31,c58,c1809,c1875,c1902] (by decide +kernel)
def c1935:=mk ⟨178956971,54,[(59,1),(3033169,1)],2,0,12⟩ [c6] (by decide +kernel)
def c1936:=mk ⟨202491287,54,[(23,1),(31,1),(89,1),(3191,1)],2,0,18021009022009012022⟩ [] (by decide +kernel)
def c1937:=mk ⟨209811620,54,[(2,2),(5,1),(17,1),(43,1),(113,1),(127,1)],2,0,16018021021008022024025012014017017003024014017019020006020023023010025026012015015001023025026012015017018004018021021008023024010026013013⟩ [c1842,c1862,c1911] (by decide +kernel)
def c1938:=mk ⟨212251290,54,[(2,1),(3,1),(5,1),(17,1),(29,1),(113,1),(127,1)],2,0,17018022023009022026026013014018018004023014015019020006019023023010024024011015015001024015017020021007020024024011025026012016016002021025026012014017018004017021021008022023009026013013⟩ [c1721,c1824,c1845,c1889,c1913] (by decide +kernel)
def c1939:=mk ⟨236854815,54,[(3,1),(5,1),(15790321,1)],2,0,7002004⟩ [c1896] (by decide +kernel)
def c1940:=mk ⟨250203119,54,[(89,1),(881,1),(3191,1)],2,0,12018022⟩ [] (by decide +kernel)
def c1941:=mk ⟨268435456,55,[(2,28)],2,0,27025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922] (by decide +kernel)
def c1942:=mk ⟨268435457,55,[(17,1),(15790321,1)],2,0,8⟩ [] (by decide +kernel)
def c1943:=mk ⟨271891706,55,[(2,1),(59,1),(1103,1),(2089,1)],2,0,13021023001012019021⟩ [c6,c1925] (by decide +kernel)
def c1944:=mk ⟨304226849,55,[(17,1),(29,1),(43,1),(113,1),(127,1)],2,0,17018021021008019022022009023024010026013013⟩ [] (by decide +kernel)
def c1945:=mk ⟨314717430,55,[(2,1),(3,1),(5,1),(17,1),(43,1),(113,1),(127,1)],2,0,17019022022009023025026013015018018004024014016019019006020022023010025025012015015001025015018020021007021024024011026027013016016002022025025012015017018004018021021008023024010026013013⟩ [c1862,c1911,c1931] (by decide +kernel)
def c1946:=mk ⟨357913940,55,[(2,2),(5,1),(29,1),(43,1),(113,1),(127,1)],2,0,17018021021008023025026013014016017003025015016019019006021024024011025025012015015001024026027013014017017004019022022009023023010026013013⟩ [] (by decide +kernel)
def c1947:=mk ⟨357913941,55,[(3,1),(7,1),(11,1),(31,1),(151,1),(331,1)],2,0,24015017022024008019023025009026012016018002021025012014019021005016020022006023025009013015⟩ [c1918] (by decide +kernel)
def c1948:=mk ⟨357913942,55,[(2,1),(59,1),(3033169,1)],2,0,13001011⟩ [] (by decide +kernel)
def c1949:=mk ⟨363595115,55,[(5,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,19021023024011022024025012025014016017004024026015016018019007018019021007021022009024011012⟩ [] (by decide +kernel)
def c1950:=mk ⟨407837559,56,[(3,1),(59,1),(1103,1),(2089,1)],2,0,14022024002011019021⟩ [c1925] (by decide +kernel)
def c1951:=mk ⟨509033161,56,[(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,20022024025012023025026013026015017018005025026015017018019007017019020008021022010024011013⟩ [] (by decide +kernel)
def c1952:=mk ⟨510670565,56,[(5,1),(17,1),(97,1),(241,1),(257,1)],2,0,24027027012017019019004020022023007012015015⟩ [] (by decide +kernel)
def c1953:=mk ⟨536870911,57,[(233,1),(1103,1),(2089,1)],2,0,15020021⟩ [] (by decide +kernel)
def c1954:=mk ⟨536870912,57,[(2,29)],2,0,27025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941] (by decide +kernel)
def c1955:=mk ⟨536870913,57,[(3,1),(59,1),(3033169,1)],2,0,15002012⟩ [c6,c31,c1935] (by decide +kernel)
def c1956:=mk ⟨706728377,57,[(233,1),(3033169,1)],2,0,15⟩ [] (by decide +kernel)
def c1957:=mk ⟨714938791,57,[(7,1),(17,1),(97,1),(241,1),(257,1)],2,0,25013018020020005020023023008027027012015015⟩ [] (by decide +kernel)
def c1958:=mk ⟨1073741823,58,[(3,2),(7,1),(11,1),(31,1),(151,1),(331,1)],2,0,27018020025027011022026012015019021005024015017022024008019023025009026028012016018002021025027012028014019021005016020022006023025009013015⟩ [c1918,c1947] (by decide +kernel)
def c1959:=mk ⟨1073741824,59,[(2,30)],3,1000,29027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1958] (by decide +kernel)
def c1960:=mk ⟨1090785345,58,[(3,1),(5,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,22024026027014025027028015017019020007027018019021022010021022024010024025012027014015002019021023024011022024025012025027014016017004024026027015016018019007018019021007021022009024011012⟩ [c1949] (by decide +kernel)
def c1961:=mk ⟨1431655765,59,[(5,1),(17,1),(257,1),(65537,1)],2,0,27012019004023008015⟩ [] (by decide +kernel)
def c1962:=mk ⟨1527099483,59,[(3,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,23025027028015026028016018020021008028018020021022010020022023011024025013027014016002020022024025012023025026013026028015017018005025026028015028017018019007017019020008021022010024011013⟩ [c1951] (by decide +kernel)
def c1963:=mk ⟨1532011695,59,[(3,1),(5,1),(17,1),(97,1),(241,1),(257,1)],2,0,27015020022022007023025026010015018018002024027027012017019019004020022023007027027012015015⟩ [c1952] (by decide +kernel)
def c1964:=mk ⟨2144816373,60,[(3,1),(7,1),(17,1),(97,1),(241,1),(257,1)],2,0,28016021023023008023026026011015018018002025028028013018020020005020023023008027027012015015⟩ [c1957] (by decide +kernel)
def c1965:=mk ⟨2147483647,60,[(2147483647,1)],2,0,0⟩ [] (by decide +kernel)
def c1966:=mk ⟨2147483648,61,[(2,31)],3,1000,29027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1965] (by decide +kernel)
def c1967:=mk ⟨2545165805,61,[(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,25027029030017028030018020022023010030020022023024012022024025013026027015029016018004021022024025013024025027013027028015017018005025027028015029017019020007018020021008022023010025012013⟩ [c1949,c1951] (by decide +kernel)
def c1968:=mk ⟨3272356035,61,[(3,2),(5,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,25027029017028018020022023010021022024025013024025027013027028015017018005022024026027014025027028015028017019020007027029018019021022010021022024010024025012027014015002029019021023024011022024025012025027014028016017004024026027015028029016018019007029018019021007021022009024011012⟩ [c1949,c1960] (by decide +kernel)
def c1969:=mk ⟨3574693955,62,[(5,1),(7,1),(17,1),(97,1),(241,1),(257,1)],2,0,30018023025025010025028028013017020020004026028029013018021021005020023023008028028013015016⟩ [c1952,c1957] (by decide +kernel)
def c1970:=mk ⟨4294967295,62,[(3,1),(5,1),(17,1),(257,1),(65537,1)],2,0,30015022007026011018002027012019004023008015⟩ [c1961] (by decide +kernel)
def c1971:=mk ⟨4294967296,63,[(2,32)],3,1000,31029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1970] (by decide +kernel)
def c1972:=mk ⟨4581298449,62,[(3,2),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,26028030018029019021023024011021023024025013023025026014027028016017019005023025027028015026028029016029018020021008028029018020021022010020022023011024025013027014016002030020022024025012023025026013026028015029017018005025026028015028029017018019007029017019020008021022010024011013⟩ [c1951,c1962] (by decide +kernel)
def c1973:=mk ⟨4596035085,62,[(3,2),(5,1),(17,1),(97,1),(241,1),(257,1)],2,0,18023025025010026028029013018021021005027030030015020022022007023025026010015018018002024027027012017019019004020022023007027027012030015015⟩ [c1952,c1963] (by decide +kernel)
def c1974:=mk ⟨5726623061,63,[(131071,1),(43691,1)],2,0,29⟩ [] (by decide +kernel)
def c1975:=mk ⟨6434449119,63,[(3,2),(7,1),(17,1),(97,1),(241,1),(257,1)],2,0,19024026026011026029029014018021021005028016021023023008023026026011030030015018018002025028028013018020020005020023023008027027012030015015⟩ [c1957,c1964] (by decide +kernel)
def c1976:=mk ⟨6663706835,63,[(5,1),(17,1),(31,1),(41,1),(61681,1)],2,0,21022012024014014004027017018007019009010030⟩ [] (by decide +kernel)
def c1977:=mk ⟨7635497415,64,[(3,1),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,28030020031021023025026013023025026027015025027028016029030018019021007024025027028016027028030016030031018020021008028030031018020022023010021023024011025026013028015016002025027029030017028030031018020022023010030020022023024012022024025013026027015029016018004030021022024025013024025027013027028015030017018005025027028015029030017019020007030031018020021008022023010025012013⟩ [c1949,c1951,c1960,c1962,c1967] (by decide +kernel)
def c1978:=mk ⟨8589934591,64,[(7,1),(23,1),(89,1),(599479,1)],2,0,26014018005021009012⟩ [] (by decide +kernel)
def c1979:=mk ⟨8589934592,65,[(2,33)],3,1000,31029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1978] (by decide +kernel)
def c1980:=mk ⟨9817068105,64,[(3,3),(5,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,28030020031021023025026013024025027028016027028030016030018020021008025027029030017028030031018020022023010030021022024025013024025027013027028015030017018005022024026027014025027028015028030017019020007027029030018019021022010021022024010024025012027014015002029031019021023024011022024025012025027014028016017004024026027015028029016018019007029030018019021007021022009024011012⟩ [c1949,c1960,c1968] (by decide +kernel)
def c1981:=mk ⟨9972894583,64,[(43,1),(127,1),(337,1),(5419,1)],2,0,23026010029013015023⟩ [] (by decide +kernel)
def c1982:=mk ⟨10180663220,64,[(2,2),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,28030020031021023025026013023025026027015025027028016029030018019021008024025027028016027028030016030018020021009028030018020022023010021023024011025026013028015016003026028030031018029031019021023024011031021023024025013024025027014027028016030018019006022024025027014025027028015028029016018019007026028029016030018020021008019021022009023024011026013014001024026028029016027029030017031019021022009029031019021022024011022024025012025027014028016017004030020022024025012023025026013026027015029016018005024026027015028029016018019006029030017019020007021022009024011012⟩ [] (by decide +kernel)
def c1983:=mk ⟨10724081865,65,[(3,1),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1)],2,0,21026028028013028031031016020023023007029031032016021024024008023026026011031031016018019002030018023025025010025028028013017020020004026028029013018021021005020023023008028028013031015016⟩ [c1952,c1957,c1963,c1964,c1969] (by decide +kernel)
def c1984:=mk ⟨13743895347,65,[(3,3),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,29031021022024026027014024026027028016026028029017030031019020022008026028030031018029031019021023024011031021023024025013023025026014027028016030017019005023025027028015026028029016029031018020021008028029031018031020021022010020022023011024025013027014016002030020022024025012023025026013026028015029017018005025026028015028029017031018019007029030017019020008021022010024011013⟩ [c1951,c1962,c1972] (by decide +kernel)
def c1985:=mk ⟨17179869183,66,[(3,1),(131071,1),(43691,1)],2,0,2032029⟩ [c1974] (by decide +kernel)
def c1986:=mk ⟨17179869184,67,[(2,34)],3,1000,33031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1985] (by decide +kernel)
def c1987:=mk ⟨19991120505,66,[(3,1),(5,1),(17,1),(31,1),(41,1),(61681,1)],2,0,24025015027017017007030020021010022012013002031021022012024014014004027017018007019009010030⟩ [c1976] (by decide +kernel)
def c1988:=mk ⟨22906492245,67,[(3,2),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,31023024026028029016026028029030018028030031019032021022024010027028030031019030031033019021023024011031021023025026013024026027014028029016031018019005028030032033020031033021023025026013033023025026027015025027028016029030018032019021007024025027028016027028030016030031018020021008028030031018032020022023010021023024011025026013028015016002025027029030017028030031018031033020022023010030031033020022023024012022024025013026027015029016018004030032021022024025013024025027013027028015030017018005025027028015029030017032019020007030031018033020021008022023010025012013⟩ [c1949,c1951,c1960,c1962,c1967,c1968,c1972,c1977] (by decide +kernel)
def c1989:=mk ⟨29918683749,67,[(3,1),(43,1),(127,1),(337,1),(5419,1)],2,0,26029013032016018026002023026010029013015023⟩ [c1981] (by decide +kernel)
def c1990:=mk ⟨30541989660,67,[(2,2),(3,1),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,31023024026028029016026028029030018028030031019032021022024011027028030031019030031033019021023024012031021023025026013024026027014028029016031018019006028030032020031021023025026013023025026027015025027028016029030018032019021008024025027028016027028030016030031018020021009028030031018032020022023010021023024011025026013028015016003029031021032022024026027014024026027028016027028030017030031019021022009025027028030017028030031018031032019021022010029031032019021023024011022024025012026027014029016017004026028030031018029031032019021023024011031021023024025013024025027014027028016030018019006031022024025027014025027028015028029016031018019007026028029016030031018020021008031032019021022009023024011026013014001027029031032019030032020022024025012032022024025027014025027028015028030017031019020007023025027028015026028029016029030018032019021008027029030018031032019021022009032020022023010024025012027014015002024026028029016027029030017031032019021022009029031032019021022024011022024025012025027014028016017004030031020022024025012023025026013026027015029016018005024026027015028029016031018019006029030017032019020007021022009024011012⟩ [c1982] (by decide +kernel)
def c1991:=mk ⟨32172245595,68,[(3,2),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1)],2,0,24029031031016031019023026026010032019024027027011026029029014019021022005033021026028028013028031031016020023023007029031032016021024024008023026026011031031016018019002030033033018023025025010025028028013032032017020020004026028029013033033018021021005020023023008028028013031015016⟩ [c1952,c1957,c1963,c1964,c1969,c1973,c1975,c1983] (by decide +kernel)
def c1992:=mk ⟨34359738367,68,[(31,1),(71,1),(127,1),(122921,1)],2,0,21023010025012013032⟩ [c2] (by decide +kernel)
def c1993:=mk ⟨34359738368,69,[(2,35)],3,1000,33031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1992] (by decide +kernel)
def c1994:=mk ⟨68719476735,70,[(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,34026027029031032019029031032033021031033022024025027013030031033022033034022024026027014034024026028029016027029030017031032019034021022008031033023034024026028029016026028029030018028030031019032033021022024010027028030031019030031033019033034021023024011031033034021023025026013024026027014028029016031018019005028030032033020031033034021023025026013033023025026027015025027028016029030018032019021007033024025027028016027028030016030031018033020021008028030031018032033020022023010033034021023024011025026013028015016002025027029030017028030031018031033020022023010030031033020033022023024012034022024025013026027015029016018004030032033021034022024025013024025027013027028015030017018005025027028015029030017032019020007030031018033020021008022023010025012013⟩ [c1949,c1951,c1960,c1962,c1967,c1968,c1972,c1977,c1980,c1984,c1988] (by decide +kernel)
def c1995:=mk ⟨68719476736,71,[(2,36)],3,1000,35033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1994] (by decide +kernel)
def c1996:=mk ⟨69810262081,70,[(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,29032016019021029005024026034010029013016024⟩ [c1981] (by decide +kernel)
def c1997:=mk ⟨73300775185,70,[(5,1),(11,1),(17,1),(31,1),(41,1),(61681,1)],2,0,28029019031021021011032022022012024014015004034024025014026016017007027017018008019009010030⟩ [] (by decide +kernel)
def c1998:=mk ⟨78536544841,70,[(79,1),(8191,1),(121369,1)],2,0,12024032⟩ [] (by decide +kernel)
def c1999:=mk ⟨81445305761,70,[(467,1),(174401083,1)],2,0,16⟩ [] (by decide +kernel)
def c2000:=mk ⟨89756051247,70,[(3,2),(43,1),(127,1),(337,1),(5419,1)],2,0,29032016019021029005026029013032016018026002023026033010029013015023⟩ [c1981,c1989] (by decide +kernel)
def c2001:=mk ⟨91625968980,70,[(2,2),(3,2),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)],2,0,26027029031032019029031032033021031033022024025027014030031033022033022024026027015024026028029016027029030017031032019034021022009031033023034024026028029016026028029030018028030031019032033021022024011027028030031019030031033019033021023024012031033021023025026013024026027014028029016031018019006028030032033020031033034021023025026013033023025026027015025027028016029030018032019021008033024025027028016027028030016030031018033020021009028030031018032033020022023010033021023024011025026013028015016003032024025027029030017027029030031019030031033020033022024025012028030031033020031033034021022024025013032022024026027014025027028015029030017032019020007029031033034021032034022024026027014034024026027028016027028030017030031019033021022009025027028030017028030031018031032019021022010029031032019033021023024011022024025012026027014029016017004026028030031018029031032019033034021023024011031033034021023024025013024025027014027028016030018019006031033022024025027014025027028015028029016031018019007026028029016030031018033020021008031032019034021022009023024011026013014001030032034022033023025027028015025027028030017028030031018031033020022023010026028030031018029031032019032033021022024011030032033021022024025012023025026013027028015030017018005027029031032019030032033020034022024025012032034022024025027014025027028015028030017031019020007033023025027028015026028029016029030018032019021008027029030018031032019021022009032033020022023010024025012027014015002024026028029016027029030017031032019034021022009029031032019033034021022024011033022024025012025027014028016017004030031033020033022024025012023025026013026027015029016018005024026027015028029016031018019006029030017032019020007034021022009024011012⟩ [c1982,c1990] (by decide +kernel)
def c2002:=mk ⟨91625968981,71,[(174763,1),(524287,1)],3,1000,34⟩ [c883,c2001] (by decide +kernel)
def c2003:=mk ⟨92643783991,70,[(11,1),(31,1),(251,1),(601,1),(1801,1)],2,0,30033015021024027006024026029009032015017020⟩ [] (by decide +kernel)
def c2004:=mk ⟨92898906265,70,[(5,1),(11,1),(17,1),(99357119,1)],2,0,18010012004014006007⟩ [] (by decide +kernel)
def c2005:=mk ⟨121692596935,71,[(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(673,1)],2,0,24029031034016030032017022024027010031034019023026029011024027029012032034017019022004032020025027030012025028031013032017020023005027029032014034019022025007020022025007027030012032015017⟩ [] (by decide +kernel)
def c2006:=mk ⟨137438953471,72,[(223,1),(616318177,1)],2,0,15⟩ [] (by decide +kernel)
def c2007:=mk ⟨137438953472,73,[(2,37)],3,1000,35033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2006] (by decide +kernel)
def c2008:=mk ⟨160346057389,72,[(7,1),(262657,1),(87211,1)],2,0,5034031⟩ [] (by decide +kernel)
def c2009:=mk ⟨162139963543,72,[(73,1),(151,1),(631,1),(23311,1)],2,0,25029012031014018027⟩ [] (by decide +kernel)
def c2010:=mk ⟨162890611522,72,[(2,1),(467,1),(174401083,1)],2,0,18001017⟩ [c1999] (by decide +kernel)
def c2011:=mk ⟨183251937962,72,[(2,1),(174763,1),(524287,1)],2,0,35001033⟩ [c2002] (by decide +kernel)
def c2012:=mk ⟨185797812530,72,[(2,1),(5,1),(11,1),(17,1),(99357119,1)],2,0,20012014006016008009001018011012004014006007⟩ [c2004] (by decide +kernel)
def c2013:=mk ⟨186137616341,72,[(53,1),(157,1),(2731,1),(8191,1)],2,0,24032010035013021024⟩ [] (by decide +kernel)
def c2014:=mk ⟨209430786243,73,[(3,1),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,32035019022024032008027029013032016019027002029032016035019021029005024026034010029013016024⟩ [c1981,c1989,c1996] (by decide +kernel)
def c2015:=mk ⟨219902325555,73,[(3,1),(5,1),(11,1),(17,1),(31,1),(41,1),(61681,1)],2,0,31032022034024024014035025025015027017018007027028017029019020010030020021011022012013033002028029019031021021011032022022012024014015034004034024025014026016017007027017018008019009010030⟩ [c1997] (by decide +kernel)
def c2016:=mk ⟨244335917283,73,[(3,1),(467,1),(174401083,1)],2,0,19002016⟩ [c1999] (by decide +kernel)
def c2017:=mk ⟨252154174148,73,[(2,2),(233,1),(270551689,1)],2,0,18003016001015⟩ [] (by decide +kernel)
def c2018:=mk ⟨262815104305,73,[(5,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,24026026029011031032034016034019019022004034034019022022024007027027030012030032015033015017⟩ [] (by decide +kernel)
def c2019:=mk ⟨274877906942,73,[(2,1),(223,1),(616318177,1)],2,0,16001014⟩ [] (by decide +kernel)
def c2020:=mk ⟨274877906943,74,[(3,1),(174763,1),(524287,1)],3,1000,2034037⟩ [c883,c1100,c2002,c2019] (by decide +kernel)
def c2021:=mk ⟨274877906944,75,[(2,38)],4,2001000,37035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2019,c2020] (by decide +kernel)
def c2022:=mk ⟨277931351973,73,[(3,1),(11,1),(31,1),(251,1),(601,1),(1801,1)],2,0,33018024027030009027029032012035018020023002030033015021024027006024026029009032035015017020⟩ [c2003] (by decide +kernel)
def c2023:=mk ⟨278696718795,73,[(3,1),(5,1),(11,1),(17,1),(99357119,1)],2,0,21013015007017009010002018010012004014006007⟩ [c2004] (by decide +kernel)
def c2024:=mk ⟨279241048324,73,[(2,2),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,32035019022024032009027029013032016019027003030033017020022030007025027035012030015017025001028031015034018021028005023025033010028013015023⟩ [] (by decide +kernel)
def c2025:=mk ⟨322422653735,74,[(5,1),(7,1),(13,1),(17,1),(241,1),(257,1),(673,1)],2,0,25032032035017032033035017025025028010034034019026026029011027027030012035019020022004035035020027028030012028028031013035020020023005030030032015022022025007023023026008030033015033015018⟩ [] (by decide +kernel)
def c2026:=mk ⟨343681290245,74,[(5,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,25027027030012032032035017034019019022004035035020023023025008027028030012030033015033015018⟩ [] (by decide +kernel)
def c2027:=mk ⟨365077790805,74,[(3,1),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(673,1)],2,0,27032034019033035020025027030013034022026029032014027030032015035020022025007035023028030033015028031034016035020023026008030032035017022025028010023025028010030033015035018020002024029031034016030032035017022024027010031034019023026029011024027029012032034017019022004032035020025027030012025028031013032035017020023005027029032014034019022025007035020022025007027030012032015017⟩ [c2005] (by decide +kernel)
def c2028:=mk ⟨366503875924,74,[(2,2),(174763,1),(524287,1)],2,0,3035001033036⟩ [c2002,c2011] (by decide +kernel)
def c2029:=mk ⟨366503875925,75,[(5,2),(11,1),(17,1),(31,1),(41,1),(61681,1)],3,1000,33034024036026026016037027027017029019020009029030019031021022011032022023013024014015035004035024025015027017017007028018018008020010011031⟩ [c2,c378,c613,c1009,c1976,c1997,c2028] (by decide +kernel)
def c2030:=mk ⟨367941146027,74,[(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,25027027030012032033035017035020020023005034034019022022025007027027030012030032015032015017⟩ [] (by decide +kernel)
def c2031:=mk ⟨435225012913,75,[(19,1),(262657,1),(87211,1)],2,0,8034031⟩ [] (by decide +kernel)
def c2032:=mk ⟨441269804759,75,[(7,1),(233,1),(270551689,1)],2,0,20005015⟩ [] (by decide +kernel)
def c2033:=mk ⟨481038172167,75,[(3,1),(7,1),(262657,1),(87211,1)],2,0,8034002036005034031⟩ [c2008] (by decide +kernel)
def c2034:=mk ⟨481153806343,75,[(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,26028028031013033033036018035020020023005035035020023023026008027027030012030033015033015018⟩ [] (by decide +kernel)
def c2035:=mk ⟨481977699847,75,[(7,1),(31,1),(151,1),(631,1),(23311,1)],2,0,28032015036019023033005023027009031014018027⟩ [] (by decide +kernel)
def c2036:=mk ⟨488671834566,75,[(2,1),(3,1),(467,1),(174401083,1)],2,0,21004018001020002017⟩ [c1999,c2010,c2016] (by decide +kernel)
def c2037:=mk ⟨488671834567,76,[(7,2),(43,1),(127,1),(337,1),(5419,1)],3,1000,35022025027035011030032016035019022030005024027035011030037014017024⟩ [c24,c202,c327,c611,c612,c937,c1981,c1996,c2036] (by decide +kernel)
def c2038:=mk ⟨504308348296,75,[(2,3),(233,1),(270551689,1)],2,0,20005018003017001015⟩ [c2017] (by decide +kernel)
def c2039:=mk ⟨507762515065,75,[(5,1),(13,1),(2843,1),(2747707,1)],2,0,33011026004029007021⟩ [] (by decide +kernel)
def c2040:=mk ⟨549688713215,75,[(5,1),(53,1),(157,1),(1613,1),(8191,1)],2,0,29035015018024029004024030035011033013020024⟩ [] (by decide +kernel)
def c2041:=mk ⟨549755813886,75,[(2,1),(3,1),(174763,1),(524287,1)],2,0,4035001036002033036⟩ [c2002,c2011,c2020] (by decide +kernel)
def c2042:=mk ⟨549755813887,76,[(7,1),(79,1),(8191,1),(121369,1)],3,1000,18030005037013025033⟩ [c10,c1998,c2041] (by decide +kernel)
def c2043:=mk ⟨549755813888,77,[(2,39)],4,2001000,37035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2041,c2042] (by decide +kernel)
def c2044:=mk ⟨557393437590,75,[(2,1),(3,1),(5,1),(11,1),(17,1),(99357119,1)],2,0,23015017009019011012004020012014006016008009001021014015007017009010002018011012004014006007⟩ [c2004,c2012,c2023] (by decide +kernel)
def c2045:=mk ⟨558412849023,75,[(3,1),(53,1),(157,1),(2731,1),(8191,1)],2,0,27035013016024027002024032035010035013021024⟩ [c2013] (by decide +kernel)
def c2046:=mk ⟨558482096648,75,[(2,3),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,34021024026034011029031015034018021029005032035019022024032009027029014032017019027003030033017036020023030007025027035012030015017025001028031015034018021028005023026033010029036013015023⟩ [c2024] (by decide +kernel)
def c2047:=mk ⟨628292358729,76,[(3,2),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,35022025027035011030032016035019022030005032035019022024032008027029037013032016019027002029032016035019021029005024026034010029037013016024⟩ [c1981,c1989,c1996,c2000,c2014] (by decide +kernel)
def c2048:=mk ⟨733007751850,76,[(2,1),(5,2),(11,1),(17,1),(31,1),(41,1),(61681,1)],2,0,34035025037027027017028028018030020021010030031020032022023013033023024014025015016036006036025026016028018018008029019019009021011012032001032033023035025025015036026027016028018019009028029018030020021011031021022012024013014034004034024024014026016016036006027017018007019009010030⟩ [c2029] (by decide +kernel)
def c2049:=mk ⟨756462522444,76,[(2,2),(3,1),(233,1),(270551689,1)],2,0,21006018003019004016001018002015⟩ [c2017] (by decide +kernel)
def c2050:=mk ⟨788445312915,76,[(3,1),(5,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,27029029032014034035019022022025007022025025027010030030033015033035018036018020002024026026029011031032034016034037019037019022004034034037019037022022024007027027030012030032015033015017⟩ [c2018] (by decide +kernel)
def c2051:=mk ⟨836090156385,76,[(3,2),(5,1),(11,1),(17,1),(99357119,1)],2,0,24016018010020012013005021013015007017009010002018010012004014006007⟩ [c2004,c2023] (by decide +kernel)
def c2052:=mk ⟨837723144972,76,[(2,2),(3,1),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,35022025027035012030032016035019022030006032035019022024032009027029013032016019027003033036020023025033010028030015033018020028004030033017036020022030007025027035012030015017025001031034018037021024031008026028036013031016018026002028031015034018021028005023025033010028036013015023⟩ [c2024] (by decide +kernel)
def c2053:=mk ⟨882539609518,77,[(2,1),(7,1),(233,1),(270551689,1)],2,0,22007017001020005015⟩ [c2032] (by decide +kernel)
def c2054:=mk ⟨893571354637,77,[(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,28030030033015035035038020037022022025007035036020023023026008028028031013030033015033016018⟩ [] (by decide +kernel)
def c2055:=mk ⟨967267961205,77,[(3,1),(5,1),(7,1),(13,1),(17,1),(241,1),(257,1),(673,1)],2,0,28035035038020035036020028028031013037037022029029032014030030033015038022023025007023030031033015031031034016023023026008033033035018025025028010026026029011033036018036018021002025032032035017032033035017025025028010034034037019026026029011027027030012035037019037020022004035035020027028030012028028031013035020020023005030030032015037022022025007023023026008030033015033015018⟩ [c2025] (by decide +kernel)
def c2056:=mk ⟨975438515783,77,[(104021,1),(9377323,1)],2,0,32⟩ [] (by decide +kernel)
def c2057:=mk ⟨977343669134,77,[(2,1),(7,2),(43,1),(127,1),(337,1),(5419,1)],2,0,36023026028036013031033017036020023031007025028036012031015018025001034037021024026034011029031016034019021029005023026034010029037013016023⟩ [c2037] (by decide +kernel)
def c2058:=mk ⟨1015525030130,77,[(2,1),(5,1),(13,1),(2843,1),(2747707,1)],2,0,35013028006031009023001033011026004029007022⟩ [c2039] (by decide +kernel)
def c2059:=mk ⟨1031043870735,77,[(3,1),(5,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,28030030033015035035038020037022022025007023026026028011030031033015033036018036018021002025027027030012032032035017034037019037019022004035035020023023025008027028030012030033015033015018⟩ [c2026] (by decide +kernel)
def c2060:=mk ⟨1042499913743,77,[(5779,1),(180394517,1)],2,0,23⟩ [] (by decide +kernel)
def c2061:=mk ⟨1095233372415,77,[(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(673,1)],2,0,30035037022036023028030033016037025029032035017030033035018023025028010026031033036018031034037019023026029011033035020025028031013026028031013033036018021023005027032034037019033035020025027030013034037022026029032014027030032015035037020022025007035023028030033015028031034016035020023026008030032035017037022025028010023025028010030033015035018020002037024029031034016030032035017037022024027010031034037019023026029011024027029012032034017037019022004032035038020025027030012025028031013032035017020023005027029032014034037019022025007035020022025007027030012032015017⟩ [c2005,c2027] (by decide +kernel)
def c2062:=mk ⟨1099511627774,77,[(2,1),(7,1),(79,1),(8191,1),(121369,1)],2,0,19031007014026034001017029037005036012024032⟩ [c2042] (by decide +kernel)
def c2063:=mk ⟨1099511627775,78,[(3,1),(5,2),(11,1),(17,1),(31,1),(41,1),(61681,1)],3,1000,36037027038029029019030030020032022023012032033022034024025014035025026016027017018038007038027028018030020020010031021021011023013014034002033034024036026026016037027027017029019020009029030019031021022011032022023013024014015035004035024025015027017017037007028018018008020010011031⟩ [c2,c13,c378,c558,c613,c800,c1009,c1220,c1976,c1987,c1997,c2015,c2029,c2062] (by decide +kernel)
def c2064:=mk ⟨1099511627776,79,[(2,40)],4,2001000,39037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2062,c2063] (by decide +kernel)
def c2065:=mk ⟨1103823438081,77,[(3,1),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,28030030033015035036020023023026008037037022025025028010030030033015033035018035018020002025027027030012032033035017035020020023005034034037019037022022025007027027030012030032015032015017⟩ [c2030] (by decide +kernel)
def c2066:=mk ⟨1116964193296,77,[(2,4),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,36023026028036013031033017036020023031007034037021024026034011029031016034019021029005032035019022025032009027029037014032017019027003030033017036020023030007025028035012031015017025001028031015034018021028005023026033010029036013016023⟩ [c2024,c2046] (by decide +kernel)
def c2067:=mk ⟨1172812402961,78,[(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,38021026027030009029030034013035038017018021⟩ [] (by decide +kernel)
def c2068:=mk ⟨1305675038739,78,[(3,1),(19,1),(262657,1),(87211,1)],2,0,11037034002008034031⟩ [c2031] (by decide +kernel)
def c2069:=mk ⟨1323809414277,78,[(3,1),(7,1),(233,1),(270551689,1)],2,0,23008018002020005015⟩ [c2032] (by decide +kernel)
def c2070:=mk ⟨1443114516501,78,[(3,2),(7,1),(262657,1),(87211,1)],2,0,11037005008037034002036005034031⟩ [c2008,c2033] (by decide +kernel)
def c2071:=mk ⟨1443461419029,78,[(3,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,29031031034016036036021023023026008038023026026029011030030033015033036018036018021002026028028031013033033036018035038020020023005035035038020038023023026008027027030012030033015033015018⟩ [c2034] (by decide +kernel)
def c2072:=mk ⟨1465926030677,78,[(17,1),(43,1),(127,1),(15790321,1)],2,0,31018021008023010013⟩ [] (by decide +kernel)
def c2073:=mk ⟨1466015503700,78,[(2,2),(5,2),(11,1),(17,1),(31,1),(41,1),(61681,1)],2,0,36037027029029019030030020032022023012032033022034024025015035025026016027017018008038027028018030020020010031021021011023013014034003034035025037027027017038028029018030020021011030031020032022023013033023024014026015016036006036026026016028018018008029019020009021011012032001032033023035025025015036026027017028018019009038028029018030020021011032021022012024014014035004034024024014026016017036006027017018038008020009010030⟩ [c2029,c2048] (by decide +kernel)
def c2074:=mk ⟨1466015503701,79,[(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)],3,1000,38025028030038014033035019038022025033008027030038014033017020027002035038022025027035011030032016035019022030005024027035011030037014017024⟩ [c24,c61,c202,c327,c333,c492,c611,c612,c796,c798,c937,c1143,c1981,c1989,c1996,c2014,c2037,c2073] (by decide +kernel)
def c2075:=mk ⟨1512925044888,78,[(2,3),(3,1),(233,1),(270551689,1)],2,0,23008020005021006018003020004017001018002015⟩ [c2017,c2038,c2049] (by decide +kernel)
def c2076:=mk ⟨1523287545195,78,[(3,1),(5,1),(13,1),(2843,1),(2747707,1)],2,0,36014029007032010024002033011026004029007021⟩ [c2039] (by decide +kernel)
def c2077:=mk ⟨1672180312770,78,[(2,1),(3,2),(5,1),(11,1),(17,1),(99357119,1)],2,0,26018020012022014015007023015017009019011012004020012014006016008009001024017018010020012013005021014015007017009010002018011012004014006007⟩ [c2004,c2012,c2023,c2044,c2051] (by decide +kernel)
def c2078:=mk ⟨1672180312771,79,[(73,1),(262657,1),(87211,1)],3,1000,12035031⟩ [c2077] (by decide +kernel)
def c2079:=mk ⟨1675446289944,78,[(2,3),(3,1),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,37024027029037014032034018037021024032008034037021024026034011029031015034018021029005035038022025027035012030032017035020022030006032035019038022024032009027029037014032017019027003033036020023026033010028030015033018020028004030033017036020023030007025027035012030015017025001031034018037021024031008026029036013032016018026002028031015034018021028005023026033010029036013015023⟩ [c2024,c2046,c2052] (by decide +kernel)
def c2080:=mk ⟨1765079219036,79,[(2,2),(7,1),(233,1),(270551689,1)],2,0,24009019003022007017001021005015⟩ [c2017,c2032,c2053] (by decide +kernel)
def c2081:=mk ⟨1839705730135,79,[(5,1),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,30032032035017037038022025025028010024027027030012032032035017035037020037020022004025028028030013033033036018036038021039021023005035035037020037022022025007028028031013030033015033015018⟩ [c2018,c2030] (by decide +kernel)
def c2082:=mk ⟨1950877031566,79,[(2,1),(104021,1),(9377323,1)],2,0,34001032⟩ [c2056] (by decide +kernel)
def c2083:=mk ⟨1954687338268,79,[(2,2),(7,2),(43,1),(127,1),(337,1),(5419,1)],2,0,38025028030038015033035019038022025033009027030038014033017020027003036023026028036013031033018036021023031007025028036012031039015018025001034037021024027034011029031016034019021029005024026034010029037013016024⟩ [c2024,c2037,c2057] (by decide +kernel)
def c2084:=mk ⟨2084999827486,79,[(2,1),(5779,1),(180394517,1)],2,0,25001024⟩ [c2060] (by decide +kernel)
def c2085:=mk ⟨2199023255550,79,[(2,1),(3,1),(5,2),(11,1),(17,1),(31,1),(41,1),(61681,1)],2,0,37038028030030020031031021033023024013033034023035025026016036026027017028018019009039028029019031021021011032022022012024014015035004034035025037027027017038028028018030020021010030031020032022023013033023024014025015016036006036025026016028018018038008029019019009021011012032001035036026038028028018029030019031021022012031032021033023024014034024025015027016017037007037027027017029019019009030020021010022012013033002032033023035025025015036026027016028018019009038028029018030020021011031021022012024013014034004034024024014026016016036006027017018038007019009010030⟩ [c2029,c2048,c2063] (by decide +kernel)
def c2086:=mk ⟨2199023255551,80,[(13367,1),(164511353,1)],3,1000,27⟩ [c2085] (by decide +kernel)
def c2087:=mk ⟨2199023255552,81,[(2,41)],4,2001000,39037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2085,c2086] (by decide +kernel)
def c2088:=mk ⟨2233928386592,79,[(2,5),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,38025028030038015033035019038022025033009036023026028036013031033018036021023031007034037021024027034011029031016034019021029005032035019038022025032009027030037014033017019027003030033017036020023030007025028035012031038015018025001028031015034018021028005023026033010029036013016023⟩ [c2024,c2046,c2066] (by decide +kernel)
def c2089:=mk ⟨2269387567332,79,[(2,2),(3,2),(233,1),(270551689,1)],2,0,24009021006018003022007019004016001021005018002015⟩ [c2017,c2049] (by decide +kernel)
def c2090:=mk ⟨2284931317793,79,[(8663,1),(34673,1),(7607,1)],2,0,24028024⟩ [] (by decide +kernel)
def c2091:=mk ⟨2345624805922,79,[(2,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,22027028031010030031035014036018019022001037038021025026029008028030033012034037016038018021⟩ [] (by decide +kernel)
def c2092:=mk ⟨2365335938745,79,[(3,2),(5,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,30032032035017037038022025025028010025028028030013033033036018036038021021023005027029029032014034035037019037022022025007037037022025025027010030030033015033035018036018020002039024026026029011031032034016034037019037019022004034034037019037022022024007027027030012030032015033015017⟩ [c2018,c2050] (by decide +kernel)
def c2093:=mk ⟨2405769031714,79,[(2,1),(2411,1),(2591,1),(192557,1)],2,0,23023035001021021033⟩ [] (by decide +kernel)
def c2094:=mk ⟨2405769031715,80,[(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,31033033036018038038023025025028010025028028031013032032035017035038020038020023004026029029031014033034036018036039021039021024005036036038021038023023026008028028031013031033016034016018⟩ [c20,c43,c683,c689,c876,c880,c2026,c2034,c2093] (by decide +kernel)
def c2095:=mk ⟨2500697346449,79,[(29,1),(43,1),(127,1),(15790321,1)],2,0,32019022009023010013⟩ [] (by decide +kernel)
def c2096:=mk ⟨2508270469156,79,[(2,2),(41,1),(64919,1),(235591,1)],2,0,13033037003012031035001010030033⟩ [] (by decide +kernel)
def c2097:=mk ⟨2513169434916,79,[(2,2),(3,2),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,38025028030038015033035019038022025033009035038022025027035012030032016035019022030006032035019038022024032009027029037013032016019027003036023026028036013031033018036021023031007033036020023025033010028030038015033018020028004030033017036020022030007025027035012030038015017025001034037021024027034011029031016034019021029005031034018037021024031008026028036013031016018026002028031015034018021028005023025033010028036013015023⟩ [c2024,c2052] (by decide +kernel)
def c2098:=mk ⟨2647618828554,80,[(2,1),(3,1),(7,1),(233,1),(270551689,1)],2,0,25010020004022007017001023008018002020005015⟩ [c2032,c2053,c2069] (by decide +kernel)
def c2099:=mk ⟨2680714063911,80,[(3,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,31033033036018038038023025025028010038039023026026029011031031034016033036018036019021002028030030033015035035038020037022022025007035036038020038023023026008028028031013030033015033016018⟩ [c2054] (by decide +kernel)
def c2100:=mk ⟨2901803883615,80,[(3,2),(5,1),(7,1),(13,1),(17,1),(241,1),(257,1),(673,1)],2,0,31038038023038039023031031034016025032032035017033033036018025026028010026033034036018034034037019026026029011036036038021028028031013029029032014036039021039021024005028035035038020035036038020028028031013037037022029029032014030030033015038022023025007038038023030031033015031031034016038023023026008033033035018025025028010026026029011033036018036018021002025032032035017032033035017025025028010034034037019026026029011027027030012035037019037020022004035035038020027028030012028028031013035038020038020023005030030032015037022022025007038023023026008030033015033015018⟩ [c2025,c2055] (by decide +kernel)
def c2101:=mk ⟨2926315547349,80,[(3,1),(104021,1),(9377323,1)],2,0,35002032⟩ [c2056] (by decide +kernel)
def c2102:=mk ⟨2932031007402,80,[(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)],2,0,39026029031039016034036020023026034010028031039015034018021028004036039023026028036013031033017036020023031007025028036012031038015018025001037024027029037014032034019037022024032008026029037013032016019026002034037021024026034011029031039016034019021029005023026034010029037013016023⟩ [c2037,c2057,c2074] (by decide +kernel)
def c2103:=mk ⟨3046575090390,80,[(2,1),(3,1),(5,1),(13,1),(2843,1),(2747707,1)],2,0,38016031009034012026004035013028006031009023001036014029007032010025002033011026004029007022⟩ [c2039,c2058,c2076] (by decide +kernel)
def c2104:=mk ⟨3046575090391,81,[(7,1),(19,1),(262657,1),(87211,1)],3,1000,14037005040008035032⟩ [c2008,c2031,c2103] (by decide +kernel)
def c2105:=mk ⟨3088888633313,80,[(7,2),(233,1),(270551689,1)],2,0,25010020005015⟩ [] (by decide +kernel)
def c2106:=mk ⟨3093131612205,80,[(3,2),(5,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,31033033036018038038023025025028010026029029031014033034036018036039021039021024005028030030033015035035038020037022022025007038038023026026028011030031033015033036018036018021002025027027030012032032035017034037019037019022004035035038020038023023025008027028030012030033015033015018⟩ [c2026,c2059] (by decide +kernel)
def c2107:=mk ⟨3123162016207,80,[(2143,1),(11119,1),(131071,1)],2,0,21025032⟩ [] (by decide +kernel)
def c2108:=mk ⟨3127499741229,80,[(3,1),(5779,1),(180394517,1)],2,0,26002023⟩ [c2060] (by decide +kernel)
def c2109:=mk ⟨3311470314243,80,[(3,2),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,31033033036018038039023026026029011025028028031013033033036018036038021038021023005028030030033015035036038020038023023026008037037022025025028010030030033015033035018035018020002025027027030012032033035017035038020038020023005034034037019037022022025007027027030012030032015032015017⟩ [c2030,c2065] (by decide +kernel)
def c2110:=mk ⟨3344360625542,80,[(2,1),(73,1),(262657,1),(87211,1)],2,0,13036032001011034031⟩ [c2078] (by decide +kernel)
def c2111:=mk ⟨3369696690887,80,[(67,1),(3313,1),(15180797,1)],2,0,33011022⟩ [] (by decide +kernel)
def c2112:=mk ⟨3518437208883,81,[(3,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,24029030033012032033037016038020021024002038039021026027030009029030034013035038017039018021⟩ [c2067] (by decide +kernel)
def c2113:=mk ⟨3530158438072,81,[(2,3),(7,1),(233,1),(270551689,1)],2,0,26011021005024009019003023007017001021005015⟩ [c2017,c2032,c2038,c2053,c2080] (by decide +kernel)
def c2114:=mk ⟨3901754063132,81,[(2,2),(104021,1),(9377323,1)],2,0,36003034001032⟩ [c2056,c2082] (by decide +kernel)
def c2115:=mk ⟨3917025116217,81,[(3,2),(19,1),(262657,1),(87211,1)],2,0,14037005011037034002039008034031⟩ [c2031,c2068] (by decide +kernel)
def c2116:=mk ⟨3971428242831,81,[(3,2),(7,1),(233,1),(270551689,1)],2,0,26011021005023008018002020005015⟩ [c2032,c2069] (by decide +kernel)
def c2117:=mk ⟨4329343549503,81,[(3,3),(7,1),(262657,1),(87211,1)],2,0,14008011037005039008037034002039036005034031⟩ [c2008,c2033,c2070] (by decide +kernel)
def c2118:=mk ⟨4330384257087,81,[(3,2),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,32034034037019039039024026026029011026029029032014033033036018036039021039021024005029031031034016036036039021038023023026008038038023026026029011030030033015033036018036018021002026028028031013033033036018035038020038020023005035035038020038023023026008027027030012030033015033015018⟩ [c2034,c2071] (by decide +kernel)
def c2119:=mk ⟨4397778092031,81,[(3,1),(17,1),(43,1),(127,1),(15790321,1)],2,0,34021024011026013016002031018021008023010013⟩ [c2072] (by decide +kernel)
def c2120:=mk ⟨4398046511102,81,[(2,1),(13367,1),(164511353,1)],2,0,28001026⟩ [c2086] (by decide +kernel)
def c2121:=mk ⟨4398046511103,82,[(3,2),(7,2),(43,1),(127,1),(337,1),(5419,1)],3,1000,28031033017036038022025028036011030033017036020023030005038025028030038014033035019038022025033008027030038014033040017020027002035038022041025027035011030032040016035019022030005040024027035011030037014040017024⟩ [c24,c61,c135,c202,c327,c333,c492,c498,c611,c612,c676,c796,c798,c937,c996,c1001,c1143,c1358,c1981,c1989,c1996,c2000,c2014,c2037,c2047,c2074,c2120] (by decide +kernel)
def c2122:=mk ⟨4398046511104,83,[(2,42)],4,2001000,41039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2120,c2121] (by decide +kernel)
def c2123:=mk ⟨4432676798593,81,[(4432676798593,1)],2,0,0⟩ [] (by decide +kernel)
def c2124:=mk ⟨4467856773184,81,[(2,6),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,27030032017035037021024027035011038025028030038015033035020038023025033009036039023026029036013031033018036021023031007034037021024027034011029032039016035019021029005032035019038022025032009027030037014033017020027003030033017036020023030007025028035012031038015018025001029031039015034018021029005039023026033010029036013039016023⟩ [c2024,c2046,c2066,c2088] (by decide +kernel)
def c2125:=mk ⟨4467856773185,82,[(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,33035035038020040040025027027030012040025028028031013033033036018035038020038021023004028031031033016035036038020038040023023025007036036039021039024024026008028028031013031034016034016019⟩ [c37,c43,c73,c91,c141,c271,c285,c332,c659,c681,c683,c780,c805,c855,c876,c983,c986,c1226,c1306,c1366,c1952,c2018,c2026,c2054,c2124] (by decide +kernel)
def c2126:=mk ⟨4538775134664,81,[(2,3),(3,2),(233,1),(270551689,1)],2,0,26011023008020005024009021006018003023007020004017001021005018002015⟩ [c2017,c2038,c2049,c2075,c2089] (by decide +kernel)
def c2127:=mk ⟨4569862635586,81,[(2,1),(8663,1),(34673,1),(7607,1)],2,0,26030026001024028024⟩ [c2090] (by decide +kernel)
def c2128:=mk ⟨4601378929625,81,[(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,38022028031036013033036018024027032009029032037014038019023028004024027033009033039015018023⟩ [] (by decide +kernel)
def c2129:=mk ⟨4691249611844,81,[(2,2),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,24029030033012032033037016038020021024003039023027028031010030032035014036039018020023001037038021025026029008028030033012034037016038018021⟩ [c2091] (by decide +kernel)
def c2130:=mk ⟨4811538063430,81,[(2,1),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,32034034037019039039024026026029011026029029032014033033036018036039021039021024006027030030032015034035037019037022022025007037037022039024024027009029029032014032034017035017019001030032032035017037037022039024024027009039039024027027030012032032034017034037019037019022004025028028030013032033035017035038020038020023005035035038020038022023025007027027030012030032015033015017⟩ [c2094] (by decide +kernel)
def c2131:=mk ⟨5016540938312,81,[(2,3),(41,1),(64919,1),(235591,1)],2,0,15035039005014033037003012032035001010030033⟩ [c2096] (by decide +kernel)
def c2132:=mk ⟨5016540938313,82,[(3,1),(73,1),(262657,1),(87211,1)],3,1000,15038034002012035031⟩ [c2078,c2131] (by decide +kernel)
def c2133:=mk ⟨5026338869832,81,[(2,3),(3,2),(7,1),(43,1),(127,1),(337,1),(5419,1)],2,0,27030032017035037021024027035011037024027029037014032034018037021024032008034037021024026034011029031039015034018021029005038025028030038015033035020038023025033009035038022025027035012030032017035020022030006032035019038022024032009027029037014032017019027003036039023026029036013031033018036021023031007033036020039023026033010028030038015033018020028004030033017036020023030007025027035012030038015017025001034037021024027034011029032039016035019021029005031034018037021024031008026029036013032039016018026002028031039015034018021028005039023026033010029036013039015023⟩ [c2024,c2046,c2052,c2079,c2097] (by decide +kernel)
def c2134:=mk ⟨5026338869833,82,[(31,1),(73,1),(151,1),(631,1),(23311,1)],3,1000,35039022024028037010026030040012032014018028⟩ [c2,c509,c2133] (by decide +kernel)
def c2135:=mk ⟨5295237657108,82,[(2,2),(3,1),(7,1),(233,1),(270551689,1)],2,0,27012022006024009019003025010020004022007017001024008018002021005015⟩ [c2017,c2032,c2049,c2053,c2069,c2080,c2098] (by decide +kernel)
def c2136:=mk ⟨5519117190405,82,[(3,1),(5,1),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,33035035038020025028028031013027030030033015035035038020038023023025007028031031033016036036039021039024024026008038038023025025028010031031034016033036018036018021002030032032035017037038040022040025025028010039039024027027030012032032035017035037020037020022004040040025028028030013033033036018036038021039021023005035035037020037040022040022025007028028031013030033015033015018⟩ [c2018,c2030,c2050,c2065,c2081] (by decide +kernel)
def c2137:=mk ⟨5852631094698,82,[(2,1),(3,1),(104021,1),(9377323,1)],2,0,37004034001035002032⟩ [c2056,c2082,c2101] (by decide +kernel)
def c2138:=mk ⟨5864062014804,82,[(2,2),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)],2,0,28031033018036038022025028036012030033017036020023030006038025028030038015033035019038022025033009027030038014033017020027003039026029031039016034036021039024026034010028031039015034018021028004036039023026028036013031033018036021023031007025028036012031039015018025001037040024027030037014032034019037022024032008027029037013032040016019027002034037021040024027034011029031039016034019021029005040024026034010029037013039016024⟩ [c2024,c2037,c2052,c2057,c2074,c2083,c2102] (by decide +kernel)
def c2139:=mk ⟨5864062014805,83,[(5,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],3,1000,26031032035014034035039018040022023026004038040022026028031010030031034013035038017040019022⟩ [c0,c17,c65,c95,c186,c193,c203,c461,c594,c636,c647,c745,c888,c1194,c1275,c1285,c1291,c2067,c2138] (by decide +kernel)
def c2140:=mk ⟨6093150180782,82,[(2,1),(7,1),(19,1),(262657,1),(87211,1)],2,0,15038007010036033001013039036005039008034031⟩ [c2104] (by decide +kernel)
def c2141:=mk ⟨6177777266626,82,[(2,1),(7,2),(233,1),(270551689,1)],2,0,27012022007017001025010020005015⟩ [c2105] (by decide +kernel)
def c2142:=mk ⟨6254999482458,82,[(2,1),(3,1),(5779,1),(180394517,1)],2,0,28004025001027002024⟩ [c2060,c2084,c2108] (by decide +kernel)
def c2143:=mk ⟨6254999482459,83,[(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,34036036039021041041026028028031013026029029032014034034037019036039021039022024005028031031034016035035038020038041023041023025007036036039021039024024026008028029031013031034016034016019⟩ [c20,c37,c43,c91,c93,c176,c271,c285,c550,c659,c681,c835,c837,c855,c858,c876,c880,c1061,c1212,c1226,c1363,c1957,c2030,c2034,c2054,c2142] (by decide +kernel)
def c2144:=mk ⟨6571600003459,82,[(29,1),(113,1),(127,1),(15790321,1)],2,0,35022022009026013013⟩ [] (by decide +kernel)
def c2145:=mk ⟨6688721251084,82,[(2,2),(73,1),(262657,1),(87211,1)],2,0,15038034003013036033001012034031⟩ [c2078,c2110] (by decide +kernel)
def c2146:=mk ⟨6701785159777,82,[(163,1),(7331,1),(5608409,1)],2,0,38014024⟩ [] (by decide +kernel)
def c2147:=mk ⟨6739393381774,82,[(2,1),(67,1),(3313,1),(15180797,1)],2,0,35013024001033011022⟩ [c2111] (by decide +kernel)
def c2148:=mk ⟨7023157313638,82,[(2,1),(3511578656819,1)],2,0,1⟩ [] (by decide +kernel)
def c2149:=mk ⟨7036874417766,82,[(2,1),(3,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,25030031034013033034038017039021022025004039022027028031010030031035014036039018019022001040024028029032011031033036015037040019021024002037038021025026029008028030033012034037016038018021⟩ [c2091] (by decide +kernel)
def c2150:=mk ⟨7148570837096,82,[(2,3),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,33035035038020040040025027027030012025028028031013033033036018035038020038021023005031033033036018038038023025025028010039039024026026029011031031034016033036018036019021003029031031034016036036039021039024024026009037037039022039024024027009029029032014031034016034017019001027029030032014034034037019037039022040022024007035035037020037022022025007027027030012030032015033015017⟩ [] (by decide +kernel)
def c2151:=mk ⟨7217307095144,82,[(2,3),(902163386893,1)],2,0,5003001⟩ [] (by decide +kernel)
def c2152:=mk ⟨7217307095145,83,[(3,1),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,34036036039021041041026028028031013028031031034016035035038020038041023041023026007029032032034017036037039021039024024027008039039024026026029011031031034016034036019037019021002031033033036018038038041023040025025028010040040025028028031013032032035017035038020038020023004026029029031014033034036018036039021039021024005036036038021038023023026008028028031013031033016034016018⟩ [c20,c43,c59,c106,c683,c689,c873,c876,c877,c880,c1094,c1097,c2026,c2034,c2059,c2071,c2094,c2151] (by decide +kernel)
def c2153:=mk ⟨7329630153385,82,[(5,1),(17,1),(43,1),(127,1),(15790321,1)],2,0,35022025012027014017004031018021007023010013⟩ [] (by decide +kernel)
def c2154:=mk ⟨7358822920540,82,[(2,2),(5,1),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,33035035038020025028028031013027030030033015035035038020038023023025008028031031033016036036039021039024024026009038038023025025028010031031034016033036018036018021003031033033036018039039024026026029011025028028031013033033036018036039021039021024006026029029031014034034037019037039022040022024007036036039021039023024026008029029032014031034016034016019001029031031034016037037039022039024024027009038039023026026029011031031034016034037019037019022004039039024027027030012032033035017035037020038020022005034034037019037039021039022024006027027030012030032015033015017⟩ [] (by decide +kernel)
def c2155:=mk ⟨7502092039347,82,[(3,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,35022025012026013016002032019022009023010013⟩ [c2095] (by decide +kernel)
def c2156:=mk ⟨7524811407469,82,[(109,1),(10069,1),(6856189,1)],2,0,37012025⟩ [] (by decide +kernel)
def c2157:=mk ⟨7942856485662,83,[(2,1),(3,2),(7,1),(233,1),(270551689,1)],2,0,28013023007025010020004022007017001026011021005023008018002020005015⟩ [c2032,c2053,c2069,c2098,c2116] (by decide +kernel)
def c2158:=mk ⟨8042142191733,83,[(3,2),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,34036036039021041026028028031013026029029032014034034037019036039021039022024005031033033036018038038041023040025025028010038039023026026029011031031034016033036018036019021002028030030033015035035038020037040022040022025007035036038020038041023023026008028028031013030033015033016018⟩ [c2054,c2099] (by decide +kernel)
def c2159:=mk ⟨8796093022206,83,[(2,1),(3,2),(7,2),(43,1),(127,1),(337,1),(5419,1)],2,0,29032034019037039023026029037013031034018037021024031007039026029031039016034036020039023026034010028031039015034018021028004036039023026028036013031033017036020023031007025028036012031038015018025001040027030032040017035037022040025027035011029032040016035019022029005037040024027029037014032034019037022024032008026029037013032040016019026002034037021040024026034011029031039016034019021029005040023026034010029037013039016023⟩ [c2037,c2057,c2074,c2102,c2121] (by decide +kernel)
def c2160:=mk ⟨8796093022207,84,[(431,1),(9719,1),(2099863,1)],3,1000,18026041⟩ [c64,c1361,c2159] (by decide +kernel)
def c2161:=mk ⟨8796093022208,85,[(2,43)],4,2001000,41039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2159,c2160] (by decide +kernel)
def c2162:=mk ⟨8935713546370,83,[(2,1),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,34036036039021026028028031013026029029032014034034037019036039021039022024006029032032034017036037039021039024024027009037037040022040025025027010029029032014032035017035017020001032034034037019039039024026026029011040040025027027030012032032035017034037019037020022004027030030032015034035037019037040022040022025007035035038020038040023041023025008028028030013030033015033015018⟩ [c2125] (by decide +kernel)
def c2163:=mk ⟨9139725271172,83,[(2,2),(8663,1),(34673,1),(7607,1)],2,0,28032028003026030026001025028024⟩ [c2090,c2127] (by decide +kernel)
def c2164:=mk ⟨9139725271173,84,[(3,1),(7,1),(19,1),(262657,1),(87211,1)],3,1000,17040008011038035002014040037005040008035032⟩ [c2008,c2031,c2033,c2068,c2104,c2163] (by decide +kernel)
def c2165:=mk ⟨9202757859250,83,[(2,1),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,40024030033038015035038020026029034011031034039016040021025030006026029035011035041017020025001038022028031037013033036018024027032009029032037014038019023028004025028033009033039015018023⟩ [c2128] (by decide +kernel)
def c2166:=mk ⟨9266665899939,83,[(3,1),(7,2),(233,1),(270551689,1)],2,0,28013023008018002025010020005015⟩ [c2105] (by decide +kernel)
def c2167:=mk ⟨9382499223688,83,[(2,3),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,26031032035014034035039018040022023026005025029030033012032034037016038020022025003039040023027028031010030032035014036039018040020023001037038021025026029008028030033012034037016038018021⟩ [c2091,c2129] (by decide +kernel)
def c2168:=mk ⟨9561782648345,83,[(5,1),(53,1),(1613,1),(2731,1),(8191,1)],2,0,35037040015024026029004031032035011020021024⟩ [] (by decide +kernel)
def c2169:=mk ⟨9623076126860,83,[(2,2),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,34036036039021026028028031013028031031034016035035038020038023023026008029032032034017036037039021039024024027009039039024026026029011031031034016034036019037019021003032034034037019039039024026026029011026029029032014034034036019036039021039021024006027030030032015034035037019037040022040022025007037037040022040024025027009029029032014032034017035017019001030032032035017037037040022040025025027010039040024027027030012032032034017034037019037019022004040040025028028031013032033035017035038020038020023005035035038020038040022040023025007027028030012030032015033015017⟩ [c2094,c2130] (by decide +kernel)
def c2170:=mk ⟨9744096556853,83,[(43,1),(113,1),(127,1),(15790321,1)],2,0,36023023010026013013⟩ [] (by decide +kernel)
def c2171:=mk ⟨10033081876626,83,[(2,1),(3,1),(73,1),(262657,1),(87211,1)],2,0,16039035004013036032001014037034002011034031⟩ [c2078,c2110,c2132] (by decide +kernel)
def c2172:=mk ⟨10052677739666,83,[(2,1),(31,1),(73,1),(151,1),(631,1),(23311,1)],2,0,36040023025029038011027031013033015019029001034038021040023027037009025029039011031013017027⟩ [c2134] (by decide +kernel)
def c2173:=mk ⟨10109090072661,83,[(3,1),(67,1),(3313,1),(15180797,1)],2,0,36014025002033011022⟩ [c2111] (by decide +kernel)
def c2174:=mk ⟨10590475314216,84,[(2,3),(3,1),(7,1),(233,1),(270551689,1)],2,0,29014024008026011021005027012022006024009019003026010020004023007017001024008018002021005015⟩ [c2017,c2032,c2038,c2049,c2053,c2069,c2075,c2080,c2098,c2113,c2135] (by decide +kernel)
def c2175:=mk ⟨11705262189396,84,[(2,2),(3,1),(104021,1),(9377323,1)],2,0,39006036003037004034001035002032⟩ [c2056,c2082,c2101,c2114,c2137] (by decide +kernel)
def c2176:=mk ⟨11705262189397,85,[(7,1),(73,1),(262657,1),(87211,1)],3,1000,18041037005012035032⟩ [c79,c1342,c2008,c2078,c2175] (by decide +kernel)
def c2177:=mk ⟨11728124029610,84,[(2,1),(5,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,27032033036015035036040019041023024027006039041023027029032011031032035014036039018041020023001026030031034013033035038017039021023026004037039021025027030009029030033012034038017039018021⟩ [c2091,c2139] (by decide +kernel)
def c2178:=mk ⟨11751075348651,84,[(3,3),(19,1),(262657,1),(87211,1)],2,0,17040008014040037005011037034002039008034031⟩ [c2031,c2068,c2115] (by decide +kernel)
def c2179:=mk ⟨12106450611211,84,[(11,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,39022024027029007033036038015038040018021023⟩ [] (by decide +kernel)
def c2180:=mk ⟨12186300361564,84,[(2,2),(7,1),(19,1),(262657,1),(87211,1)],2,0,17040009012038035003015038007041010036033001014039036005039008034031⟩ [c2104,c2140] (by decide +kernel)
def c2181:=mk ⟨12355554533252,84,[(2,2),(7,2),(233,1),(270551689,1)],2,0,29014024009019003027012022007017001026011020005015⟩ [c2105,c2141] (by decide +kernel)
def c2182:=mk ⟨12503486732245,84,[(5,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,37024027014028015018004033020023009024010013⟩ [c2095] (by decide +kernel)
def c2183:=mk ⟨12509998964918,84,[(2,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,35037037040022027029029032014027030030033015035035038020037040022040023025007029032032035017036036039021039024024027009037037040022040025025027010029030032014032035017035017020001033035035038020040040025027027030012041041026028028031013033033036018035038020038021023005027030030033015035035037020037040022040022025007035035038020038041023041023026008027028030012030033015033015018⟩ [c2143] (by decide +kernel)
def c2184:=mk ⟨12988030648509,84,[(3,4),(7,1),(262657,1),(87211,1)],2,0,17011014040008011040037005039008037034002039036005034031⟩ [c2008,c2033,c2070,c2117] (by decide +kernel)
def c2185:=mk ⟨13377442502168,84,[(2,3),(73,1),(262657,1),(87211,1)],2,0,17040036005015038035003014036033001012034031⟩ [c2078,c2110,c2145] (by decide +kernel)
def c2186:=mk ⟨13403570319554,84,[(2,1),(163,1),(7331,1),(5608409,1)],2,0,40016026001038014024⟩ [c2146] (by decide +kernel)
def c2187:=mk ⟨13403570319555,85,[(3,1),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,36038038041023028030030033015028031031034016036036039021038041023041024026007031034034036019038039041023041026026028010039039042024042027027029011031031034016034037019037019022002033035035038020040040025027027030012040041025028028031013033033036018035038020038021023004028031031033016035036038020038041023041023025007036036039021039041024042024026008028028031013031034016034016019⟩ [c37,c43,c73,c90,c91,c106,c141,c162,c188,c262,c271,c285,c332,c425,c441,c497,c659,c681,c683,c780,c805,c853,c855,c869,c873,c876,c981,c983,c986,c1011,c1072,c1094,c1197,c1201,c1226,c1306,c1363,c1366,c1429,c1451,c1952,c1963,c2018,c2026,c2050,c2054,c2059,c2099,c2125,c2186] (by decide +kernel)
def c2188:=mk ⟨13709587906759,84,[(211,1),(64974350269,1)],2,0,14⟩ [] (by decide +kernel)
def c2189:=mk ⟨13804136788875,84,[(3,1),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,41025031034039016036039021027030035012032035040017041022026031007027030036012036018021026002038041022028031036013033036018024027032009029032037014038019023028004024027033009033039015018023⟩ [c2128] (by decide +kernel)
def c2190:=mk ⟨14297141674192,84,[(2,4),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,35037037040022027029029032014027030030033015035035038020037040022040023025007033035035038020040040025027027030012041041026028028031013033033036018035038020038021023005031033033036018038038041023041026026028011039039024026026029011031031034016033036018036019021003029031032034016036036039021039024024026009037037039022039024024027009029029032014032034017035017019001027029030032014034034037019037039022040022024007035035038020038040022040023025008027027030012030032015033015017⟩ [c2150] (by decide +kernel)
def c2191:=mk ⟨14434614190290,84,[(2,1),(3,1),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,35037037040022027029029032014029032032035017036036039021039024024027009030033033035018037038040022040025025028010040040025027027030012032032035017035037020038020022004032034034037019039039024026026029011026029029032014033033036018036039021039021024006027030030032015034035037019037040022040022025007037037039022039024024027009029029032014032034017035017019001033035035038020040040025027027030012027030030033015035035037020037040022040022025007028031031033016035036038020038041023041023026008038038041023041025026028010030030033015033035018036018020002030032032035017037037040022039024024027009039039024027027030012032032034017034037019037019022004040040025028028030013032033035017035038020038020023005035035038020038040022040023025007027027030012030032015033015017⟩ [c2094,c2130,c2152] (by decide +kernel)
def c2192:=mk ⟨15049622814938,84,[(2,1),(109,1),(10069,1),(6856189,1)],2,0,39014027001038012025⟩ [c2156] (by decide +kernel)
def c2193:=mk ⟨15049622814939,85,[(3,2),(73,1),(262657,1),(87211,1)],3,1000,18041037005015038034002012035031⟩ [c2078,c2132,c2192] (by decide +kernel)
def c2194:=mk ⟨15637498706147,85,[(41,1),(53,1),(107,1),(67254877,1)],2,0,34021023010024011013⟩ [] (by decide +kernel)
def c2195:=mk ⟨15885712971324,85,[(2,2),(3,2),(7,1),(233,1),(270551689,1)],2,0,30015025009027012022006024009019003028013023007025010020004022007017001027011021005024008018002021005015⟩ [c2017,c2032,c2049,c2053,c2069,c2080,c2089,c2098,c2116,c2135,c2157] (by decide +kernel)
def c2196:=mk ⟨16557351571215,85,[(3,2),(5,1),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,36038038041023028031031034016030033033036018038038041023041026026028010031034034036019039039024042027027029011041041026028028031013034034037019036039021039021024005033035035038020040041025028028031013027030030033015035035038020038040023040023025007028031031033016036036039021039041024042024026008038038040023040025025028010031031034016033036018036018021002030032032035017037038040022040025025028010039039024042027027030012032032035017035037020037020022004040040025028028030013033033036018036038021039021023005035035037020037040022040022025007028028031013030033015033015018⟩ [c2018,c2030,c2050,c2065,c2081,c2092,c2109,c2136] (by decide +kernel)
def c2197:=mk ⟨17557893284095,85,[(5,1),(3511578656819,1)],2,0,4⟩ [] (by decide +kernel)
def c2198:=mk ⟨17592186044414,85,[(2,1),(431,1),(9719,1),(2099863,1)],2,0,19027001042017025040⟩ [c2160] (by decide +kernel)
def c2199:=mk ⟨17592186044415,86,[(3,1),(5,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],3,1000,29034035038017037038042021042025026029007041042025029031034013033034037016038041020022025002043026031032035014034035039018040022023026004038040022026028031010030031034013035038017040019022⟩ [c0,c9,c17,c56,c65,c95,c143,c186,c193,c194,c203,c316,c323,c334,c461,c594,c636,c644,c647,c745,c779,c821,c833,c888,c940,c1108,c1194,c1275,c1285,c1291,c1421,c1484,c1490,c1495,c2067,c2112,c2139,c2198] (by decide +kernel)
def c2200:=mk ⟨17592186044416,87,[(2,44)],4,2001000,43041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2198,c2199] (by decide +kernel)
def c2201:=mk ⟨17871427092740,85,[(2,2),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,36038038041023028030030033015028031031034016036036039021038041023041024026008031034034036019038039041023041026026029011039039024042027027029012031031034016034037019037019022003034036036039021041041026028028031013042027029029032014034034037019036039021039022024006029032032034017036037039021039042024024027009037037040022040025025027010030030032015032035017035017020001032034034037019039039024042027027029012040040025027027030012032032035017034037019037020022004027030030033015034035037019037040022040022025007035036038020038040023041023025008028028030013030033015033015018⟩ [c2125,c2162] (by decide +kernel)
def c2202:=mk ⟨18279450542346,85,[(2,1),(3,1),(7,1),(19,1),(262657,1),(87211,1)],2,0,18041010013039036004015041038007041010036033001016039008011037034002013039036005039008034031⟩ [c2104,c2140,c2164] (by decide +kernel)
def c2203:=mk ⟨18405515718500,85,[(2,2),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,42026032035040017037040022028031036013033036041018042023027032008028031037013037019022027003040024030033039015035038020026029034011031034039016040021025030006027030035011035041017020025001038041022028031037013033036018024027032009029032037014038019023028004025028033009033039015018024⟩ [c2128,c2165] (by decide +kernel)
def c2204:=mk ⟨18533331799878,85,[(2,1),(3,1),(7,2),(233,1),(270551689,1)],2,0,30015025010020004027012022007017001028013023008018002025010020005015⟩ [c2105,c2141,c2166] (by decide +kernel)
def c2205:=mk ⟨18764998447376,85,[(2,4),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,28033034037016036037041020024025028007027031032035014034036039018040022024027005041025029030033012032034037016038041020022025003039040023027028031010030032035014036039018040020023001037039042021025026030009028030033012034037016039018021⟩ [c2091,c2129,c2167] (by decide +kernel)
def c2206:=mk ⟨18764998447377,86,[(3,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,37039039042024029031031034016029032032035017037037040022039042024042025027008031034034037019038038041023041026026028010039039042024042027027029011031032034016034037019037019022002034036036039021041041026028028031013041042026029029032014034034037019036039021039022024005028031031034016035035038020038041023041023025007036036039021039041024041024026008028029031013031034016034016019⟩ [c20,c37,c43,c59,c90,c91,c93,c106,c176,c188,c190,c271,c285,c303,c425,c441,c550,c659,c681,c733,c835,c837,c853,c855,c858,c869,c876,c880,c1055,c1057,c1061,c1072,c1076,c1094,c1097,c1212,c1226,c1277,c1363,c1431,c1446,c1451,c1957,c1964,c2030,c2034,c2054,c2065,c2071,c2099,c2143,c2205] (by decide +kernel)
def c2207:=mk ⟨19714800010377,85,[(3,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,38025025012029016016002035022022009026013013⟩ [c2144] (by decide +kernel)
def c2208:=mk ⟨20066163753252,85,[(2,2),(3,1),(73,1),(262657,1),(87211,1)],2,0,18041037006015038034003016039036004013036033001015037034002012034031⟩ [c2078,c2110,c2132,c2145,c2171] (by decide +kernel)
def c2209:=mk ⟨20105355479332,85,[(2,2),(31,1),(73,1),(151,1),(631,1),(23311,1)],2,0,38025027031040013029033015035017021031003036040023025029039011027031041013033015019029001034039021040023027037009025029039012031041013017027⟩ [c2134,c2172] (by decide +kernel)
def c2210:=mk ⟨20218180145322,85,[(2,1),(3,1),(67,1),(3313,1),(15180797,1)],2,0,38016027004035013024001036014025002033011022⟩ [c2111,c2147,c2173] (by decide +kernel)
def c2211:=mk ⟨20564381860139,85,[(13,1),(79,1),(487,1),(509,1),(80779,1)],2,0,36036019040024024037007028029012034016017031⟩ [] (by decide +kernel)
def c2212:=mk ⟨20849998274863,85,[(4831,1),(4315876273,1)],2,0,23⟩ [] (by decide +kernel)
def c2213:=mk ⟨21014171489626,85,[(2,1),(7,1),(173,1),(449,1),(19323767,1)],2,0,37021024007032016018001036019022005030014016⟩ [] (by decide +kernel)
def c2214:=mk ⟨21445712511288,85,[(2,3),(3,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,36038038041023028030030033015028031031034016036036039021038041023041024026008033035035038020040040025027027030012040041025028028031013033033036018035038020038021023005034036036039021041041026028028031013027029029032014034034037019036039021039022024006031033033036018038038041023040025025028010039039041024041026026029011031031034016033036018036019021003032034034037019039039024027027029012040040025027027030012032032035017034037019037020022004029031031034016036036039021039041024042024026009037037039022039024024027009029029032014031034016034017019001030032033035017037037040022040025025027010038038040023040025025028010030030033015033035018036018020002027029030032014034034037019037039022040022024007035035037020037040022040022025007027027030012030032015033015017⟩ [c2150] (by decide +kernel)
def c2215:=mk ⟨21651921285434,85,[(2,1),(11,1),(439,1),(87631,1),(25583,1)],2,0,25039036008018033029001023037034006016031027⟩ [] (by decide +kernel)
def c2216:=mk ⟨21651921285435,86,[(3,2),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,37039039042024029031031034016031034034037019038038041023041026026029010032035035037020039040042024042027027030011042042027029029032014034034037019037039022040022024005034036036039021041041026028028031013028031031034016035035038020038041023041023026007029032032034017036037039021039042024042024027008039039041024041026026029011031031034016034036019037019021002031033033036018038038041023040025025028010040040025028028031013032032035017035038020038020023004041041026029029031014033034036018036039021039021024005036036038021038041023041023026008028028031013031033016034016018⟩ [c20,c43,c59,c106,c129,c211,c683,c689,c873,c876,c877,c880,c1091,c1094,c1095,c1097,c1314,c1317,c2026,c2034,c2059,c2071,c2094,c2106,c2118,c2152,c2215] (by decide +kernel)
def c2217:=mk ⟨21862134113449,85,[(7,1),(2143,1),(11119,1),(131071,1)],2,0,26030037005021025032⟩ [] (by decide +kernel)
def c2218:=mk ⟨21988890460155,85,[(3,1),(5,1),(17,1),(43,1),(127,1),(15790321,1)],2,0,38025028015030017020007034021024010026013016002035022025012027014017004031018021007023010013⟩ [c2153] (by decide +kernel)
def c2219:=mk ⟨21995602575680,85,[(2,6),(5,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,36038038041023028030030033015031034034036019038039041023041026026029011034036036039021041041026028028031013029032032034017036037039021039024024027009032034034037019039039024027027029012027030030033015034035037019037040022040022025007030032033035017037037040022040025025027010040040025028028031013033033036018035038020038020023005028030031033015035035038020038040023041023025008039039041024041026026029011031031034016033036018036018021003041041026028029031013033033036018036039021039021024006037037039022039024024027009029029032014031034016034016019001039039024027027030012031031034016034037019037019022004035035037020037040022040022025007027027030012030032015033015017⟩ [] (by decide +kernel)
def c2220:=mk ⟨22076468761620,85,[(2,2),(3,1),(5,1),(7,1),(13,1),(97,1),(241,1),(257,1),(673,1)],2,0,36038038041023028031031034016030033033036018038038041023041026026028011031034034036019039039024027027029012041041026028028031013034034037019036039021039021024006033035035038020040041025028028031013027030030033015035035038020038040023040023025008028031031033016036036039021039041024024026009038038040023040025025028010031031034016033036018036018021003034036036039021027029029032014028031031034016036036039021039024024027009029032032034017037037040022040025025027010039039024026027029011032032035017034037019037019022004031033033036018039039041024041026026029011040040025028028031013033033036018036039021039021024006041041026029029031014034034037019037039022040022024007036036039021039041023041024026008029029032014031034016034016019001032034034037019040040025027027030012041026029029032014034034037019037040022040022025007027030030033015035036038020038040023041023025008037037040022040024025027009030030033015033035018036018020002029031031034016037037039022039024024027009038039041023041026026029011031031034016034037019037019022004039039024027027030012032033035017035037020038020022005034034037019037039021039022024006027027030012030032015033015017⟩ [c2154] (by decide +kernel)
def c2221:=mk ⟨22239998159854,85,[(2,1),(271,1),(1381,1),(29712677,1)],2,0,36017021001034015019⟩ [] (by decide +kernel)
def c2222:=mk ⟨22574434222408,85,[(2,3),(641,1),(17449,1),(252289,1)],2,0,23032039005021030037003019028035001017026033⟩ [] (by decide +kernel)
def c2223:=mk ⟨23410524378794,86,[(2,1),(7,1),(73,1),(262657,1),(87211,1)],2,0,19042038007014036033001017040037005012034031⟩ [c2078,c2110,c2176] (by decide +kernel)
def c2224:=mk ⟨23456248059220,86,[(2,2),(5,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,29034035038017037038042021025026029008041025029031034013033034037016038041020022025003028032033036015035037040019041023025028006039041023027029032011031032035014036040019041020023001042026030031034013033035038017039042021023026004037039042021025027030009029031034013034038017039018021⟩ [c2091,c2129,c2139,c2177] (by decide +kernel)
def c2225:=mk ⟨23456248059221,87,[(47,1),(178481,1),(2796203,1)],3,1000,12034042⟩ [c3,c1417,c2224] (by decide +kernel)
def c2226:=mk ⟨25019997929836,86,[(2,2),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,37039039042024029031031034016029032032035017037037040022039042024042025027009031034034037019038038041023041026026029011039039042024042027027029012031032034016034037019037019022003035037037040022042042027029029032014028030030033015035035038020037040022040023025007029032032035017037037039022039042024042024027009037037040022040025025028010029030032014032035017035017020001033035035038020040040025028028030013041041026028028031013033033036018035038020038021023005027030030033015035035037020037040022040022025007035035038020038041023041023026008028028031013030033015033015018⟩ [c2143,c2183] (by decide +kernel)
def c2227:=mk ⟨26336839926143,86,[(19,1),(191,1),(7257327067,1)],2,0,22008014⟩ [] (by decide +kernel)
def c2228:=mk ⟨26807140639110,86,[(2,1),(3,1),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,37039039042024029031031034016029032032035017037037040022039042024025027009032035035037020039040042024042027027030012040040025028028030013032032035017035038020038020023004034036036039021041041026028028031013041042026029029032014034034037019036039021039022024006029032032034017036037039021039042024042024027009037037040022040025025027010029029032014032035017035017020001035037037040022042042027029029032014028030030033015035035038020037040022040023025007030033033035018037038040022040025025028010038038041023041026026028011031031033016033036018036018021002032034034037019039039042024041026026029011040040025027027030012032032035017034037019037020022004042027030030032015034035037019037040022040022025007035035038020038040023041023025008028028030013030033015033015018⟩ [c2125,c2162,c2187] (by decide +kernel)
def c2229:=mk ⟨27419175813518,86,[(2,1),(211,1),(64974350269,1)],2,0,16001014⟩ [c2188] (by decide +kernel)
def c2230:=mk ⟨27419175813519,87,[(3,2),(7,1),(19,1),(262657,1),(87211,1)],3,1000,20011014041038005017040008043011038035002014040037005043040008035032⟩ [c2008,c2031,c2033,c2068,c2070,c2104,c2115,c2164,c2229] (by decide +kernel)
def c2231:=mk ⟨27608273577750,86,[(2,1),(3,1),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,27033036041018038041023029032037014034037042019024028033009029032038014038020023028004040024030033038015035038020026029034011031034039016040021025030006026029035011035041017020025001041025031034040016036039021027030035012032035040017041022026031007028031036012036042018021026002038041022028031037013033036041018024027032009029032037014038019023028004025028033009033039015042018023⟩ [c2128,c2165,c2189] (by decide +kernel)
def c2232:=mk ⟨28147497671065,86,[(5,1),(5629499534213,1)],2,0,4⟩ [] (by decide +kernel)
def c2233:=mk ⟨28324525958305,86,[(5,1),(157,1),(1613,1),(2731,1),(8191,1)],2,0,38040018024026029004034035038014041020022025⟩ [] (by decide +kernel)
def c2234:=mk ⟨28594283348384,86,[(2,5),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,37039039042024029031031034016029032032035017037037040022039042024025027009035037037040022042042027029029032014028030030033015035035038020037040022040023025007033035035038020040040025028028030013041041026028028031013033033036018035038020038021023005031033034036018038038041023041026026028011039039041024041026026029011031031034016034036019037019021003029031032034016036036039021039041024042024026009037037040022040024025027010029029032014032034017035017019001042027029030032014034034037019037040022040022025007035035038020038040022040023025008027028030012030032015033015017⟩ [c2150,c2190] (by decide +kernel)
def c2235:=mk ⟨28685347945035,86,[(3,1),(5,1),(53,1),(1613,1),(2731,1),(8191,1)],2,0,38040018027029032007034035038014023024027002035037040015024026029004031032035011041020021024⟩ [c2168] (by decide +kernel)
def c2236:=mk ⟨28869228380580,86,[(2,2),(3,1),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,37039039042024029031031034016031034034037019038038041023041026026029011032035035037020039040024042027027030012042042027029029032014034034037019037039022040022024006034036036039021041041026028028031013028031031034016035035038020038041023041023026008029032032034017036037039021039042024042024027009039039041024041026026029011031031034016034036019037019021003035037037040022042042027029029032014029032032035017037037039022039042024042024027009030033033035018037038040022040025025028010040040025027028030012032032035017035037020038020022004032034034037019039039042024041026026029011041041026029029032014034034036019036039021039021024006027030030032015034035037019037040022040022025007037037040022040024025027009029029032014032034017035017019001033035035038020040040025028028030013027030030033015035035037020037040022040022025007028031031034016035036038020038041023041023026008038038041023041025026028010030031033015033035018036018020002030032032035017037037040022040025025027010039040024042027027030012032032034017034037019037019022004040040025028028031013032033035017035038020038020023005035035038020038040022040023025007027028030012030032015033015017⟩ [c2094,c2130,c2152,c2169,c2191] (by decide +kernel)
def c2237:=mk ⟨29232289670559,86,[(3,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,39026026013029016016002036023023010026013013⟩ [c2170] (by decide +kernel)
def c2238:=mk ⟨30099245629878,86,[(2,1),(3,2),(73,1),(262657,1),(87211,1)],2,0,19042038007016039035004013036032001017040037005014037034002011034031⟩ [c2078,c2110,c2132,c2171,c2193] (by decide +kernel)
def c2239:=mk ⟨31274997412294,87,[(2,1),(41,1),(53,1),(107,1),(67254877,1)],2,0,36023025012026013015001034021023011024011013⟩ [c2194] (by decide +kernel)
def c2240:=mk ⟨31274997412295,88,[(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,39041041043026031033033036018031034034037019039039042024041026027029010033036036039021040040043025043028028030012041041043026043029029031013033034036018036039021039021024004034037037039022041042026029029031013042042027030030032014034034037019037040022040022025005043043029031031034016036036039021039041024042024025007037037040022039042024042024027008029029032013032034016034016019⟩ [c20,c37,c43,c67,c73,c83,c91,c93,c133,c136,c139,c141,c167,c170,c172,c176,c240,c247,c248,c250,c271,c285,c291,c332,c359,c369,c377,c384,c414,c416,c460,c475,c516,c519,c524,c526,c535,c536,c538,c550,c570,c578,c634,c659,c681,c683,c689,c698,c707,c780,c786,c805,c806,c810,c828,c835,c837,c841,c855,c858,c876,c880,c954,c961,c966,c969,c972,c983,c986,c1021,c1029,c1030,c1031,c1041,c1047,c1061,c1152,c1153,c1163,c1164,c1165,c1171,c1173,c1176,c1212,c1226,c1232,c1236,c1245,c1306,c1347,c1350,c1351,c1363,c1366,c1373,c1375,c1377,c1412,c1414,c1429,c1431,c1482,c1492,c1554,c1555,c1558,c1563,c1564,c1952,c1957,c1969,c2005,c2018,c2025,c2026,c2030,c2034,c2054,c2081,c2094,c2125,c2143,c2239] (by decide +kernel)
def c2241:=mk ⟨31771425942648,87,[(2,3),(3,2),(7,1),(233,1),(270551689,1)],2,0,32017027011029014024008026011021005030015025009027012022006024009019003029013023007026010020004023007017001027011021005024008018002021005015⟩ [c2017,c2032,c2038,c2049,c2053,c2069,c2075,c2080,c2089,c2098,c2113,c2116,c2126,c2135,c2157,c2174,c2195] (by decide +kernel)
def c2242:=mk ⟨31771425942649,88,[(19,1),(73,1),(262657,1),(87211,1)],3,1000,21043040008012036033⟩ [c151,c756,c952,c1577,c2031,c2078,c2241] (by decide +kernel)
def c2243:=mk ⟨32858000017295,87,[(5,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,40027027014031018018004036023023009027013014⟩ [c24,c2144] (by decide +kernel)
def c2244:=mk ⟨34118178995231,87,[(31,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,42025027030032010033036038015038041018021023⟩ [c2] (by decide +kernel)
def c2245:=mk ⟨35115786568190,87,[(2,1),(5,1),(3511578656819,1)],2,0,6001004⟩ [c2148,c2197] (by decide +kernel)
def c2246:=mk ⟨35115786568191,88,[(3,1),(7,1),(73,1),(262657,1),(87211,1)],3,1000,21043040008015038035002018041037005012035032⟩ [c79,c166,c1342,c1577,c2008,c2033,c2078,c2132,c2176,c2245] (by decide +kernel)
def c2247:=mk ⟨35184372088830,87,[(2,1),(3,1),(5,1),(23,1),(89,1),(397,1),(683,1),(2113,1)],2,0,30035036039018038039043022026027030009042026030032035014034035038017039042021023026004027032033036015035036040019041023024027006039041023027029032011031032035014036039018041020023001029033034037016036038041020042024026029007040042024028030033012032033036015037041020042021024002042026030031034013033035038017039042021023026004037039042021025027030009029030033012034038017039018021⟩ [c2091,c2139,c2149,c2177,c2199] (by decide +kernel)
def c2248:=mk ⟨35184372088831,88,[(7,1),(31,1),(73,1),(151,1),(631,1),(23311,1)],3,1000,41028030034043015032036018038020024034005036040022042024028038010027031040012033042015019029⟩ [c2,c27,c79,c87,c408,c462,c509,c533,c587,c637,c737,c764,c820,c857,c982,c997,c1137,c1289,c1430,c2009,c2035,c2134,c2247] (by decide +kernel)
def c2249:=mk ⟨35184372088832,89,[(2,45)],4,2001000,43041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2247,c2248] (by decide +kernel)
def c2250:=mk ⟨35253226045953,87,[(3,4),(19,1),(262657,1),(87211,1)],2,0,20011017040008014040037005042011037034002042039008034031⟩ [c2031,c2068,c2115,c2178] (by decide +kernel)
def c2251:=mk ⟨35742854185480,87,[(2,3),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,38040040043025030032032035017030033033036018038038041023040025026028010033036036038021040041025028028031013041041026029029031014033033036018036039021039021024005036038038041023028030030033015029031031034016036036039021038041023041024026008031034034036019038039041023041026026029011039039042024042027027029012032032034017034037019037019022003034036036039021041041026029029031014042042027029029032014034034037019036039021039022024006029032032035017036037039021039042024042024027009037038040022040042025043025027010030030032015032035017035017020001032034035037019039039042024042027027029012040040042025042027027030012032032035017035037020038020022004042042027030030033015035035038020037040022040022025007035036038020038041023041023026008028028030013030033015033015018⟩ [c2125,c2150,c2162,c2201] (by decide +kernel)
def c2252:=mk ⟨36319351833633,87,[(3,1),(11,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,42025027030032010036039041018041021024026002039042022024027029007033036038015038040018021023⟩ [c2179] (by decide +kernel)
def c2253:=mk ⟨36558901084692,87,[(2,2),(3,1),(7,1),(19,1),(262657,1),(87211,1)],2,0,20012015041038006017040009012038035003018041010013039036004015041038007041010036033001017042039008042011037034002014039036005042039008034031⟩ [c2104,c2140,c2164,c2180,c2202] (by decide +kernel)
def c2254:=mk ⟨37066663599756,87,[(2,2),(3,1),(7,2),(233,1),(270551689,1)],2,0,32017027012022006029014024009019003030015025010020004027012022007017001029014023008018002026011020005015⟩ [c2105,c2141,c2166,c2181,c2204] (by decide +kernel)
def c2255:=mk ⟨37066663599757,88,[(11,1),(67,1),(3313,1),(15180797,1)],3,1000,41019030007035013023⟩ [c8,c599,c927,c2111,c2254] (by decide +kernel)
def c2256:=mk ⟨37510460196735,87,[(3,1),(5,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,40027030017031018021007036023026012027013016002037024027014028015018004033020023009024010013⟩ [c2095,c2155,c2182] (by decide +kernel)
def c2257:=mk ⟨37529996894754,87,[(2,1),(3,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,38040040025030032032035017030033033036018038038041023040025026028010032035035038020039039042024042027027030012040040025028028030013032033035017035038020038020023004035037037040022042042027029029032014042043027030030033015035035038020037040022040023025007029032032035017036036039021039042024042024027009037037040022040042025042025027010029030032014032035017035017020001036038038041023028030030033015029031031034016036036039021038041023041024026008030033033036018038038040023040025025028010038038041023041026026029011030031033015033036018036018021002033035035038020040040043025042027027030012041041026028028031013033033036018035038020038021023005042042027030030033015035035037020037040022040022025007035035038020038041023041023026008043027028030012030033015033015018⟩ [c2143,c2183,c2206] (by decide +kernel)
def c2258:=mk ⟨37825508681327,87,[(17,1),(29,1),(43,1),(113,1),(15790321,1)],2,0,40027030017031018021008032020022009023010013⟩ [] (by decide +kernel)
def c2259:=mk ⟨40132327506504,87,[(2,3),(3,1),(73,1),(262657,1),(87211,1)],2,0,20043039008017040036005018041038006015038035003017039036004014036033001015037034002012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2185,c2208] (by decide +kernel)
def c2260:=mk ⟨40210710958664,87,[(2,3),(31,1),(73,1),(151,1),(631,1),(23311,1)],2,0,40027029033042015031035017037019023033005038042025027031041013029033015035017021031003036041023042025029039011027031041014033015019029001035039021041023027037009025029039012031041014017027⟩ [c2134,c2172,c2209] (by decide +kernel)
def c2261:=mk ⟨40210710958665,88,[(3,2),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,39041041026031033033036018031034034037019039039042024041026027029010034037037039022041042026029029031013042042027030030032014034034037019037040022040022025005036038038041023043043028030030033015043028031031034016036036039021038041023041024026007031034034036019038039041023041043026026028010039039042024042027027029011031031034016034037019037019022002033035035038020040040043025042027027030012040041043025043028028031013033033036018035038020038021023004043043028031031033016035036038020038041023041023025007036036039021039041024042024026008043028028031013031034016034016019⟩ [c37,c43,c73,c90,c91,c106,c141,c162,c187,c188,c211,c262,c271,c284,c285,c317,c332,c417,c425,c441,c497,c604,c621,c659,c680,c681,c683,c780,c805,c853,c855,c869,c873,c876,c981,c983,c986,c1011,c1071,c1072,c1084,c1091,c1094,c1196,c1197,c1201,c1223,c1226,c1293,c1306,c1314,c1363,c1366,c1425,c1428,c1429,c1451,c1492,c1514,c1575,c1952,c1963,c1973,c2018,c2026,c2050,c2054,c2059,c2092,c2099,c2106,c2125,c2158,c2187,c2260] (by decide +kernel)
def c2262:=mk ⟨40895342813807,87,[(23,1),(31,1),(89,1),(3191,1),(201961,1)],2,0,30040018021030042008021031042009034012022033⟩ [] (by decide +kernel)
def c2263:=mk ⟨41128763720278,87,[(2,1),(13,1),(79,1),(487,1),(509,1),(80779,1)],2,0,38038021026026039009030031014036018019033001036036019041024024038007029029042012034017017031⟩ [c2211] (by decide +kernel)
def c2264:=mk ⟨41412410366625,87,[(3,2),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,28034037042019039042024030033038015035038020025029034010030033039015039021024029005041025031034039016036039021027030035012032035040017041022026031007027030036012036042018021026002038041022028031036013033036041018042024027032009029032037014038019023028004024027033009033039015042018023⟩ [c2128,c2189] (by decide +kernel)
def c2265:=mk ⟨42361901256865,87,[(5,1),(8472380251373,1)],2,0,4⟩ [] (by decide +kernel)
def c2266:=mk ⟨42511854889633,87,[(17,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,40027030017031018021008032019022009023010013⟩ [] (by decide +kernel)
def c2267:=mk ⟨42891425022576,87,[(2,4),(3,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,38040040025030032032035017030033033036018038038041023040025026028010035037037040022042042027029029032014042027030030033015035035038020037040022040023025007036038038041023028030030033015029031031034016036036039021038041023041024026008033035035038020040040025042027027030012041041026028028031013033033036018035038020038021023005034036036039021041041026029029031014042042027029029032014034034037019036039021039022024006031033033036018038038041023041026026028011039039041024041026026029011031031034016033036018036019021003032034035037019039039042024042027027029012040040025042027027030012032032035017035037020038020022004029031032034016036036039021039041024042024026009037037039022039042024042024027009029029032014032034017035017019001030032033035017037037040022040042025025027010038038041023041025026028011030030033015033035018036018020002042042027029030032014034034037019037039022040022024007035035038020038040022040023025008042027027030012030032015033015017⟩ [c2150,c2190,c2214] (by decide +kernel)
def c2268:=mk ⟨43303842570870,87,[(2,1),(3,2),(5,1),(7,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,38040040025030032032035017032035035038020039039042024042027027030012033036036038021040041025028028031013028030030033015035035038020038040023041023025007035037037040022042042027029029032014029032032035017036036039021039042024042024027009030033033035018037038040022040025025028010040040025042027027030012032032035017035037020038020022004032034034037019039039042024041026026029011041041026029029032014033033036018036039021039021024006042042027030030032015034035037019037040022040022025007037037039022039042024042024027009029029032014032034017035017019001036038038041023028030030033015030033033036018038038040023040025025028010031034034036019038039041023041026026029011041041026028029031013033033036018036038021039021023005033035035038020040040025042027027030012042042027030030033015035035037020037040022040022025007028031031033016035036038020038041023041023026008038038041023041025026028010030030033015033035018036018020002030032032035017037037040022039042024042024027009039039042024042027027030012032032034017034037019037019022004040040025028028030013032033035017035038020038020023005035035038020038040022040023025007042027027030012030032015033015017⟩ [c2094,c2130,c2152,c2191,c2216] (by decide +kernel)
def c2269:=mk ⟨45148868444816,87,[(2,4),(641,1),(17449,1),(252289,1)],2,0,25034041007023032039005021030037003019028035001017026033⟩ [c2222] (by decide +kernel)
def c2270:=mk ⟨45148868444817,88,[(3,3),(73,1),(262657,1),(87211,1)],3,1000,21040008018041037005015038034002043012035031⟩ [c2078,c2132,c2193,c2269] (by decide +kernel)
def c2271:=mk ⟨46821048757588,88,[(2,2),(7,1),(73,1),(262657,1),(87211,1)],2,0,21040009016038035003019042039007014036033001018040037005043012034031⟩ [c79,c2078,c2110,c2145,c2176,c2223] (by decide +kernel)
def c2272:=mk ⟨46912496118442,88,[(2,1),(47,1),(178481,1),(2796203,1)],2,0,13035043001011033041⟩ [c2225] (by decide +kernel)
def c2273:=mk ⟨47657138913973,88,[(47657138913973,1)],2,0,0⟩ [] (by decide +kernel)
def c2274:=mk ⟨48720482784265,88,[(5,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,41028028015031018018004037024024010027013013⟩ [c2170] (by decide +kernel)
def c2275:=mk ⟨50039995859672,88,[(2,3),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,39041041026031033033036018031034034037019039039042024041026027029011033036036039021040040043025043028028031013041041026029029031014033034036018036039021039021024005037039039042024029031031034016030032032035017037037040022039042024042025027009031034034037019039039041024041026026029011039039042024042027027030012031032034016034037019037019022003035037037040022042042027030030032015043043028030030033015035035038020037040022040023025007029032032035017037037039022039042024042024027009037037040022040043025043025028010030030033015032035017035017020001033035036038020040040043025043028028030013041041026028028031013033033036018036038021039021023005042043027030030033015035035037020037040022040022025007036036038021038041023041023026008043028028031013030033015033015018⟩ [c2143,c2150,c2183,c2226] (by decide +kernel)
def c2276:=mk ⟨52673679852286,88,[(2,1),(19,1),(191,1),(7257327067,1)],2,0,24010016001022008015⟩ [c2227] (by decide +kernel)
def c2277:=mk ⟨53614281278220,88,[(2,2),(3,1),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,39041041026031033033036018031034034037019039039042024041026027029011034037037039022041042026029029032014042042027030030032015034034037019037040022040022025006036038038041023043043028030030033015028031031034016036036039021038041023041024026008031034034036019038039041023041026026029011039039042024042027027029012031031034016034037019037019022003037039039042024029031031034016030032032035017037037040022039042024042025027009032035035037020039040042024042027027030012040040043025043028028030013033033035018035038020038020023004034036036039021041041026028028031013042042027029029032014034034037019036039021039022024006029032032034017036037039021039042024042024027009037037040022040042025043025027010030030032015032035017035017020001035037037040022042042027030030032015043043028030030033015035035038020037040022040023025007030033033036018037038040022040043025043025028010038039041023041026026028011031031033016033036018036018021002032034034037019039039042024042027027029012040040042025042027027030012032032035017034037019037020022004042042027030030033015034035037019037040022040022025007035036038020038040023041023025008043028028030013030033015033015018⟩ [c2125,c2162,c2187,c2201,c2228] (by decide +kernel)
def c2278:=mk ⟨54838351627038,88,[(2,1),(3,2),(7,1),(19,1),(262657,1),(87211,1)],2,0,21013016042039007018041010013039036004015041038007041010036033001019042011014040037005016042039008042011037034002013039036005042039008034031⟩ [c2104,c2140,c2164,c2202,c2230] (by decide +kernel)
def c2279:=mk ⟨55216547155500,88,[(2,2),(3,1),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,29035038020040025031034039016036039021026030035011031034040016040022025030006042026032035040017037040022028031036013033036041018042023027032008028031037013037043019022027003043027033036042018038041023029032037014034037042019043024028033009030033038014038020023028004040043024030033039015035038020026029034011031034039016040021025030006027030035011035041017020025001041025031034040016036039021027030035012032035040017041022026031007028031036012036042018021027002038041022028031037013033036042018042024027032009029032037014038043019023028004043025028033009033039015042018024⟩ [c2128,c2165,c2189,c2203,c2231] (by decide +kernel)
def c2280:=mk ⟨55599995399635,88,[(5,1),(271,1),(1381,1),(29712677,1)],2,0,39020024004035015020⟩ [] (by decide +kernel)
def c2281:=mk ⟨56294995342130,88,[(2,1),(5,1),(5629499534213,1)],2,0,6001004⟩ [c2232] (by decide +kernel)
def c2282:=mk ⟨56294995342131,89,[(3,2),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,40042042027032034034037019032035035038020040040043025042027028030011034037037040022041041026044029029031013042042027030030032014034035037019037040022040022025005037039039042024044044029031031034016029032032035017037037040022039042024042025027008031034034037019038038041023041044026044026028010039039042024042027027029011031032034016034037019037019022002034036036039021041041044026043028028031013041042026044029029032014034034037019036039021039022024005043043028031031034016035035038020038041023041023025007036036039021039041024041024026008044028029031013031034016034016019⟩ [c20,c37,c43,c59,c90,c91,c93,c106,c129,c176,c187,c188,c190,c211,c271,c285,c303,c317,c318,c425,c441,c465,c550,c604,c621,c659,c681,c733,c835,c837,c853,c855,c858,c869,c876,c880,c931,c1055,c1057,c1061,c1071,c1072,c1076,c1084,c1094,c1097,c1212,c1226,c1271,c1274,c1277,c1293,c1298,c1314,c1317,c1363,c1431,c1446,c1451,c1486,c1558,c1563,c1574,c1957,c1964,c1975,c2030,c2034,c2054,c2065,c2071,c2099,c2109,c2118,c2143,c2158,c2206,c2281] (by decide +kernel)
def c2283:=mk ⟨57188566696768,88,[(2,6),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,39041041026031033033036018031034034037019039039042024041026027029011037039039042024029031031034016030032032035017037037040022039042024042025027009035037037040022042042027030030032015043043028030030033015035035038020037040022040023025007033035036038020040040043025043028028030013041041026028028031013033033036018036038021039021023005031033034036018038038041023041026026028011039039042024042026027029012031031034016034036019037019021003029031032034016036036039021039042024042024027009037037040022040042024042025027010029030032014032034017035017019001042042027030030033015034034037019037040022040022025007035035038020038040022040023025008043027028030012030033015033015018⟩ [c2150,c2190,c2234] (by decide +kernel)
def c2284:=mk ⟨60198491259756,88,[(2,2),(3,2),(73,1),(262657,1),(87211,1)],2,0,21040009018041037006015038034003019042039007016039036004013036033001018040037005015037034002043012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2193,c2208,c2238] (by decide +kernel)
def c2285:=mk ⟨62549994824589,88,[(3,1),(4831,1),(4315876273,1)],2,0,26002023⟩ [c2212] (by decide +kernel)
def c2286:=mk ⟨62549994824590,89,[(2,1),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,40042042027032034034037019032035035038020040040043025042027028030012034037037040022041041026029029032014042042027030030032015034035037019037040022040022025006035038038040023042043027030030033015043043028031031033016035035038020038041023041023026007030032032035017037037040022040042025043025027009038038041023040043025043025028010030030033015033035017035018020001038040040043025030032032035017031033033036018038038041023040043025043026028010032035035038020040040042025042027027030012040040043025043028028031013032033035017035038020038020023004033036036038021040041043025043028028031013041041044026044029029031014034034036019036039021039021024005043043028030031033015035035038020038040023041023025007036036039021038041023041023026008043028028031013031034016034016019⟩ [c20,c42,c43,c91,c93,c330,c332,c479,c681,c683,c685,c689,c855,c858,c876,c880,c1299,c1302,c1306,c1507,c1510,c1515,c2094,c2125,c2130,c2143,c2162,c2183,c2240,c2285] (by decide +kernel)
def c2287:=mk ⟨63042514468878,88,[(2,1),(3,1),(7,1),(173,1),(449,1),(19323767,1)],2,0,40024027010035019021004037021024007032016018001039022025008033017019002036019022005030014016⟩ [c2213] (by decide +kernel)
def c2288:=mk ⟨63542851885297,88,[(367,1),(7243,1),(23904637,1)],2,0,40016024⟩ [] (by decide +kernel)
def c2289:=mk ⟨63542851885298,89,[(2,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,22041010014037034001020043040008043012035032⟩ [c879,c1104,c2078,c2110,c2242,c2288] (by decide +kernel)
def c2290:=mk ⟨64337137533864,88,[(2,3),(3,2),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,39041041026031033033036018031034034037019039039042024041026027029011036038038041023043043028030030033015028031031034016036036039021038041023041024026008033035035038020040040043025042027027030012040041025028028031013033033036018035038020038021023005037039039042024029031031034016030032032035017037037040022039042024042025027009034036036039021041041026028028031013042042027029029032014034034037019036039021039022024006031033033036018038038041023040025025028010039039041024041026026029011031031034016033036018036019021003035037037040022042042027030030032015043043028030030033015035035038020037040022040023025007032034034037019039039042024042027027029012040040042025042027027030012032032035017034037019037020022004029031031034016036036039021039041024042024026009037037039022039042024042024027009029029032014031034016034017019001033035036038020040040043025043028028030013041041026028028031013033033036018036038021039021023005030032033035017037037040022040042025043025027010038038040023040025025028010030030033015033035018036018020002042042027029030032014034034037019037039022040022024007035035037020037040022040022025007042027027030012030032015033015017⟩ [c2150,c2214] (by decide +kernel)
def c2291:=mk ⟨65716000034590,88,[(2,1),(5,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,41028028015032019019006037024024010028014015001039026026013030017017004035022022009026012013⟩ [] (by decide +kernel)
def c2292:=mk ⟨67723302667225,88,[(5,2),(89,1),(3463,1),(8789327,1)],2,0,43021030008038016026004034012022⟩ [] (by decide +kernel)
def c2293:=mk ⟨68236357990462,88,[(2,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,26028031033011034037039016039042019022024001041024026029031009032035037015037040017043020022⟩ [] (by decide +kernel)
def c2294:=mk ⟨70231573136382,89,[(2,1),(3,1),(7,1),(73,1),(262657,1),(87211,1)],2,0,22041010017039036004019042038007014036033001020043040008015037034002017040037005043012034031⟩ [c2078,c2110,c2132,c2171,c2176,c2223,c2246] (by decide +kernel)
def c2295:=mk ⟨70368744177662,89,[(2,1),(7,1),(31,1),(73,1),(151,1),(631,1),(23311,1)],2,0,42029031035017033037019039021025035007037041023043025029039011028032041014034043016020030001040027029033043015031035017037019023033005035039022041023027037010043026030040012032041014018028⟩ [c2,c2134,c2172,c2248] (by decide +kernel)
def c2296:=mk ⟨70368744177663,90,[(3,1),(47,1),(178481,1),(2796203,1)],3,1000,15037002045012034042⟩ [c3,c26,c1417,c1619,c2225,c2295] (by decide +kernel)
def c2297:=mk ⟨70368744177664,91,[(2,46)],4,2001000,45043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2295,c2296] (by decide +kernel)
def c2298:=mk ⟨71485708370960,89,[(2,4),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,40042042027032034034037019032035035038020040040043025042027028030012035038038040023042043027030030033015043043028031031033016035035038020038041023041023026007038040040043025030032032035017031033033036018038038041023040043025043026028010033036036038021040041043025043028028031013041041026044029029031014034034036019036039021039021024005036038038041023043043028031031033016044029031031034016036036039021038041023041024026008031034034037019038039041023041044026026029011039040042024042027027029012032032034017034037019037019022003034036037039021041041026044029029031014042042027029029032014034034037019037039022040022024006029032032035017037037040022039042024042024027009037038040022040043025043025028010030030032015032035017035017020001032034035037019039039042024042027027029012040040043025043027028030013032032035017035037020038020022004043043028030030033015035035038020037040022040022025007035036038020038041023041023026008043028028031013031033015033016018⟩ [c2125,c2150,c2162,c2190,c2201,c2251] (by decide +kernel)
def c2299:=mk ⟨74133327199513,89,[(109639,1),(676158367,1)],2,0,32⟩ [] (by decide +kernel)
def c2300:=mk ⟨74133327199514,90,[(2,1),(11,1),(67,1),(3313,1),(15180797,1)],3,1000,43021032009037015025001041019030007035013023⟩ [c8,c25,c599,c726,c927,c1054,c2111,c2147,c2255,c2299] (by decide +kernel)
def c2301:=mk ⟨75059993789508,89,[(2,2),(3,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,40042042027032034034037019032035035038020040040043025042027028030012034037037040022041041026029029032014042042027030030032015034035037019037040022040022025006037039039042024044029031031034016029032032035017037037040022039042024042025027009031034034037019038038041023041044026026029011039039042024042027027029012031032034016034037019037019022003038040040043025030032032035017031033033036018038038041023040043025043026028010032035035038020040040042025042027027030012040040043025043028028031013032033035017035038020038020023004035037037040022042042027029029032014043043028030030033015035035038020037040022040023025007029032032035017037037039022039042024042024027009037037040022040043025043025028010029030032014032035017035017020001036038038041023043043028031031033016044029031031034016036036039021038041023041024026008030033033036018038038040023040043025043025028010038038041023041044026026029011031031034016033036018036018021002033035035038020040040043025043028028030013041041043026043028028031013033033036018035038020038021023005042043027030030033015035035037020037040022040022025007035035038020038041023041023026008043028028031013030033015033015018⟩ [c2143,c2183,c2206,c2226,c2257] (by decide +kernel)
def c2302:=mk ⟨80421421917330,89,[(2,1),(3,2),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,40042042027032034034037019032035035038020040040043025042027028030012035038038040023042043027030030033015043043028031031033016035035038020038041023041023026007037039039042024029031031034016029032032035017037037040022039042024042025027009032035035037020039040042024042027027030012040040043025043028028030013032032035017035038020038020023004034036036039021041041044026043028028031013041042026029029032014034034037019036039021039022024006029032032034017036037039021039042024042024027009037037040022040042025043025027010029029032014032035017035017020001038040040043025030032032035017031033033036018038038041023040043025043026028010033036036038021040041043025043028028031013041041026029029031014034034036019036039021039021024005035037037040022042042027029029032014043043028030030033015035035038020037040022040023025007030033033035018037038040022040043025043025028010038038041023041043026044026028011031031033016033036018036018021002032034034037019039039042024041026026029011040040042025042027027030012032032035017034037019037020022004042042027030030032015034035037019037040022040022025007035035038020038040023041023025008043028028030013030033015033015018⟩ [c2125,c2162,c2187,c2228,c2261] (by decide +kernel)
def c2303:=mk ⟨82257527440556,89,[(2,2),(13,1),(79,1),(487,1),(509,1),(80779,1)],2,0,40040023028028041011032033016038020021035003038038021043026026040009031031014036019019033001036036019041024024038007029029043012034017017031⟩ [c2211,c2263] (by decide +kernel)
def c2304:=mk ⟨82257527440557,90,[(3,3),(7,1),(19,1),(262657,1),(87211,1)],3,1000,23014017044041008020043011014041038005017043040008043011038035002014040037005043040008035032⟩ [c2008,c2031,c2033,c2068,c2070,c2104,c2115,c2117,c2164,c2178,c2230,c2303] (by decide +kernel)
def c2305:=mk ⟨82824820733250,89,[(2,1),(3,2),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,30036039021041026032035040017037040022027031036012032035041017041023026031007043027033036041018038041023029032037014034037042019043024028033009029032038014038044020023028004040043024030033038015035038043020026029034011031034039016040021025030006026029035011035041017044020025001028034037043019039042024030033038015035038043020025029034010031034039015039021024029005041025031034040016036039021027030035012032035040017041022026031007028031036012036042018021026002038041022028031037013033036041018042024027032009029032037014038043019023028004043025028033009033039015042018023⟩ [c2128,c2165,c2189,c2231,c2264] (by decide +kernel)
def c2306:=mk ⟨83399993099453,89,[(83399993099453,1)],2,0,0⟩ [] (by decide +kernel)
def c2307:=mk ⟨84973577874915,89,[(3,1),(5,1),(157,1),(1613,1),(2731,1),(8191,1)],2,0,41043021027029032007037038041017023025028002038040043018024026029004034035038014041020022025⟩ [c2233] (by decide +kernel)
def c2308:=mk ⟨88959992639417,89,[(3851,1),(23100491467,1)],2,0,22⟩ [] (by decide +kernel)
def c2309:=mk ⟨90297736889634,89,[(2,1),(3,3),(73,1),(262657,1),(87211,1)],2,0,22041010019042038007016039035004013036032001020043040008017040037005014037034002043011034031⟩ [c2078,c2110,c2132,c2171,c2193,c2238,c2270] (by decide +kernel)
def c2310:=mk ⟨93824992236884,90,[(2,2),(47,1),(178481,1),(2796203,1)],2,0,15037003013035043001044011033041⟩ [c2225,c2272] (by decide +kernel)
def c2311:=mk ⟨93824992236885,91,[(3,1),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,42044044029034036036039021034037037040022042042045027044029030032013036039039042024043043028031031033015044044029032032034016036037039021039042024042024027007037040040042025044045029032032034016045045030033033035017037037040022040043025043025028008032034034037019039039042024042044027045027028010040040043025042045027045027030011032032035016035037019037019022002039041041044026031033033036018031034034037019039039042024041044026044027029010033036036039021040040043025043028028030012041041044026044029029031013033034036018036039021039021024004034037037039022041042044026044029029031013042042045027045030030032014034034037019037040022040022025005044044029031031034016036036039021039041024042024025007037037040022039042024042024027008044029029032013032034016034016019⟩ [c20,c37,c43,c59,c67,c73,c83,c90,c91,c93,c106,c133,c136,c139,c141,c148,c162,c167,c170,c172,c175,c176,c188,c190,c240,c246,c247,c248,c250,c252,c259,c262,c271,c285,c290,c291,c296,c298,c303,c332,c359,c369,c377,c384,c387,c395,c396,c397,c414,c416,c425,c441,c448,c460,c475,c497,c516,c519,c524,c526,c530,c535,c536,c538,c549,c550,c557,c564,c570,c578,c591,c592,c634,c643,c653,c659,c681,c683,c689,c696,c698,c702,c707,c708,c710,c717,c718,c720,c733,c754,c759,c780,c786,c805,c806,c810,c818,c828,c835,c837,c841,c853,c855,c858,c869,c873,c876,c877,c880,c894,c901,c954,c961,c966,c969,c972,c981,c983,c986,c988,c1011,c1012,c1021,c1022,c1029,c1030,c1031,c1041,c1045,c1047,c1055,c1057,c1061,c1063,c1072,c1076,c1094,c1097,c1152,c1153,c1162,c1163,c1164,c1165,c1171,c1172,c1173,c1176,c1181,c1186,c1190,c1197,c1201,c1212,c1226,c1232,c1234,c1236,c1241,c1242,c1244,c1245,c1260,c1265,c1277,c1306,c1347,c1350,c1351,c1363,c1366,c1372,c1373,c1374,c1375,c1377,c1387,c1390,c1394,c1398,c1400,c1402,c1412,c1414,c1429,c1431,c1446,c1451,c1456,c1458,c1467,c1482,c1492,c1514,c1538,c1539,c1542,c1548,c1551,c1552,c1554,c1555,c1558,c1559,c1560,c1563,c1564,c1574,c1575,c1583,c1585,c1586,c1604,c1607,c1615,c1618,c1629,c1630,c1952,c1957,c1963,c1964,c1969,c1983,c2005,c2018,c2025,c2026,c2027,c2030,c2034,c2050,c2054,c2055,c2059,c2065,c2071,c2081,c2094,c2099,c2125,c2136,c2143,c2152,c2187,c2206,c2240,c2310] (by decide +kernel)
def c2312:=mk ⟨95314277827946,90,[(2,1),(47657138913973,1)],2,0,1⟩ [c2273] (by decide +kernel)
def c2313:=mk ⟨95314277827947,91,[(3,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,24043011015039036002021044040008044012036033⟩ [c151,c274,c756,c950,c952,c1159,c1537,c1577,c2031,c2068,c2078,c2132,c2242,c2312] (by decide +kernel)
def c2314:=mk ⟨98574000051885,90,[(3,1),(5,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,43030030017034021021007039026026012030016017002040027027014031018018004036023023009027013014⟩ [c24,c61,c2144,c2207,c2243] (by decide +kernel)
def c2315:=mk ⟨98844436266019,90,[(151,1),(853,1),(3797,1),(202109,1)],2,0,33036014041019023034⟩ [] (by decide +kernel)
def c2316:=mk ⟨100079991719344,90,[(2,4),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,41043043028033035035038020033036036039021041041044026043028029031013035038038041023042042027030030033015043043028031031033016035036038020038041023041023026007039041041044026031033033036018032034034037019039039042024041044026044027029011033036036039021041041043026043028028031013041041044026044029029032014033034036018036039021039021024005037039039042024044044029032032034017030032032035017037037040022039042024042025027009031034034037019039039041024041044026044026029011039039042024042027027030012032032035017034037019037019022003035037038040022042042027030030032015043043028030030033015035035038020038040023041023025007029032032035017037037039022039042024042024027009038038040023040043025043025028010030030033015032035017035017020001033035036038020040040043025043028028030013041041044026044028029031014033033036018036038021039021023005042043027030030033015035035038020038040022040023025007036036038021038041023041023026008043028028031013030033015033015018⟩ [c20,c2143,c2150,c2183,c2190,c2226,c2275] (by decide +kernel)
def c2317:=mk ⟨102354536985693,90,[(3,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,28030033035013036039041018041044021024026002042025027030032010033036038015038041018044021023⟩ [c2,c13,c2244] (by decide +kernel)
def c2318:=mk ⟨105347359704572,90,[(2,2),(19,1),(191,1),(7257327067,1)],2,0,26012018003024010017001023008015⟩ [c2227,c2276] (by decide +kernel)
def c2319:=mk ⟨105347359704573,91,[(3,2),(7,1),(73,1),(262657,1),(87211,1)],3,1000,24043011018041038005021044040008015038035002018041037005044012035032⟩ [c79,c166,c289,c1342,c1550,c1577,c2008,c2033,c2070,c2078,c2132,c2176,c2193,c2246,c2318] (by decide +kernel)
def c2320:=mk ⟨107228562556440,90,[(2,3),(3,1),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,41043043028033035035038020033036036039021041041044026043028029031013036039039041024043044028031031034016044044029032032034017036036039021039042024042024027008038040040043025030032032035017030033033036018038038041023040043025043026028010033036036038021040041043025043028028031013041041044026044029029031014033033036018036039021039021024005039041041044026031033033036018032034034037019039039042024041044026027029011034037037039022041042044026044029029032014042042027030030032015035035037020037040022040022025006036038038041023043043028030030033015044044029031031034016036036039021038041023041024026008031034034036019038039041023041044026044026029011039039042024042027027029012032032034017034037019037019022003037039039042024044044029032032034017030032032035017037037040022039042024042025027009032035035038020039040042024042027027030012040041043025043028028030013033033035018035038020038020023004034036036039021041041044026044029029031014042042027029029032014034034037019036039021039022024006044029032032035017036037039021039042024042024027009037038040022040042025043025027010030030032015032035017035017020001035037038040022042042027030030032015043043028030030033015035035038020038040023041023025007030033033036018038038041023040043025043025028010038039041023041044026044026029011031031033016033036018036018021002032034035037019039039042024042027027029012040040042025042027027030012032032035017035037020038020022004042042027030030033015035035038020037040022040022025007035036038020038041023041023026008043028028030013030033015033015018⟩ [c2125,c2150,c2162,c2187,c2201,c2214,c2228,c2251,c2277] (by decide +kernel)
def c2321:=mk ⟨109676703254076,90,[(2,2),(3,2),(7,1),(19,1),(262657,1),(87211,1)],2,0,23015018044041009020043012015041038006017043040009043012038035003021013016042039007018041010044013039036004015041038007044041010036033001020042011014040037005017042039008042011037034002014039036005042039008034031⟩ [c2104,c2140,c2164,c2180,c2202,c2230,c2253,c2278] (by decide +kernel)
def c2322:=mk ⟨111199990799270,90,[(2,1),(5,1),(271,1),(1381,1),(29712677,1)],2,0,41022026006037017022001039020024004035015020⟩ [c2221,c2280] (by decide +kernel)
def c2323:=mk ⟨111199990799271,91,[(3,1),(11,1),(67,1),(3313,1),(15180797,1)],3,1000,44022033010038016026002041019030007035013023⟩ [c8,c33,c599,c785,c927,c1136,c2111,c2173,c2255,c2322] (by decide +kernel)
def c2324:=mk ⟨111717200058803,90,[(17,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,43030030017034021021008035022023009026013013⟩ [] (by decide +kernel)
def c2325:=mk ⟨112589990684262,90,[(2,1),(3,2),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,41043043028033035035038020033036036039021041041044026043028029031013035038038041023042042027030030033015043043028031031033016035036038020038041023041023026007038040040043025030032032035017030033033036018038038041023040043025043026028010032035035038020039039042024042027027030012040040043025043028028030013032033035017035038020038020023004035037037040022042042027029029032014042043027030030033015035035038020037040022040023025007044029032032035017036036039021039042024042024027009037037040022040042025042025027010029030032014032035017035017020001039041041044026031033033036018032034034037019039039042024041044026027029011033036036039021041041043026043028028031013041041044026044029029032014033034036018036039021039021024005036038038041023043043028030030033015044044029031031034016036036039021038041023041024026008030033033036018038038040023040043025043025028010038038041023041044026044026029011030031033015033036018036018021002033035035038020040040043025042027027030012041041043026043028028031013033033036018035038020038021023005042042027030030033015035035037020037040022040022025007035035038020038041023041023026008043027028030012030033015033015018⟩ [c2143,c2183,c2206,c2257,c2282] (by decide +kernel)
def c2326:=mk ⟨113476526043981,90,[(3,1),(17,1),(29,1),(43,1),(113,1),(15790321,1)],2,0,43030033020034021024011035023025012026013016002040027030017031018021008032020022009023010013⟩ [c2258] (by decide +kernel)
def c2327:=mk ⟨120396982519512,90,[(2,3),(3,2),(73,1),(262657,1),(87211,1)],2,0,23042011020043039008017040036005021044041009018041038006015038035003020042039007017039036004014036033001018040037005015037034002043012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2185,c2193,c2208,c2238,c2259,c2284] (by decide +kernel)
def c2328:=mk ⟨123386291160835,90,[(5,1),(24677258232167,1)],2,0,4⟩ [] (by decide +kernel)
def c2329:=mk ⟨125099989649179,90,[(6863347,1),(18227257,1)],2,0,43⟩ [] (by decide +kernel)
def c2330:=mk ⟨125099989649180,91,[(2,2),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,42044044029034036036039021034037037040022042042045027044029030032014036039039042024043043028031031034016044044029032032034017036037039021039042024042024027008037040040042025044045029032032035017045030033033035018037037040022040043025043025028009032034034037019039039042024042044027045027029011040040043025042045027027030012032032035017035037019037020022003040042042045027032034034037019033035035038020040040043025042027028030012034037037040022042042044027044029029032014042042045027045030030033015034035037019037040022040022025006035038038040023042043027030030033015043043028031031033016036036038021038041023041023026007045045030032033035017037037040022040042025043025027009038038041023040043025043025028010030030033015033036018036018021001038040040043025045030033033035018031033033036018038038041023040043025043026028010032035035038020040040042025042045027027030012040040043025043028028031013033033036018035038020038020023004033036036039021040041043025043028028031013041042044026044029029031014034034036019036039021039021024005043043028030031033015035036038020038040023041023025007036036039021039041024042024026008043028028031013031034016034016019⟩ [c20,c42,c43,c67,c70,c71,c73,c91,c93,c144,c146,c271,c285,c325,c330,c332,c431,c434,c479,c496,c596,c681,c683,c685,c689,c786,c795,c797,c799,c801,c805,c806,c855,c858,c876,c880,c885,c887,c983,c984,c986,c987,c1004,c1007,c1079,c1212,c1226,c1299,c1300,c1302,c1306,c1323,c1324,c1429,c1431,c1432,c1434,c1438,c1502,c1507,c1510,c1511,c1515,c1635,c1637,c1641,c2094,c2125,c2130,c2143,c2154,c2162,c2169,c2183,c2201,c2226,c2240,c2286,c2329] (by decide +kernel)
def c2331:=mk ⟨127085703770595,90,[(3,1),(5,1),(8472380251373,1)],2,0,7002004⟩ [c2265] (by decide +kernel)
def c2332:=mk ⟨127085703770596,91,[(2,2),(19,1),(73,1),(262657,1),(87211,1)],3,1000,24043012016039036003022045042010014037034001021043040008043012035032⟩ [c151,c879,c1006,c1104,c1222,c2078,c2110,c2145,c2242,c2289,c2331] (by decide +kernel)
def c2333:=mk ⟨127535564668899,90,[(3,1),(17,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,43030033020034021024011035022025012026013016002040027030017031018021008032019022009023010013⟩ [c2266] (by decide +kernel)
def c2334:=mk ⟨131432000069180,90,[(2,2),(5,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,43030030017034021021008039026026012030016017003041028028015032019019006037024024011028014015001039026026013030017017004035022022009026012013⟩ [c2291] (by decide +kernel)
def c2335:=mk ⟨135446605334450,90,[(2,1),(5,2),(89,1),(3463,1),(8789327,1)],2,0,23032010040018028006036014024001043021030008038016026004034012022043⟩ [c2292] (by decide +kernel)
def c2336:=mk ⟨135446605334451,91,[(3,4),(73,1),(262657,1),(87211,1)],3,1000,24043011021044040008018041037005015038034002043012035031⟩ [c2078,c2132,c2193,c2270,c2335] (by decide +kernel)
def c2337:=mk ⟨136472715980924,90,[(2,2),(31,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,28030033035013036039041018041044021024026003043026028031033011034037039017039042019022024001041024026029032009032035037015038040017043020022⟩ [c2293] (by decide +kernel)
def c2338:=mk ⟨140463146272764,91,[(2,2),(3,1),(7,1),(73,1),(262657,1),(87211,1)],2,0,24043012019041038006021044040009016038035003022045042010017039036004019042039007014036033001021043040008015037034002018040037005043012034031⟩ [c79,c166,c2078,c2110,c2132,c2145,c2171,c2176,c2208,c2223,c2246,c2271,c2294] (by decide +kernel)
def c2339:=mk ⟨140737488355326,91,[(2,1),(3,1),(47,1),(178481,1),(2796203,1)],2,0,16038004013035043001014036044002044011033041⟩ [c2225,c2272,c2296] (by decide +kernel)
def c2340:=mk ⟨140737488355327,92,[(2351,1),(4513,1),(13264529,1)],3,1000,45023025⟩ [c216,c286,c1693,c2339] (by decide +kernel)
def c2341:=mk ⟨140737488355328,93,[(2,47)],4,2001000,45043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2339,c2340] (by decide +kernel)
def c2342:=mk ⟨142971416741920,91,[(2,5),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,42044044029034036036039021034037037040022042042045027044029030032014037040040042025044045029032032035017030033033035018037037040022040043025043025028009040042042045027032034034037019033035035038020040040043025042027028030012035038038040023042043027030030033015043043028031031033016036036038021038041023041023026007038040040043025030033033035018031033033036018038038041023040043025043026028010033036036039021040041043025043028028031013041042044026044029029031014034034036019036039021039021024005036038039041023043043028031031033016044044029031031034016036036039021039041024042024026008031034034037019039039042024041044026044026029011039040042024042045027045027030012032032034017034037019037019022003034036037039021041041044026044029029031014042042045027045029030032015034034037019037039022040022024006045045030032032035017037037040022039042024042024027009037038040022040043025043025028010030030033015033035017035018020001032034035037019039039042024042045027045027030012040040043025043027028030013032033035017035037020038020022004043043028030030033015035035038020037040022040022025007036036039021038041023041023026008043028028031013031033015033016018⟩ [c2125,c2150,c2162,c2190,c2201,c2234,c2251,c2298] (by decide +kernel)
def c2343:=mk ⟨146161448352795,91,[(3,1),(5,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,44031031018034021021007040027027013030016016002041028028015031018018004037024024010027013013⟩ [c2170,c2237,c2274] (by decide +kernel)
def c2344:=mk ⟨150119987579016,91,[(2,3),(3,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,42044044029034036036039021034037037040022042042045027044029030032014036039039042024043043028031031034016044044029032032034017036037039021039042024042024027008039041041044026031033033036018031034034037019039039042024041044026044027029011033036036039021040040043025043028028031013041041044026044029029031014033034036018036039021039021024005040042042027032034034037019033035035038020040040043025042027028030012034037037040022042042044027044029029032014042042027030030033015034035037019037040022040022025006037039039042024044044029031031034016045045030032032035017037037040022039042024042025027009031034034037019039039041024041044026044026029011039039042024042045027045027030012031032034016034037019037019022003038040040043025030033033035018031033033036018038038041023040043025043026028010032035035038020040040042025042027027030012040040043025043028028031013033033036018035038020038020023004035037037040022042042045027045030030032015043043028030030033015035035038020037040022040023025007044045029032032035017037037039022039042024042024027009037037040022040043025043025028010045030030033015032035017035017020001036038039041023043043028031031033016044044029031031034016036036039021039041024042024026008030033033036018038038040023040043025043025028010039039041024041044026044026029011031031034016033036018036018021002033035036038020040040043025043028028030013041041043026043028028031013033033036018036038021039021023005042043027030030033015035035037020037040022040022025007036036038021038041023041023026008043028028031013030033015033015018⟩ [c2143,c2150,c2183,c2206,c2214,c2226,c2257,c2275,c2301] (by decide +kernel)
def c2345:=mk ⟨158021039556859,91,[(23,1),(281,1),(41231,1),(593003,1)],2,0,24038009045016029036⟩ [] (by decide +kernel)
def c2346:=mk ⟨160842843834660,91,[(2,2),(3,2),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,42044044029034036036039021034037037040022042042045027044029030032014037040040042025044045029032032035017030033033035018037037040022040043025043025028009039041041044026031033033036018031034034037019039039042024041044026044027029011034037037039022041042044026044029029032014042042027045030030032015034034037019037040022040022025006036038038041023043043028030030033015043044028031031034016036036039021038041023041024026008031034034036019038039041023041044026044026029011039039042024042044027045027029012031031034016034037019037019022003040042042027032034034037019033035035038020040040043025042027028030012035038038040023042043027030030033015043043028031031033016036036038021038041023041023026007037039039042024044044029031031034016045030032032035017037037040022039042024042025027009032035035037020039040042024042045027027030012040040043025043028028030013033033035018035038020038020023004034036036039021041041044026043028028031013042042044027044029029032014034034037019036039021039022024006044044029032032034017036037039021039042024042024027009037037040022040042025043025027010045030030032015032035017035017020001038040040043025030033033035018031033033036018038038041023040043025043026028010033036036039021040041043025043028028031013041042044026044029029031014034034036019036039021039021024005035037037040022042042027045030030032015043043028030030033015035035038020037040022040023025007030033033036018037038040022040043025043025028010038039041023041043026044026028011031031033016033036018036018021002032034034037019039039042024042044027045027029012040040042025042027027030012032032035017034037019037020022004042042027030030033015034035037019037040022040022025007035036038020038040023041023025008043028028030013030033015033015018⟩ [c2125,c2162,c2187,c2201,c2228,c2261,c2277,c2302] (by decide +kernel)
def c2347:=mk ⟨164515054881114,91,[(2,1),(3,3),(7,1),(19,1),(262657,1),(87211,1)],2,0,24016019042010021044013016042039007018044041010044013039036004015041038007044041010036033001022014017043040008019042011014040037005016042039008042011037034002045013039036005042039008034031⟩ [c2104,c2140,c2164,c2202,c2230,c2278,c2304] (by decide +kernel)
def c2348:=mk ⟨165649641466500,91,[(2,2),(3,2),(5,3),(31,1),(263,1),(809,1),(5581,1)],2,0,32038041023043028034037042019039042024029033038014034037043019043025028033009045029035038043020040043025031034039016036039044021045026030035011031034040016040022025030006042045026032035040017037040022028031036013033036041018042023027032008028031037013037043019022027003030036039045021041044026032035040017037040022027031036012033036041017041023026031007043027033036042018038041023029032037014034037042019043024028033009030033038014038044020023028004040043024030033039015035038043020044026029034011031034039016040021025030006027030035011035041017044020025001044028034037043019039042024030033038015035038043020044025029034010031034039015039021024030005041044025031034040016036039021027030035012032035040017041022026031007028031036012036042018021027002038041022028031037013033036042018042024027032009029032037014038043019023028004043025028033009033039015042018024⟩ [c2128,c2165,c2189,c2203,c2231,c2264,c2279,c2305] (by decide +kernel)
def c2349:=mk ⟨165649641466501,92,[(17,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,45032032019035022022008037024025011027014014⟩ [c16,c24,c184,c209,c307,c2170,c2348] (by decide +kernel)
def c2350:=mk ⟨166799986198906,91,[(2,1),(83399993099453,1)],2,0,1⟩ [c2306] (by decide +kernel)
def c2351:=mk ⟨166799986198907,92,[(709,1),(235260911423,1)],3,1000,19⟩ [c101,c2350] (by decide +kernel)
def c2352:=mk ⟨180595473779268,91,[(2,2),(3,3),(73,1),(262657,1),(87211,1)],2,0,24043012021044040009018041037006015038034003022042010019042039007016039036004045013036033001021043040008018040037005015037034002043012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2193,c2208,c2238,c2270,c2284,c2309] (by decide +kernel)
def c2353:=mk ⟨186195333431338,91,[(2,1),(7,1),(11,1),(193,1),(6264562729,1)],2,0,28013021007022008016001026012019005021006014⟩ [] (by decide +kernel)
def c2354:=mk ⟨187649984473769,91,[(523,1),(20959,1),(17118917,1)],2,0,44017027⟩ [] (by decide +kernel)
def c2355:=mk ⟨187649984473770,92,[(2,1),(3,1),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,43045045030035037037040022035038038041023043043028045030031033015037040040043025044044029032032035017045045030033033035018037038040022040043025043025028009038041041043026045045030033033036018031034034036019038038041023041044026044026029010033035035038020040040043025043045028045028030012041041044026043028028031013033033036018036038020038021023004040042042045027032034034037019032035035038020040040043025042045027045028030012034037037040022041041044026044029029032014042042045027045030030032015034035037019037040022040022025006035038038040023042043045027045030030033015043043028031031033016035035038020038041023041023026007045045030032032035017037037040022040042025043025027009038038041023040043025043025028010045030030033015033035017035018020001041043043028033035035038020034036036039021041041044026043028029031013035038038041023043043045028045030030033015043043028031031034016035036038020038041023041023026007036039039041024043044028031031034016044044029032032034017037037039022039042024042024027008031033034036018038038041023041043026044026028010039039042024041044026044026029011031031034016034037019037019022002038040040043025045045030032032035017031033033036018038038041023040043025043026028010032035035038020040040042025042045027045027030012040040043025043028028031013032033035017035038020038020023004033036036038021040041043025043028028031013041041044026044029029031014034034036019036039021039021024005043043028046030031033015035035038020038040023041023025007036036039021038041023041023026008043028028031013031034016034016019⟩ [c20,c42,c43,c59,c91,c93,c104,c106,c188,c190,c330,c332,c479,c495,c497,c661,c681,c683,c685,c689,c855,c858,c869,c873,c875,c876,c877,c880,c1072,c1076,c1094,c1097,c1299,c1302,c1306,c1503,c1507,c1509,c1510,c1514,c1515,c1707,c1709,c1712,c2094,c2125,c2130,c2143,c2152,c2162,c2183,c2187,c2191,c2206,c2228,c2240,c2257,c2286,c2311,c2354] (by decide +kernel)
def c2356:=mk ⟨189127543406634,91,[(2,1),(3,2),(7,1),(173,1),(449,1),(19323767,1)],2,0,43027030013038022024007040024027010035019021004037021024007032016018001042025028011036020022005039022025008033017019002036019022005030014016⟩ [c2213,c2287] (by decide +kernel)
def c2357:=mk ⟨189127543406635,92,[(5,1),(17,1),(29,1),(43,1),(113,1),(15790321,1)],3,1000,45032035022036023026013037025027014028015018004041028031017032019021008033020023010024011014⟩ [c1,c16,c329,c671,c2258,c2356] (by decide +kernel)
def c2358:=mk ⟨190628555655893,91,[(127,1),(173,1),(449,1),(19323767,1)],2,0,43027030013030014016⟩ [] (by decide +kernel)
def c2359:=mk ⟨190628555655894,92,[(2,1),(3,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,25044013017040037004022045041010045014037034001023043011015038035002020043040008043012035032⟩ [c879,c1096,c1104,c1319,c2078,c2110,c2132,c2171,c2242,c2289,c2313,c2358] (by decide +kernel)
def c2360:=mk ⟨193703209779376,91,[(2,4),(11,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,29031034036014040043022025028030007044027029032034012038041043020043023026028005042025027030033010036039041018041043021024026003040043023025028031008034037039016039042019022024001039042044021044024027029006032035037015037040017043020022⟩ [] (by decide +kernel)
def c2361:=mk ⟨194881931137060,91,[(2,2),(5,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,44031031018034021021008040027027013030016016003042029029016032019019006038025025012028014015001040027027014030017017004036023023010026012013⟩ [] (by decide +kernel)
def c2362:=mk ⟨197148000103770,91,[(2,1),(3,1),(5,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,44031031018035022022009040027027013031017018004041028028015032019019006037024024010028014015001042029029016033020020007038025025012029015016002039026026013030017017004035022022009026012013⟩ [c2291] (by decide +kernel)
def c2363:=mk ⟨204709073971386,91,[(2,1),(3,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,29031034036014037040042019042022025027004043026028031033011034037039016039042019022024001044027029032034012035038040018040043020023025002041044024026029031009032035037015037040017043020022⟩ [c2293] (by decide +kernel)
def c2364:=mk ⟨210694719409146,92,[(2,1),(3,2),(7,1),(73,1),(262657,1),(87211,1)],2,0,25044013020042039007022045041010017039036004019042038007045014036033001023043011018040037005020043040008015037034002017040037005043012034031⟩ [c2078,c2110,c2132,c2171,c2176,c2193,c2223,c2238,c2246,c2294,c2319] (by decide +kernel)
def c2365:=mk ⟨212559274448165,92,[(5,1),(17,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,45032035022036023026013037024027014028015018004041028031017032018021008033020023010024011014⟩ [c1,c24,c2266] (by decide +kernel)
def c2366:=mk ⟨222399981598541,92,[(53,1),(61,1),(68790591277,1)],2,0,22011011⟩ [] (by decide +kernel)
def c2367:=mk ⟨222399981598542,93,[(2,1),(3,1),(11,1),(67,1),(3313,1),(15180797,1)],3,1000,46024035012040018028004043021032009037015025001044022033010038016026002041019030007035013023⟩ [c8,c25,c33,c62,c599,c726,c785,c923,c927,c1054,c1136,c1270,c2111,c2147,c2173,c2210,c2255,c2300,c2323,c2366] (by decide +kernel)
def c2368:=mk ⟨222399981598543,94,[(7,1),(19,1),(73,1),(262657,1),(87211,1)],4,2001000,27046014018041039005021044041008044012036033⟩ [c79,c151,c389,c756,c952,c1119,c1326,c1342,c1537,c1577,c1670,c1822,c1920,c2008,c2031,c2078,c2104,c2176,c2242,c2366,c2367] (by decide +kernel)
def c2369:=mk ⟨237031559335289,92,[(659,1),(359683701571,1)],2,0,18⟩ [] (by decide +kernel)
def c2370:=mk ⟨246772582321670,92,[(2,1),(5,1),(24677258232167,1)],2,0,6001004⟩ [c2328] (by decide +kernel)
def c2371:=mk ⟨246772582321671,93,[(3,4),(7,1),(19,1),(262657,1),(87211,1)],3,1000,26017020044011023014017044041008020043011046014041038005017043040008046043011038035002045014040037005043040008035032⟩ [c2008,c2031,c2033,c2068,c2070,c2104,c2115,c2117,c2164,c2178,c2184,c2230,c2250,c2304,c2370] (by decide +kernel)
def c2372:=mk ⟨248474462199751,92,[(847477,1),(293193163,1)],2,0,37⟩ [] (by decide +kernel)
def c2373:=mk ⟨254171407541191,92,[(7,1),(79,1),(661,1),(695344627,1)],2,0,35017023005029012017⟩ [] (by decide +kernel)
def c2374:=mk ⟨254171407541192,93,[(2,3),(19,1),(73,1),(262657,1),(87211,1)],3,1000,26045014018041038005024044012016039036003023045042010045014037034001021043040008044012035032⟩ [c151,c230,c879,c1006,c1104,c1142,c1222,c1362,c1577,c2078,c2110,c2145,c2185,c2242,c2289,c2332,c2373] (by decide +kernel)
def c2375:=mk ⟨270893210668902,92,[(2,1),(3,4),(73,1),(262657,1),(87211,1)],2,0,25044013022045041010019042038007016039035004044013036032001023043011020043040008017040037005014037034002043011034031⟩ [c2078,c2110,c2132,c2171,c2193,c2238,c2270,c2309,c2336] (by decide +kernel)
def c2376:=mk ⟨281474976710654,93,[(2,1),(2351,1),(4513,1),(13264529,1)],2,0,24026001045022024045⟩ [c2340] (by decide +kernel)
def c2377:=mk ⟨281474976710655,94,[(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,45046032037039039042024037040040043025045045030032033035016039042042045027046046031034034036018032035035037019039040042024042045027045027030010040043043045028032035035037019033036036038020040040043025043046028046028031011035037037040022042042045027045030030031013043043046028045030030033014035035038019038040022040022025005042044044046029034036036039021034037037040022042042045027044029030032013036039039042024043043046028046031031033015044044046029046032032034016036037039021039042024042024027007037040040042025044045029032032034016045045030033033035017037037040022040043025043025028008046046032034034037019039039042024042044027045027028010040040043025042045027045027030011032032035016035037019037019022002039041041044026046046031033033036018046046031034034037019039039042024041044026044027029010033036036039021040040043025043046028046028030012041041044026044046029046029031013033034036018036039021039021024004034037037039022041042044026044047029047029031013042042045027045030030032014034034037019037040022040022025005044044046029046031031034016036036039021039041024042024025007037037040022039042024042024027008044047029029032013032034016034016019⟩ [c20,c37,c43,c59,c67,c73,c83,c90,c91,c93,c106,c129,c133,c136,c139,c141,c148,c162,c167,c170,c172,c175,c176,c187,c188,c190,c211,c240,c246,c247,c248,c250,c252,c259,c262,c270,c271,c284,c285,c290,c291,c296,c298,c301,c303,c317,c318,c332,c359,c369,c377,c384,c387,c394,c395,c396,c397,c403,c413,c414,c416,c417,c425,c441,c447,c448,c456,c458,c460,c465,c475,c497,c516,c519,c524,c526,c530,c535,c536,c538,c549,c550,c557,c564,c569,c570,c575,c576,c577,c578,c591,c592,c604,c621,c629,c634,c643,c653,c659,c680,c681,c683,c689,c696,c698,c702,c707,c708,c710,c715,c717,c718,c720,c731,c733,c736,c746,c754,c759,c773,c774,c780,c786,c805,c806,c810,c818,c827,c828,c835,c837,c838,c841,c853,c855,c858,c869,c873,c876,c877,c880,c891,c894,c897,c901,c902,c903,c914,c915,c918,c931,c949,c954,c955,c961,c966,c969,c972,c981,c983,c986,c988,c1011,c1012,c1021,c1022,c1028,c1029,c1030,c1031,c1041,c1045,c1047,c1055,c1057,c1061,c1063,c1071,c1072,c1076,c1084,c1091,c1094,c1095,c1097,c1111,c1115,c1152,c1153,c1162,c1163,c1164,c1165,c1171,c1172,c1173,c1176,c1181,c1186,c1190,c1196,c1197,c1201,c1203,c1212,c1223,c1224,c1226,c1232,c1234,c1235,c1236,c1241,c1242,c1244,c1245,c1260,c1264,c1265,c1271,c1274,c1277,c1279,c1293,c1298,c1306,c1314,c1317,c1347,c1350,c1351,c1363,c1366,c1372,c1373,c1374,c1375,c1377,c1386,c1387,c1390,c1394,c1398,c1399,c1400,c1402,c1409,c1411,c1412,c1414,c1416,c1425,c1428,c1429,c1431,c1446,c1451,c1456,c1457,c1458,c1462,c1463,c1465,c1467,c1477,c1479,c1482,c1486,c1492,c1514,c1538,c1539,c1542,c1548,c1551,c1552,c1554,c1555,c1558,c1559,c1560,c1563,c1564,c1574,c1575,c1582,c1583,c1584,c1585,c1586,c1595,c1597,c1603,c1604,c1606,c1607,c1608,c1609,c1615,c1618,c1629,c1630,c1647,c1650,c1654,c1655,c1658,c1660,c1663,c1667,c1669,c1676,c1682,c1706,c1707,c1709,c1712,c1725,c1731,c1733,c1742,c1743,c1745,c1750,c1756,c1757,c1763,c1952,c1957,c1963,c1964,c1969,c1973,c1975,c1983,c1991,c2005,c2018,c2025,c2026,c2027,c2030,c2034,c2050,c2054,c2055,c2059,c2061,c2065,c2071,c2081,c2092,c2094,c2099,c2100,c2106,c2109,c2118,c2125,c2136,c2143,c2152,c2158,c2187,c2196,c2206,c2216,c2240,c2261,c2282,c2311,c2376] (by decide +kernel)
def c2378:=mk ⟨281474976710656,95,[(2,48)],4,2001000,47045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2376,c2377] (by decide +kernel)
def c2379:=mk ⟨282578800148737,93,[(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,33033020036023023010037024024011027014014046⟩ [c1,c16,c24] (by decide +kernel)
def c2380:=mk ⟨285942833483840,93,[(2,6),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,44031036038038041023036039039042024044044029031032034016039042042044027031034034037019032035035037020039039042024042045027045027030011042044044029034036036039021035037037040022042042045027044029030032014037040040042025044045029032032035017045045030033033035018038038040023040043025043025028009040042042045027032035035037020033035035038020040040043025042045027045028030012035038038041023042043045027045030030033015043044028046031031033016036036038021038041023041023026007038040041043025045045030033033035018046031033033036018038038041023041043026044026028010033036036039021041041044026043046028028031013041042044026044029029032014034034036019036039021039021024005036038039041023043043028046031031033016044044029031032034017036036039021039041024042024026008032034034037019039039042024041044026044026029011039040042024042045027045027030012032032035017035037019037020022003034036037039021041041044026044029029032014042042045027045029030032015034035037019037039022040022024006045045030032032035017037037040022039042024042024027009038038041023040043025043025028010045030030033015033035017035018020001032035035038020039039042024042045027045027030012040040043025043045027045028030013032033035017035038020038020023004043043045028045030030033015035035038020038040023041023025007036036039021038041023041023026008043046028046028031013031033015033016018⟩ [c2125,c2150,c2162,c2190,c2201,c2219,c2234,c2251,c2283,c2298,c2342] (by decide +kernel)
def c2381:=mk ⟨285942833483841,94,[(3,2),(19,1),(73,1),(262657,1),(87211,1)],3,1000,27046014018042039005024046043011015039036002021044040008044012036033⟩ [c151,c274,c430,c756,c950,c952,c1157,c1159,c1381,c1537,c1577,c1765,c2031,c2068,c2078,c2115,c2132,c2193,c2242,c2313,c2380] (by decide +kernel)
def c2382:=mk ⟨296533308798057,93,[(3,1),(151,1),(853,1),(3797,1),(202109,1)],2,0,36039017044022026037002033036014041019023034⟩ [c2315] (by decide +kernel)
def c2383:=mk ⟨300239975158032,93,[(2,4),(3,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,44031036038038041023036039039042024044044029031032034016038041041044026045045030033033036018031034034036019038039041023041044026044026029010041043043046028033035035038020033036036039021041041044026043028029031013035038038041023042042045027045030030033015043043028046031031033016035036038020038041023041023026007042044044029034036036039021035037037040022042042045027044029030032014036039039042024044044029031031034016044044029032032035017036037039021039042024042024027008039041041044026046031033033036018032034034037019039039042024041044026044027029011033036036039021041041043026043046028028031013041041044026044029029032014033034036018036039021039021024005040042042045027032035035037020033035035038020040040043025042045027045028030012034037037040022042042044027044029029032014042042045027045030030033015035035038020037040022040022025006037039039042024044044029032032034017045045030032032035017037037040022039042024042025027009031034034037019039039041024041044026044026029011039039042024042045027045027030012032032035017034037019037019022003038040041043025045045030033033035018046031033033036018038038041023041043026044026028010032035035038020040040042025042045027045027030012041041043026043046028028031013033033036018035038020038020023004035037038040022042042045027045030030032015043043045028045030030033015035035038020038040023041023025007044045029032032035017037037039022039042024042024027009038038040023040043025043025028010045030030033015032035017035017020001036038039041023043043028046031031033016044044029031032034017036036039021039041024042024026008045046030033033036018038038041023041043025043026028010039039041024041044026044026029011031031034016033036018036018021002033035036038020040040043025043045028046028030013041041044026044028029031014033033036018036038021039021023005042043045027045030030033015035035038020038040022040023025007036036038021038041023041023026008043046028046028031013030033015033015018⟩ [c20,c59,c2143,c2150,c2183,c2190,c2206,c2214,c2226,c2257,c2267,c2275,c2301,c2316,c2344] (by decide +kernel)
def c2384:=mk ⟨300239975158033,94,[(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,46026032034037012035037040015043046022023026⟩ [c4,c28,c169,c225,c367,c373,c831,c1044,c1049,c1262,c1501,c1690,c1697,c2383] (by decide +kernel)
def c2385:=mk ⟨316042079113718,93,[(2,1),(23,1),(281,1),(41231,1),(593003,1)],2,0,26040011018031038001024038045009045016029036⟩ [c2345] (by decide +kernel)
def c2386:=mk ⟨316042079113719,94,[(3,3),(7,1),(73,1),(262657,1),(87211,1)],3,1000,27046014021044041008024046043011018041038005021044040008015038035002018041037005044012035032⟩ [c79,c166,c289,c446,c1342,c1550,c1577,c1765,c2008,c2033,c2070,c2078,c2117,c2132,c2176,c2193,c2246,c2270,c2319,c2385] (by decide +kernel)
def c2387:=mk ⟨321685687669320,93,[(2,3),(3,2),(5,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],2,0,44031036038038041023036039039042024044044029031032034016039042042044027031034034037019032035035037020039039042024042045027045027030011041043043046028033035035038020033036036039021041041044026043028029031013036039039041024043044028031031034016044044029032032034017036036039021039042024042024027008038040040043025045045030032032035017045046030033033036018038038041023040043025043026028010033036036038021040041043025043046028028031013041041044026044029029031014033033036018036039021039021024005042044044029034036036039021035037037040022042042045027044029030032014037040040042025044045029032032035017045045030033033035018038038040023040043025043025028009039041041044026031033033036018032034034037019039039042024041044026044027029011034037037039022041042044026044029029032014042042045027045030030032015035035037020037040022040022025006036038038041023043043046028045030030033015044044029031031034016036036039021038041023041024026008031034034036019038039041023041044026044026029011039039042024042044027045027029012032032034017034037019037019022003040042042045027032035035037020033035035038020040040043025042045027045028030012035038038041023042043045027045030030033015043044028031031033016036036038021038041023041023026007037039039042024044044029032032034017045045030032032035017037037040022039042024042025027009032035035038020039040042024042045027045027030012040041043025043045028046028030013033033035018035038020038020023004034036036039021041041044026044029029031014042042044027044029029032014034034037019036039021039022024006044044029032032035017036037039021039042024042024027009037038040022040042025043025027010045030030032015032035017035017020001038040041043025045045030033033035018046031033033036018038038041023041043026044026028010033036036039021041041044026043028028031013041042044026044029029032014034034036019036039021039021024005035037038040022042042045027045030030032015043043045028045030030033015035035038020038040023041023025007045045030033033036018038038041023040043025043025028010038039041023041044026044026029011031031033016033036018036018021002032034035037019039039042024042044027045027029012040040042025042045027045027030012032032035017035037020038020022004042042045027045030030033015035035038020037040022040022025007035036038020038041023041023026008043045028045028030013030033015033015018⟩ [c2125,c2150,c2162,c2187,c2201,c2214,c2228,c2251,c2261,c2277,c2290,c2302,c2320,c2346] (by decide +kernel)
def c2388:=mk ⟨321685687669321,94,[(103,1),(2143,1),(11119,1),(131071,1)],3,1000,35039046014022027033⟩ [c14,c206,c411,c926,c1702,c2387] (by decide +kernel)
def c2389:=mk ⟨329030109762228,93,[(2,2),(3,3),(7,1),(19,1),(262657,1),(87211,1)],2,0,26018021044012023015018044041009020043012015041038006017043040009043012038035003024016019045042010021044013016042039007018044041010044013039036004015041038007044041010036033001023045014017043040008020045042011045014040037005017042039008045042011037034002045014039036005042039008034031⟩ [c2104,c2140,c2164,c2180,c2202,c2230,c2253,c2278,c2304,c2321,c2347] (by decide +kernel)
def c2390:=mk ⟨331299282933002,93,[(2,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,33033020036023023010038025026012028015015001044031031018034021021008036023024010026013013045⟩ [c2349] (by decide +kernel)
def c2391:=mk ⟨333599972397813,93,[(3,2),(11,1),(67,1),(3313,1),(15180797,1)],2,0,24035013040018028005043021032010037015025002040018029007034012022045⟩ [c2255,c2323] (by decide +kernel)
def c2392:=mk ⟨333599972397814,94,[(2,1),(709,1),(235260911423,1)],3,1000,21001019⟩ [c101,c154,c2351,c2391] (by decide +kernel)
def c2393:=mk ⟨335151600176409,93,[(3,1),(17,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,33033020037024024011038025026012029016016002043030030017034021021008035022023009026013013045⟩ [c2324] (by decide +kernel)
def c2394:=mk ⟨353223500185921,93,[(17,1),(7757,1),(31729,1),(84421,1)],2,0,32036039008024028031⟩ [] (by decide +kernel)
def c2395:=mk ⟨361190947558536,93,[(2,3),(3,3),(73,1),(262657,1),(87211,1)],2,0,26045014023046042011020043039008017040036005024044012021044041009018041038006015038035003023045042010020042039007017039036004045014036033001021043040008018040037005015037034002043012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2185,c2193,c2208,c2238,c2259,c2270,c2284,c2309,c2327,c2352] (by decide +kernel)
def c2396:=mk ⟨375299968947539,93,[(139,1),(317,1),(8517349453,1)],2,0,29013015⟩ [] (by decide +kernel)
def c2397:=mk ⟨375299968947540,94,[(2,2),(3,1),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,45032037039039042024037040040043025045045030032033035017039042042045027046031034034037019032035035037020039040042024042045027045027030011040043043045028032035035038020033036036038021040040043025043046028046028031012035037037040022042042045027045030030032014043043046028045030030033015035035038020038040022040023025006042044044029034036036039021034037037040022042042045027044029030032014036039039042024043043046028046031031034016044044029032032034017036037039021039042024042024027008037040040042025044045029032032035017045045030033033035018037037040022040043025043025028009032034034037019039039042024042044027045027029011040040043025042045027045027030012032032035017035037019037020022003043045045030035037037040022036038038041023043043046028045030031033015037040040043025045045030032032035017045045030033033036018037038040022040043025043025028009038041041043026045046030033033036018046046031034034036019039039041024041044026044026029010033035036038020040040043025043045028046028030012041041044026043046028046028031013033033036018036039021039021024004040042042045027032034034037019033035035038020040040043025042045027045028030012034037037040022042042044027044029029032014042042045027045030030033015034035037019037040022040022025006035038038040023042043045027045030030033015043043046028046031031033016036036038021038041023041023026007045045030032033035017037037040022040042025043025027009038038041023040043025043025028010045030030033015033036018036018021001041043043046028033036036038021034036036039021041041044026043046028046029031013035038038041023043043045028045030030033015043043046028046031031034016036036039021038041023041023026007036039039042024043044046028046031031034016044045029032032034017037037039022039042024042024027008046046031033034036018038039041023041043026044026028010039039042024042044027045027029011046031031034016034037019037019022002038040040043025045045030033033035018046046031033033036018038038041023040043025043026028010032035035038020040040042025042045027045027030012040040043025043046028046028031013033033036018035038020038020023004033036036039021040041043025043046028046028031013041042044026044046029029031014034034036019036039021039021024005043043046028046030031033015035036038020038040023041023025007036036039021039041024042024026008043046028046028031013031034016034016019⟩ [c20,c42,c43,c59,c67,c70,c71,c73,c91,c93,c104,c106,c144,c146,c148,c156,c160,c162,c188,c190,c263,c268,c271,c285,c325,c330,c332,c425,c431,c434,c441,c479,c488,c495,c496,c497,c596,c608,c610,c661,c679,c681,c683,c685,c689,c782,c786,c795,c797,c799,c801,c805,c806,c855,c858,c869,c873,c875,c876,c877,c880,c885,c887,c983,c984,c986,c987,c988,c995,c1000,c1002,c1004,c1005,c1007,c1011,c1012,c1072,c1076,c1079,c1094,c1097,c1103,c1107,c1197,c1198,c1201,c1202,c1210,c1212,c1215,c1226,c1299,c1300,c1301,c1302,c1306,c1323,c1324,c1429,c1431,c1432,c1434,c1438,c1446,c1451,c1502,c1503,c1504,c1507,c1509,c1510,c1511,c1514,c1515,c1528,c1529,c1629,c1630,c1631,c1635,c1636,c1637,c1640,c1641,c1694,c1700,c1704,c1705,c1707,c1708,c1709,c1712,c2094,c2125,c2130,c2143,c2152,c2154,c2162,c2169,c2183,c2187,c2191,c2201,c2206,c2220,c2226,c2228,c2236,c2240,c2257,c2277,c2286,c2301,c2311,c2330,c2355,c2396] (by decide +kernel)
def c2398:=mk ⟨375299968947541,95,[(11,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],4,2001000,33035038040018041044046023046026029031007044047026029032034010034037040017040042019045022024⟩ [c2,c47,c55,c84,c177,c228,c267,c347,c360,c491,c513,c635,c673,c752,c813,c839,c910,c1058,c1122,c1208,c1231,c1281,c1327,c1391,c1522,c1535,c1596,c1666,c1673,c1716,c2003,c2179,c2244,c2396,c2397] (by decide +kernel)
def c2399:=mk ⟨378255086813270,93,[(2,1),(5,1),(17,1),(29,1),(43,1),(113,1),(15790321,1)],2,0,33036023037024027014038026028015029016019006042029032018033020022009034021024011025012015001044031034021035022025012036024026013027014017004040027030017031018020008032019022009023010013045⟩ [c2357] (by decide +kernel)
def c2400:=mk ⟨381257111311787,93,[(381257111311787,1)],2,0,0⟩ [] (by decide +kernel)
def c2401:=mk ⟨381257111311788,94,[(2,2),(3,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,27015019042039006024043012016039036003025045013017040037004022045042010045014037034001024046043011046015038035002021043040008046043012035032⟩ [c151,c274,c879,c1006,c1096,c1104,c1214,c1222,c1319,c1449,c2078,c2110,c2132,c2145,c2171,c2208,c2242,c2289,c2313,c2332,c2359,c2400] (by decide +kernel)
def c2402:=mk ⟨387406419558752,93,[(2,5),(11,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,31033036038016042045024027030032009029031034036014040043045022045025028030007044027029032035012038041043020043045023026028005042025027030033010036039041018041044021024026003041044023026029031008034037039017039042019045022024001039042044021044024027029006032035038015038040017043020022⟩ [c2360] (by decide +kernel)
def c2403:=mk ⟨400319966877377,93,[(179,1),(17863,1),(125198701,1)],2,0,41014026⟩ [] (by decide +kernel)
def c2404:=mk ⟨404817944033303,93,[(23,1),(31,1),(881,1),(3191,1),(201961,1)],2,0,36039017027030041008027031042009040018021033⟩ [] (by decide +kernel)
def c2405:=mk ⟨421389438818292,94,[(2,2),(3,2),(7,1),(73,1),(262657,1),(87211,1)],2,0,27015022044041009024043012019041038006021044040009016038035003025045013020042039007022045042010017039036004019042039007045014036033001024046043011018040037005021043040008046015037034002018040037005046043012034031⟩ [c79,c166,c289,c2078,c2110,c2132,c2145,c2171,c2176,c2193,c2208,c2223,c2238,c2246,c2271,c2284,c2294,c2319,c2338,c2364] (by decide +kernel)
def c2406:=mk ⟨428914250225761,94,[(29,1),(137,1),(337279,1),(320083,1)],2,0,23044044010014035035⟩ [c1] (by decide +kernel)
def c2407:=mk ⟨444799963197085,94,[(5,1),(3851,1),(23100491467,1)],2,0,27004023⟩ [c2308] (by decide +kernel)
def c2408:=mk ⟨444799963197086,95,[(2,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,28016020043040007023045042010046014037034001026046014018041038005021043040008047044012035032⟩ [c79,c125,c151,c230,c503,c879,c1104,c1119,c1250,c1342,c1473,c1577,c1670,c1683,c2078,c2104,c2110,c2140,c2176,c2223,c2242,c2289,c2368,c2407] (by decide +kernel)
def c2409:=mk ⟨450359962737049,94,[(71,1),(6343098066719,1)],2,0,12⟩ [] (by decide +kernel)
def c2410:=mk ⟨474063118670578,94,[(2,1),(659,1),(359683701571,1)],2,0,20001018⟩ [c2369] (by decide +kernel)
def c2411:=mk ⟨493545164643342,94,[(2,1),(3,4),(7,1),(19,1),(262657,1),(87211,1)],2,0,27019022045013024016019045042010021044013016042039007018044041010044013039036004015041038007044041010036033001025017020046043011022045014017043040008019045042011045014040037005016042039008045042011037034002045013039036005042039008034031⟩ [c2104,c2140,c2164,c2202,c2230,c2278,c2304,c2347,c2371] (by decide +kernel)
def c2412:=mk ⟨496948924399502,94,[(2,1),(847477,1),(293193163,1)],2,0,39001037⟩ [c2372] (by decide +kernel)
def c2413:=mk ⟨496948924399503,95,[(3,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,35035022038025025011040027028014030017017002045032032019035022022008037024025011027014014046⟩ [c16,c24,c54,c61,c184,c209,c307,c314,c342,c470,c2170,c2237,c2349,c2412] (by decide +kernel)
def c2414:=mk ⟨500399958596721,94,[(3,1),(709,1),(235260911423,1)],2,0,21002018⟩ [c2351] (by decide +kernel)
def c2415:=mk ⟨533759955836503,94,[(11,1),(139,1),(577,1),(605010191,1)],2,0,37020024006031013017⟩ [] (by decide +kernel)
def c2416:=mk ⟨541786421337804,94,[(2,2),(3,4),(73,1),(262657,1),(87211,1)],2,0,27015024043012021044040009018041037006015038034003025045013022045042010019042039007016039036004045013036033001024046043011021043040008018040037005046015037034002046043012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2193,c2208,c2238,c2270,c2284,c2309,c2336,c2352,c2375] (by decide +kernel)
def c2417:=mk ⟨558586000294014,94,[(2,1),(3,1),(7,1),(11,1),(193,1),(6264562729,1)],2,0,31016024010025011019004028013021007022008016001029015022008024009017002026012019005021006014⟩ [c2353] (by decide +kernel)
def c2418:=mk ⟨558586000294015,95,[(5,1),(17,1),(29,1),(113,1),(127,1),(15790321,1)],3,1000,35035022039026026013040027028014031018018004044031031017035021022008036023023010027014014046⟩ [c1,c16,c24,c209,c487,c671,c2324,c2417] (by decide +kernel)
def c2419:=mk ⟨562949953421309,94,[(19,1),(4967,1),(5965159033,1)],2,0,31008023⟩ [] (by decide +kernel)
def c2420:=mk ⟨562949953421310,95,[(2,1),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(241,1),(257,1),(673,1)],3,1000,46033038040040043025038041041044026046046031033034036018040043043046028032035035038020033036036038021040041043025043046028046028031012041044044046029033036036039021034037037039022041041044026044047029047029032013036038038041023043043046028046031031033015044044047029046031031034016036036039021039041023041024026007043045045030035037037040022035038038041023043043046028045030031033015037040040043025044044029032032035017045045030033033035018037038040022040043025043025028009038041041043026045046030033033036018046046031034034036019038038041023041044026044026029010033035035038020040040043025043045028046028030012041041044026043046028046028031013033033036018036038020038021023004040042042045027047047032034034037019032035035038020040040043025042045027045028030012034037037040022041041044026044047029047029032014042042045027045030030032015034035037019037040022040022025006035038038040023042043045027045030030033015043043046028046031031033016035035038020038041023041023026007045045030032032035017037037040022040042025043025027009038038041023040043025043025028010045030030033015033035017035018020001044046046031036038038041023037039039042024044044047029046031032034016038041041044026046046031033033036018046046031034034037019038039041023041044026044026029010039042042044027046047031034034037019032035035037020040040042025042045027045027030011034036037039021041041044026044046029047029031013042042045027044029029032014034034037019037040022040022025005041043043046028033035035038020034036036039021041041044026043046028046029031013035038038041023043043045028045030030033015043043046028046031031034016035036038020038041023041023026007036039039041024043044046028046031031034016044044047029047032032034017037037039022039042024042024027008046046031033034036018038038041023041043026044026028010039039042024041044026044026029011046031031034016034037019037019022002038040040043025045045030032032035017046046031033033036018038038041023040043025043026028010032035035038020040040042025042045027045027030012040040043025043046028046028031013032033035017035038020038020023004033036036038021040041043025043046028046028031013041041044026044046029047029031014034034036019036039021039021024005043043046028046030031033015035035038020038040023041023025007036036039021038041023041023026008043046028046028031013031034016034016019⟩ [c20,c42,c43,c59,c91,c93,c104,c106,c129,c188,c190,c205,c211,c317,c318,c330,c332,c479,c495,c497,c661,c678,c680,c681,c683,c685,c689,c854,c855,c858,c869,c873,c875,c876,c877,c880,c1072,c1076,c1084,c1091,c1093,c1094,c1095,c1097,c1293,c1298,c1299,c1302,c1306,c1314,c1317,c1503,c1507,c1509,c1510,c1514,c1515,c1695,c1700,c1703,c1704,c1706,c1707,c1708,c1709,c1712,c2094,c2125,c2130,c2143,c2152,c2162,c2183,c2187,c2191,c2206,c2216,c2228,c2240,c2257,c2261,c2268,c2282,c2286,c2302,c2311,c2325,c2355,c2377,c2419] (by decide +kernel)
def c2421:=mk ⟨562949953421311,96,[(127,1),(4432676798593,1)],4,2001000,14⟩ [c24,c2123,c2419,c2420] (by decide +kernel)
def c2422:=mk ⟨562949953421312,97,[(2,49)],5,3002001000,47045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2419,c2420,c2421] (by decide +kernel)
def c2423:=mk ⟨565157600297474,94,[(2,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,34034021037024024011038025025012028015015001045032032019035022022009036023023010026013013045⟩ [] (by decide +kernel)
def c2424:=mk ⟨567382630219904,94,[(2,7),(4432676798593,1)],2,0,13011009007005003001⟩ [] (by decide +kernel)
def c2425:=mk ⟨567382630219905,95,[(3,1),(5,1),(17,1),(29,1),(43,1),(113,1),(15790321,1)],3,1000,35038025039026029016040028030017031018021007044031034020035022024011036023026013027014017002045032035022036023026013037025027014028015018004041028031017032019021008033020023010024011014046⟩ [c1,c11,c16,c54,c329,c494,c671,c864,c2258,c2326,c2357,c2424] (by decide +kernel)
def c2426:=mk ⟨571885666967681,94,[(11,1),(43,1),(193,1),(6264562729,1)],2,0,31016021006024010014⟩ [] (by decide +kernel)
def c2427:=mk ⟨571885666967682,95,[(2,1),(3,2),(19,1),(73,1),(262657,1),(87211,1)],3,1000,28016020043040007025044013017040037004022045041010045014037034001026046014018041038005023046043011046015038035002020043040008046043012035032⟩ [c879,c1096,c1104,c1316,c1319,c1525,c2078,c2110,c2132,c2171,c2193,c2238,c2242,c2289,c2313,c2359,c2381,c2426] (by decide +kernel)
def c2428:=mk ⟨577037790093517,94,[(34519,1),(199679,1),(83717,1)],2,0,28033031⟩ [] (by decide +kernel)
def c2429:=mk ⟨581109629338128,94,[(2,4),(3,1),(11,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,32034037039017043046025028031033010029031034036014040043045022045025028030007030032035037015041044023026029031008044027029032034012038041043020043045023026028005045028030033036013039042044021044024027029006042045025027030033010036039041018041043021024026003043026028031034011037040042019042045022025027004040043046023046025028031008034037039016039042019045022024001042045024027030032009035038040018040043020046023025002039042044021044024027029006032035037015037040017043020022⟩ [c2360] (by decide +kernel)
def c2430:=mk ⟨600479950316065,94,[(5,1),(486391,1),(246912443,1)],2,0,40004035⟩ [] (by decide +kernel)
def c2431:=mk ⟨600479950316066,95,[(2,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,27033035038013036038041016044023024027001045047025031033036011034036039014042045021047022025⟩ [c2384,c2430] (by decide +kernel)
def c2432:=mk ⟨605526000318722,94,[(2,1),(7,1),(41,1),(607,1),(1737929729,1)],2,0,34017024007029012019001033015022005027010017⟩ [] (by decide +kernel)
def c2433:=mk ⟨632084158227438,95,[(2,1),(3,3),(7,1),(73,1),(262657,1),(87211,1)],2,0,28016023045042010025044013020042039007022045041010017039036004019042038007045014036033001026046014021043040008023046043011018040037005020043040008046015037034002017040037005046043012034031⟩ [c2078,c2110,c2132,c2171,c2176,c2193,c2223,c2238,c2246,c2270,c2294,c2309,c2319,c2364,c2386] (by decide +kernel)
def c2434:=mk ⟨637677823344495,95,[(3,1),(5,1),(17,1),(29,1),(43,1),(127,1),(15790321,1)],2,0,35038025039026029016040027030017031018021007044031034020035021024011036023026013027014017002045032035022036023026013037024027014028015018004041028031017032018021008033020023010024011014046⟩ [c1,c11,c24,c61,c2266,c2333,c2365] (by decide +kernel)
def c2435:=mk ⟨643371375338642,95,[(2,1),(103,1),(2143,1),(11119,1),(131071,1)],2,0,36040015023028034001034038045013047021026032⟩ [c2388] (by decide +kernel)
def c2436:=mk ⟨662598565866004,95,[(2,2),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,35035022038025025012040027028014030017017003046033033020036023023010038025026012028015015001044031031018034021021008037023024010026013013046⟩ [c2349,c2390] (by decide +kernel)
def c2437:=mk ⟨667199944795627,95,[(667199944795627,1)],2,0,0⟩ [] (by decide +kernel)
def c2438:=mk ⟨667199944795628,96,[(2,2),(709,1),(235260911423,1)],3,1000,23003021001019⟩ [c101,c154,c233,c2351,c2392,c2437] (by decide +kernel)
def c2439:=mk ⟨667199944795629,97,[(3,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],4,2001000,30017021044042008024047044011047015039036002027046014018042039005021044041008048044012036033⟩ [c79,c151,c166,c274,c389,c573,c756,c950,c952,c1119,c1159,c1326,c1339,c1342,c1534,c1537,c1550,c1577,c1670,c1728,c1765,c1766,c1822,c1910,c1920,c2008,c2031,c2033,c2068,c2078,c2104,c2132,c2164,c2176,c2242,c2246,c2313,c2368,c2437,c2438] (by decide +kernel)
def c2440:=mk ⟨706447000371842,95,[(2,1),(17,1),(7757,1),(31729,1),(84421,1)],2,0,34038041010026030033001032036039008025028031⟩ [c2394] (by decide +kernel)
def c2441:=mk ⟨750599937895081,95,[(750599937895081,1)],2,0,0⟩ [] (by decide +kernel)
def c2442:=mk ⟨750599937895082,96,[(2,1),(11,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],3,1000,34036039041019042045047024047027030032009045027030033035012035038041018041043020046023026001032034037039017040043045023045048025028030007043046025028031033010033036039016039041018044021024⟩ [c2,c7,c47,c75,c94,c228,c267,c365,c491,c605,c673,c790,c872,c1208,c1353,c1522,c1646,c1716,c1794,c2293,c2398,c2441] (by decide +kernel)
def c2443:=mk ⟨756510173626540,95,[(2,2),(5,1),(17,1),(29,1),(43,1),(113,1),(15790321,1)],2,0,35038025039026029016040028030017031018021008044031034020035022024011036023026013027014017003046033036023037024027014038026028015029016019006042029032019033020022010034021024011025012015001044031034021035022025012037024026013028014017004040027030017031018020008032019022009023010013045⟩ [c2357,c2399] (by decide +kernel)
def c2444:=mk ⟨762514222623575,95,[(5,2),(27239,1),(9173,1),(122069,1)],2,0,37034041009032029036004028025032⟩ [] (by decide +kernel)
def c2445:=mk ⟨762514222623576,96,[(2,3),(3,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,29017021044041008026045014018041038005027047015019042039006024047044012047016039036003026045013017040037004023045042010045014037034001024046043011047015038035002021043040008047044012035032⟩ [c151,c230,c274,c374,c879,c1006,c1096,c1104,c1142,c1214,c1222,c1319,c1357,c1362,c1449,c1573,c1577,c1765,c2078,c2110,c2132,c2145,c2171,c2185,c2208,c2242,c2259,c2289,c2313,c2332,c2359,c2374,c2401,c2444] (by decide +kernel)
def c2446:=mk ⟨828248207332505,96,[(5,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,36036023039026026013041028029015031018018004045032032018035021021008037024024011027014014046⟩ [c16,c24,c2349] (by decide +kernel)
def c2447:=mk ⟨847736400446211,96,[(3,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,36036023039026026013040027027014030017017002046033033020036023023010037024024011027014014046⟩ [c1,c11,c16,c24,c54,c61,c2379] (by decide +kernel)
def c2448:=mk ⟨857828500451522,96,[(2,1),(29,1),(137,1),(337279,1),(320083,1)],2,0,25046046012016037037001023044044010014035035⟩ [c1,c5,c2406] (by decide +kernel)
def c2449:=mk ⟨857828500451523,97,[(3,3),(19,1),(73,1),(262657,1),(87211,1)],3,1000,30017021045042008027046014018042039005024047043011047015039036002021044040008047044012036033⟩ [c151,c274,c430,c607,c756,c950,c952,c1157,c1159,c1380,c1381,c1537,c1577,c1592,c1728,c1765,c2031,c2068,c2078,c2115,c2132,c2178,c2193,c2242,c2270,c2313,c2381,c2448] (by decide +kernel)
def c2450:=mk ⟨889599926394171,96,[(3,2),(151,1),(853,1),(3797,1),(202109,1)],2,0,39042020047025029040005036039017044022026037002033036014041019023034⟩ [c2315,c2382] (by decide +kernel)
def c2451:=mk ⟨889599926394172,97,[(2,2),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,30018022045042009025047044012048016039036003028048016020043040007023045042010046014037034001027046014018041038005021043040008047044012036033⟩ [c79,c125,c151,c191,c230,c312,c389,c503,c616,c756,c879,c952,c1006,c1104,c1119,c1222,c1250,c1342,c1393,c1473,c1577,c1602,c1670,c1683,c1782,c1788,c2078,c2104,c2110,c2140,c2145,c2176,c2180,c2223,c2242,c2271,c2289,c2332,c2368,c2408,c2450] (by decide +kernel)
def c2452:=mk ⟨900719925474098,96,[(2,1),(71,1),(6343098066719,1)],2,0,14001012⟩ [c2409] (by decide +kernel)
def c2453:=mk ⟨900719925474099,97,[(3,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,29035037040015038040043018046025026029002046048026032034037012035037040015043046022048023026⟩ [c4,c28,c29,c69,c169,c225,c292,c367,c368,c373,c546,c553,c831,c1044,c1049,c1051,c1262,c1263,c1267,c1478,c1501,c1690,c1692,c1697,c1778,c1780,c2384,c2452] (by decide +kernel)
def c2454:=mk ⟨948126237341156,96,[(2,2),(659,1),(359683701571,1)],2,0,22003020001018⟩ [c2369,c2410] (by decide +kernel)
def c2455:=mk ⟨948126237341157,97,[(3,4),(7,1),(73,1),(262657,1),(87211,1)],3,1000,30017024047044011027046014021044041008024047043011018041038005021044040008047015038035002018041037005047044012035032⟩ [c79,c166,c289,c446,c626,c1342,c1550,c1577,c1740,c1765,c2008,c2033,c2070,c2078,c2117,c2132,c2176,c2184,c2193,c2246,c2270,c2319,c2336,c2386,c2454] (by decide +kernel)
def c2456:=mk ⟨993897848799006,96,[(2,1),(3,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,36036023039026026013041028029015031018018004046033033020036023023010038025026012028015015001047034034021037024024011039026027013029016016002044031031018034021021008036023024010026013013045⟩ [c2349,c2390,c2413] (by decide +kernel)
def c2457:=mk ⟨1000799917193442,96,[(2,1),(3,1),(709,1),(235260911423,1)],2,0,23004020001021002018⟩ [c2351,c2392,c2414] (by decide +kernel)
def c2458:=mk ⟨1000799917193443,97,[(4357,1),(229699315399,1)],3,1000,24⟩ [c283,c2457] (by decide +kernel)
def c2459:=mk ⟨1083572842675608,96,[(2,3),(3,4),(73,1),(262657,1),(87211,1)],2,0,29017026045014023046042011020043039008017040036005027047015024047044012021044041009018041038006047015038035003026045013023045042010020042039007017039036004045014036033001024046043011021043040008018040037005046015037034002046043012034031⟩ [c2078,c2110,c2132,c2145,c2171,c2185,c2193,c2208,c2238,c2259,c2270,c2284,c2309,c2327,c2336,c2352,c2375,c2395,c2416] (by decide +kernel)
def c2460:=mk ⟨1117172000588030,96,[(2,1),(5,1),(17,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,36036023040027027014041028029015032019019006045032032018036022023009037024024011028015015047001034034021038025025012039026027013030017017004043030030017034020021008035022022009026013013045⟩ [c2418] (by decide +kernel)
def c2461:=mk ⟨1125899906842621,96,[(59,1),(176329,1),(108224111,1)],2,0,44011033⟩ [] (by decide +kernel)
def c2462:=mk ⟨1125899906842622,97,[(2,1),(127,1),(4432676798593,1)],3,1000,16001014⟩ [c24,c49,c2421,c2461] (by decide +kernel)
def c2463:=mk ⟨1125899906842623,98,[(3,1),(11,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],4,2001000,36038041043021044047026029032034010047029032035037013037040043020043045022048025027002033035038040018041044046023046048026029031007044047049026049029032034010034037040017040042019045022024⟩ [c2,c13,c47,c55,c84,c109,c126,c177,c178,c228,c267,c304,c347,c360,c371,c421,c491,c513,c514,c534,c635,c673,c675,c695,c752,c813,c819,c839,c866,c910,c946,c1023,c1058,c1059,c1122,c1123,c1208,c1231,c1276,c1281,c1327,c1343,c1391,c1440,c1455,c1487,c1522,c1535,c1536,c1596,c1598,c1666,c1673,c1716,c1718,c1727,c1774,c1794,c1813,c1817,c1843,c2003,c2022,c2179,c2244,c2252,c2317,c2398,c2461,c2462] (by decide +kernel)
def c2464:=mk ⟨1125899906842624,99,[(2,50)],5,3002001000,49047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2461,c2462,c2463] (by decide +kernel)
def c2465:=mk ⟨1130315200594948,96,[(2,2),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,36036023039026026013040027027014030017017003034034021037024024011038025025012028015015047001045032032019035022022009036023023010026013013045⟩ [c2423] (by decide +kernel)
def c2466:=mk ⟨1134765260439810,96,[(2,1),(3,1),(5,1),(17,1),(29,1),(43,1),(113,1),(15790321,1)],2,0,36039026040027030017041029031018032019022009045032035021036023025012037024027014028015018004046033036023037024027014038026028015029016019006042029032018033020022009034021024011025012015047001034037024038025028015039027029016030017020007043030033020034021023011035022025012026013016002044031034021035022025012036024026013027014017004040027030017031018020008032019022009023010013045⟩ [c2357,c2399,c2425] (by decide +kernel)
def c2467:=mk ⟨1143771333935363,96,[(7,1),(557,1),(1571,1),(186728147,1)],2,0,42022025005037017020⟩ [] (by decide +kernel)
def c2468:=mk ⟨1143771333935364,97,[(2,2),(3,2),(19,1),(73,1),(262657,1),(87211,1)],3,1000,30018022045042009027046015019042039006024047043012047016039036003028048016020043040007025048045013017040037004022045042010045014037034001027046014018041038005024046043011046015038035002021043040008046043012035032⟩ [c151,c274,c430,c879,c1006,c1096,c1104,c1214,c1222,c1316,c1319,c1448,c1449,c1525,c1649,c2078,c2110,c2132,c2145,c2171,c2193,c2208,c2238,c2242,c2284,c2289,c2313,c2332,c2359,c2381,c2401,c2427,c2467] (by decide +kernel)
def c2469:=mk ⟨1162219258676256,96,[(2,5),(3,1),(11,1),(251,1),(601,1),(1801,1),(4051,1)],2,0,34036039041019045027030033035012031033036038016042045047024027030032009032034037039017043046025028031033010046029031034036014040043045022045025028030007030032035038015041044046023046026029031008044027029032035012038041043020043045023026028005045028030033036013039042044021044047024027029006042045025027030033010036039041018041044021047024026003044047026029032034011037040042020042045022025027004041044046023046026029031008034037039017039042019045022024001042045047024027030032009035038041018041043020046023025002039042044021044046024027029006032035038015038040017043020022⟩ [c2360,c2402,c2429] (by decide +kernel)
def c2470:=mk ⟨1162219258676257,97,[(23,1),(89,1),(881,1),(3191,1),(201961,1)],3,1000,40043021028031043009031035046013041019023034⟩ [c1520,c2469] (by decide +kernel)
def c2471:=mk ⟨1200959900632131,96,[(3,1),(179,1),(17863,1),(125198701,1)],2,0,44017029002041014026⟩ [c2403] (by decide +kernel)
def c2472:=mk ⟨1200959900632132,97,[(2,2),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,29035037040015038040043018046025026029003047027033035038013036038041016044047023024027001045047025031033036012034036039014042045021047022025⟩ [c4,c340,c2384,c2431,c2471] (by decide +kernel)
def c2473:=mk ⟨1264168316454876,97,[(2,2),(3,3),(7,1),(73,1),(262657,1),(87211,1)],2,0,30018025047044012027046015022044041009024047043012019041038006021044040009047016038035003028048016023045042010025048045013020042039007022045042010017039036004019042039007045014036033001027046014021043040008024046043011018040037005021043040008046015037034002018040037005046043012034031⟩ [c79,c166,c289,c446,c2078,c2110,c2132,c2145,c2171,c2176,c2193,c2208,c2223,c2238,c2246,c2270,c2271,c2284,c2294,c2309,c2319,c2338,c2352,c2364,c2386,c2405,c2433] (by decide +kernel)
def c2474:=mk ⟨1286742750677284,97,[(2,2),(103,1),(2143,1),(11119,1),(131071,1)],2,0,38042017025030036003036040047015023028034001034039045013047021026033⟩ [c2388,c2435] (by decide +kernel)
def c2475:=mk ⟨1334399889591257,97,[(1334399889591257,1)],2,0,0⟩ [] (by decide +kernel)
def c2476:=mk ⟨1334399889591258,98,[(2,1),(3,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,31019023046043010026048045013017040037004028047016020043040007023045042010046014037034001029048017021044041008024046043011047015038035002026049046014018041038005021043040008047044012035032⟩ [c79,c125,c151,c166,c230,c237,c274,c374,c503,c692,c879,c1096,c1104,c1119,c1250,c1319,c1339,c1342,c1470,c1473,c1550,c1577,c1665,c1670,c1683,c1765,c1822,c1830,c2078,c2104,c2110,c2132,c2140,c2164,c2171,c2176,c2202,c2223,c2242,c2246,c2289,c2294,c2313,c2359,c2368,c2408,c2439,c2475] (by decide +kernel)
def c2477:=mk ⟨1412894000743684,97,[(2,2),(17,1),(7757,1),(31729,1),(84421,1)],2,0,36040043012028032035003034038041010027030033001032036039008025028031⟩ [c2394,c2440] (by decide +kernel)
def c2478:=mk ⟨1412894000743685,98,[(5,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,38038025041028028014042029029016032019019004047034034020037023023010038024025011027014014046⟩ [c1,c16,c24,c36,c82,c88,c307,c329,c471,c487,c542,c722,c826,c851,c1037,c1125,c1146,c1355,c1442,c1752,c2170,c2379,c2477] (by decide +kernel)
def c2479:=mk ⟨1501199875790163,97,[(3,2),(709,1),(235260911423,1)],2,0,24005021002018⟩ [c2351,c2414] (by decide +kernel)
def c2480:=mk ⟨1501199875790164,98,[(2,2),(11,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],3,1000,36038041043021044047026029032034011047029032035037014037040043020043045022048025028003034036039041019042045047025047027030032009045048027030033035012035038041018041043020046023026001032034037040017040043045023046048025028030007043046048025048028031033010034037039016039041019044022024⟩ [c2,c7,c22,c47,c75,c84,c94,c123,c147,c177,c228,c267,c310,c365,c467,c491,c605,c673,c732,c790,c839,c872,c929,c999,c1058,c1080,c1208,c1281,c1353,c1485,c1496,c1522,c1646,c1673,c1716,c1760,c1794,c1801,c2293,c2337,c2398,c2442,c2479] (by decide +kernel)
def c2481:=mk ⟨1501199875790165,99,[(5,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],4,2001000,31037039042017040042045020048026028031004047048027033035038012036037040015044047022048024027⟩ [c4,c28,c51,c112,c169,c225,c361,c367,c373,c443,c622,c627,c751,c831,c944,c1043,c1044,c1049,c1149,c1259,c1262,c1369,c1370,c1501,c1578,c1690,c1697,c1776,c1778,c1780,c2013,c2168,c2233,c2384,c2479,c2480] (by decide +kernel)
def c2482:=mk ⟨1566469435607129,97,[(31,1),(89,1),(881,1),(3191,1),(201961,1)],2,0,40043021028031043009031034045012040018022033⟩ [] (by decide +kernel)
def c2483:=mk ⟨1601279867509509,97,[(3,1),(11,1),(139,1),(577,1),(605010191,1)],2,0,40023027009034016020002037020024006031013017⟩ [c2415] (by decide +kernel)
def c2484:=mk ⟨1628420204246959,97,[(233,1),(1103,1),(2089,1),(3033169,1)],2,0,34036015040019021040⟩ [] (by decide +kernel)
def c2485:=mk ⟨1656496414665010,97,[(2,1),(5,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,37037024040027027014042029030016032019019006046033033019036022022009038025025012028015015047001035035022038025025012040027028014030017017004044031031018034020021007036023023010026013013045⟩ [] (by decide +kernel)
def c2486:=mk ⟨1675758000882044,97,[(2,2),(418939500220511,1)],2,0,3001⟩ [] (by decide +kernel)
def c2487:=mk ⟨1675758000882045,98,[(3,1),(5,1),(17,1),(29,1),(113,1),(127,1),(15790321,1)],3,1000,38038025042029029016043030031017034021021007047034034020038024025011039026026013030017017002048035035022039026026013040027028014031018018004044031031017035021022008036023023010027014014046⟩ [c1,c11,c16,c24,c54,c61,c209,c342,c487,c668,c671,c864,c2324,c2393,c2418,c2486] (by decide +kernel)
def c2488:=mk ⟨1695472800892422,97,[(2,1),(3,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,37037024040027027014041028028015031018018004047034034021037024024011038025025012028015015047001035035022038025025012039026026013029016016002045032032019035022022009036023023010026013013045⟩ [c2423] (by decide +kernel)
def c2489:=mk ⟨1715657000903045,97,[(5,1),(656671,1),(522531679,1)],2,0,40004036⟩ [] (by decide +kernel)
def c2490:=mk ⟨1715657000903046,98,[(2,1),(3,3),(19,1),(73,1),(262657,1),(87211,1)],3,1000,31019023046043010028047016020043040007025048044013048017040037004022045041010048045014037034001029017021044041008026046014018041038005023046043011046015038035002020043040008046043012035032⟩ [c879,c1096,c1104,c1316,c1319,c1523,c1525,c1722,c2078,c2110,c2132,c2171,c2193,c2238,c2242,c2270,c2289,c2309,c2313,c2359,c2381,c2427,c2449,c2489] (by decide +kernel)
def c2491:=mk ⟨1731113370280551,97,[(3,1),(34519,1),(199679,1),(83717,1)],2,0,31036034002028033031⟩ [c2428] (by decide +kernel)
def c2492:=mk ⟨1779199852788344,97,[(2,3),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,30019022045042010025047044013017039036005028017020043040009023045042011046015037034003027046015018041038007021043040009047044013036033001025047044013016039036005019042039007045042011034031⟩ [] (by decide +kernel)
def c2493:=mk ⟨1801439850948197,97,[(839,1),(910229,1),(2358887,1)],2,0,18037040⟩ [] (by decide +kernel)
def c2494:=mk ⟨1801439850948198,98,[(2,1),(3,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,30036038041016039041044019047026027030004047027033035038013036038041016044047023024027001048028034036039014037039042017045048024025028002045047025031033036011034036039014042045021047022025⟩ [c2384,c2431,c2453,c2493] (by decide +kernel)
def c2495:=mk ⟨1896252474682314,98,[(2,1),(3,4),(7,1),(73,1),(262657,1),(87211,1)],2,0,31019026048045013028047016023045042010025048044013020042039007022045041010048017039036004019042038007048045014036033001029017024046043011026046014021043040008023046043011018040037005020043040008046015037034002017040037005046043012034031⟩ [c2078,c2110,c2132,c2171,c2176,c2193,c2223,c2238,c2246,c2270,c2294,c2309,c2319,c2336,c2364,c2375,c2386,c2433,c2455] (by decide +kernel)
def c2496:=mk ⟨2001599834386885,98,[(5,1),(179,1),(17863,1),(125198701,1)],2,0,46019031004041014027⟩ [c2403] (by decide +kernel)
def c2497:=mk ⟨2001599834386886,99,[(2,1),(4357,1),(229699315399,1)],3,1000,26001024⟩ [c283,c383,c2458,c2496] (by decide +kernel)
def c2498:=mk ⟨2001599834386887,100,[(3,2),(7,1),(19,1),(73,1),(262657,1),(87211,1)],4,2001000,33020024047045011027047014018042039005030049017021045042008024047044011047015039036002027049046014050018042039005021044041008048045012036033⟩ [c79,c151,c166,c274,c289,c389,c430,c573,c756,c757,c950,c952,c1119,c1157,c1159,c1326,c1339,c1342,c1381,c1534,c1537,c1547,c1550,c1577,c1670,c1726,c1728,c1740,c1765,c1766,c1820,c1822,c1848,c1874,c1910,c1920,c2008,c2031,c2033,c2068,c2070,c2078,c2104,c2115,c2132,c2164,c2176,c2193,c2230,c2242,c2246,c2313,c2319,c2368,c2381,c2439,c2496,c2497] (by decide +kernel)
def c2499:=mk ⟨2119341001115527,98,[(7,2),(41,1),(607,1),(1737929729,1)],2,0,38021028011033016023005028010017⟩ [] (by decide +kernel)
def c2500:=mk ⟨2234344001176060,98,[(2,2),(5,1),(17,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,38038025042029029016043030031017034021021008047034034020038024025011039026026013030017017003036036023040027027014041028029015032019019006045032032019036022023010037024024011028015015047001047034034021038025025012040026027013031017017004043030030017034020021008035022022009026013013045⟩ [c2418,c2460] (by decide +kernel)
def c2501:=mk ⟨2251799813685245,98,[(5,1),(71,1),(6343098066719,1)],2,0,16004011⟩ [] (by decide +kernel)
def c2502:=mk ⟨2251799813685246,99,[(2,1),(3,1),(11,1),(31,1),(251,1),(601,1),(1801,1),(4051,1)],3,1000,37039042044022045048027030033035012048030033036038015038041044021044046023049026029004034036039041019042045047024047027030032009045048027030033035012035038041018041043020046023026001035037040042020043046048026048028031033010046049028031034036013036039042019042044021047024027002032034037039017040043045023045048025028030007043046048025048028031033010033036039016039041018044021024⟩ [c2,c7,c13,c32,c47,c75,c94,c109,c164,c192,c228,c267,c365,c371,c421,c491,c543,c605,c673,c675,c790,c791,c866,c872,c991,c1087,c1208,c1353,c1440,c1522,c1566,c1646,c1716,c1718,c1794,c1801,c1802,c1843,c2293,c2363,c2398,c2442,c2463,c2501] (by decide +kernel)
def c2503:=mk ⟨2251799813685247,100,[(7,1),(103,1),(2143,1),(11119,1),(131071,1)],4,2001000,41045019028033039005036040047014048023027034⟩ [c14,c105,c206,c411,c457,c741,c816,c926,c1184,c1237,c1313,c1611,c1702,c1784,c2107,c2217,c2388,c2501,c2502] (by decide +kernel)
def c2504:=mk ⟨2251799813685248,101,[(2,51)],5,3002001000,49047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2501,c2502,c2503] (by decide +kernel)
def c2505:=mk ⟨2287542667870727,98,[(2287542667870727,1)],2,0,0⟩ [] (by decide +kernel)
def c2506:=mk ⟨2287542667870728,99,[(2,3),(3,2),(19,1),(73,1),(262657,1),(87211,1)],3,1000,32020024047044011029048017021044041008026049045014018041038005030018022045042009027047015019042039006024047044012047016039036003029048016020043040007026048045013048017040037004023045042010048045014037034001027049046014018041038005024046043011047015038035002021043040008047044012035032⟩ [c151,c230,c274,c374,c430,c554,c879,c1006,c1096,c1104,c1142,c1214,c1222,c1316,c1319,c1357,c1362,c1448,c1449,c1525,c1572,c1573,c1577,c1649,c1762,c1765,c1835,c2078,c2110,c2132,c2145,c2171,c2185,c2193,c2208,c2238,c2242,c2259,c2284,c2289,c2313,c2327,c2332,c2359,c2374,c2381,c2401,c2427,c2445,c2468,c2505] (by decide +kernel)
def c2507:=mk ⟨2324438517352514,98,[(2,1),(23,1),(89,1),(881,1),(3191,1),(201961,1)],2,0,41044022029032044010032036047014042020024035001039043020027030042008031034045012040018022033⟩ [c2470] (by decide +kernel)
def c2508:=mk ⟨2401919801264263,98,[(7,1),(656671,1),(522531679,1)],2,0,41005036⟩ [] (by decide +kernel)
def c2509:=mk ⟨2401919801264264,99,[(2,3),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,31037039042017040042045020048027028031005029035037040015038040043018046025026029003047049027033035038014036038041016044047023049024027001045047025032033036012035036039014042045021047022025⟩ [c4,c15,c340,c437,c2384,c2431,c2472,c2508] (by decide +kernel)
def c2510:=mk ⟨2484744621997515,99,[(3,1),(5,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,39039026042029029016044031032018034021021007048035035021038024024011040027027014030017017049002036036023039026026013041028029015031018018004045032032018035021021008037024024011027014014046⟩ [c16,c24,c54,c61,c2349,c2413,c2446] (by decide +kernel)
def c2511:=mk ⟨2573485501354568,99,[(2,3),(103,1),(2143,1),(11119,1),(131071,1)],2,0,40044019027032038005038042017025030036003036041047015049023028035001034039045013047021026033⟩ [c2388,c2435,c2474] (by decide +kernel)
def c2512:=mk ⟨2573485501354569,100,[(3,4),(19,1),(73,1),(262657,1),(87211,1)],3,1000,33020024048045011030049017021045042008027049046014018042039005024047043011047015039036002021044040008047044012036033⟩ [c151,c274,c430,c607,c756,c793,c950,c952,c1157,c1159,c1380,c1381,c1537,c1577,c1589,c1592,c1728,c1765,c1772,c1874,c2031,c2068,c2078,c2115,c2132,c2178,c2193,c2242,c2250,c2270,c2313,c2336,c2381,c2449,c2511] (by decide +kernel)
def c2513:=mk ⟨2668799779182515,99,[(5,1),(11,1),(139,1),(577,1),(605010191,1)],2,0,42025029011036018022004038020024007031014018⟩ [c2415] (by decide +kernel)
def c2514:=mk ⟨2668799779182516,100,[(2,2),(3,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,33021025048045012028047015019042039006030049018022045042009025047044012048016039036003031019023046043010026048045013049017040037004028048016020043040007023045042010049046014037034001030049017021044041008024046043011047015039036002027049046014049018041038005021043040008047044012036033⟩ [c79,c125,c151,c166,c191,c230,c237,c274,c312,c321,c374,c389,c474,c503,c573,c616,c692,c756,c803,c879,c950,c952,c1006,c1096,c1104,c1119,c1159,c1214,c1222,c1250,c1319,c1339,c1342,c1393,c1449,c1470,c1473,c1550,c1577,c1600,c1602,c1665,c1670,c1683,c1765,c1777,c1782,c1788,c1820,c1822,c1829,c1830,c2078,c2104,c2110,c2132,c2140,c2145,c2164,c2171,c2176,c2180,c2202,c2208,c2223,c2242,c2246,c2253,c2271,c2289,c2294,c2313,c2332,c2338,c2359,c2368,c2401,c2408,c2439,c2451,c2476,c2513] (by decide +kernel)
def c2515:=mk ⟨2825788001487370,99,[(2,1),(5,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,39039026042029029016043030030017033020020006048035035021038024024011039025026012028015015047001037037024040027027014041028028015031018018004046033033020036022023009037023024011026013014045⟩ [c24,c2423,c2478] (by decide +kernel)
def c2516:=mk ⟨3002399751580329,99,[(3,1),(4357,1),(229699315399,1)],2,0,26002023⟩ [c2458] (by decide +kernel)
def c2517:=mk ⟨3002399751580330,100,[(2,1),(5,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,32038040043018041043046021049028029032006048049028034036039014037038041017045048023049025028001030036038041016039041044019047026027030004046047026032034037012035036039015043046021047023026⟩ [c4,c15,c28,c52,c225,c308,c361,c367,c373,c463,c469,c473,c831,c871,c964,c1049,c1082,c1174,c1292,c1494,c1497,c1501,c1628,c1684,c1690,c1697,c1791,c1796,c2384,c2431,c2481,c2516] (by decide +kernel)
def c2518:=mk ⟨3202559735019019,99,[(163,1),(332567,1),(59078639,1)],2,0,48014035⟩ [] (by decide +kernel)
def c2519:=mk ⟨3312992829330020,99,[(2,2),(5,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,39039026042029029016044031032018034021021008048035035021038024024011040027027014030017017003037037024040027027014042029030016032019019006046033033020036022023009038025025012028015015047001048035035022038025025012041027028014030017017004044031031018034020021008036023023010026013013045⟩ [c2485] (by decide +kernel)
def c2520:=mk ⟨3351516001764090,99,[(2,1),(3,1),(5,1),(17,1),(29,1),(113,1),(127,1),(15790321,1)],2,0,39039026043030030017044031032018035022022009048035035021039025026012040027027014031018018004036036023040027027014041028029015032019019006045032032018036022023009037024024011028015015047001037037024041028028015042029030016033020020007046033033020037023024011038025025012029016016048002047034034021038025025012039026027013030017017004043030030017034020021008035022022009026013013045⟩ [c2418,c2460,c2487] (by decide +kernel)
def c2521:=mk ⟨3431314001806091,99,[(23,1),(71,1),(3780781,1),(555767,1)],2,0,20044008047011041036⟩ [] (by decide +kernel)
def c2522:=mk ⟨3431314001806092,100,[(2,2),(3,3),(19,1),(73,1),(262657,1),(87211,1)],3,1000,33021025048045012030018022045042009027046015019042039006024047043012047016039036003031019023046043010028048016020043040007025048045013048017040037004022045042010048045014037034001030049017021044041008027049046014049018041038005024046043011049046015038035002021043040008046043012035032⟩ [c151,c274,c430,c607,c879,c1006,c1096,c1104,c1214,c1222,c1316,c1319,c1448,c1449,c1523,c1525,c1648,c1649,c1722,c1806,c2078,c2110,c2132,c2145,c2171,c2193,c2208,c2238,c2242,c2270,c2284,c2289,c2309,c2313,c2332,c2352,c2359,c2381,c2401,c2427,c2449,c2468,c2490,c2521] (by decide +kernel)
def c2523:=mk ⟨3558399705576688,99,[(2,4),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,32021024047044012027046015019041038007030019022045042011025047044013048017039036005029048017020043040009023045042011046015038035003027046015018041038007021044041009047044013036033001025047044013048017039036005019042039008045042011034031⟩ [c2492] (by decide +kernel)
def c2524:=mk ⟨3602879701896396,99,[(2,2),(3,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],2,0,31037039042017040042045020048027028031006048028034036039014037039042017045048024025028003029035037040015038040043018046025026029004046048026032034037012035037040015043046022048023026001047027033035038014036038041016044047023024027002044046024030032035011033035038013041044020046021024⟩ [c2431,c2472,c2494] (by decide +kernel)
def c2525:=mk ⟨3695261232714253,99,[(3695261232714253,1)],2,0,0⟩ [] (by decide +kernel)
def c2526:=mk ⟨4003199668773773,100,[(13,1),(2676433,1),(115055537,1)],2,0,48007041⟩ [] (by decide +kernel)
def c2527:=mk ⟨4003199668773774,101,[(2,1),(3,2),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,34022026049046013029048016020043040007031019023046043010026048045013049017040037004028047016020043040007023045042010049046014037034001032020024047044011027049046014050018041038005029049017021044041008024046043011050047015038035002026049046014049018041038005021043040008047044012035032⟩ [c79,c125,c151,c166,c230,c237,c274,c289,c374,c385,c430,c503,c554,c692,c879,c882,c1096,c1104,c1119,c1250,c1316,c1319,c1339,c1342,c1470,c1473,c1525,c1547,c1550,c1577,c1664,c1665,c1670,c1683,c1740,c1765,c1816,c1820,c1822,c1829,c1830,c1874,c2078,c2104,c2110,c2132,c2140,c2164,c2171,c2176,c2193,c2202,c2223,c2230,c2238,c2242,c2246,c2278,c2289,c2294,c2313,c2319,c2359,c2364,c2368,c2381,c2408,c2427,c2439,c2476,c2498,c2526] (by decide +kernel)
def c2528:=mk ⟨4238682002231054,100,[(2,1),(7,2),(41,1),(607,1),(1737929729,1)],2,0,40023030013035018025007030012019001039021028011033016023005028010018⟩ [c2432,c2499] (by decide +kernel)
def c2529:=mk ⟨4238682002231055,101,[(3,1),(5,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,41041028044031031017045032032019035022022007050037037023040026026013041027028014030017017049002038038025041028028014042029029016032019019004047034034020037023023010038024025011027014014046⟩ [c1,c11,c16,c24,c36,c54,c61,c82,c88,c89,c173,c183,c307,c329,c470,c471,c487,c494,c542,c649,c668,c722,c725,c826,c851,c920,c1037,c1040,c1070,c1125,c1146,c1256,c1345,c1355,c1365,c1442,c1569,c1643,c1752,c1866,c2170,c2237,c2379,c2447,c2478,c2528] (by decide +kernel)
def c2530:=mk ⟨4503599627370493,100,[(13,1),(23,1),(2192917,1),(6868571,1)],2,0,16047007048009040043⟩ [] (by decide +kernel)
def c2531:=mk ⟨4503599627370494,101,[(2,1),(7,1),(103,1),(2143,1),(11119,1),(131071,1)],3,1000,42046021029034040007037041048016049024028035001040044019027032038005035039046014047022026033⟩ [c14,c34,c105,c159,c206,c277,c741,c845,c926,c1053,c1313,c1443,c1702,c1798,c2388,c2435,c2503,c2530] (by decide +kernel)
def c2532:=mk ⟨4503599627370495,102,[(3,1),(5,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],4,2001000,34040042045020043045048023050029031034007050030036038041015039040043018047050025050026030002031037039042017040042045020048050026028031004047048027033035038012036037040015044047022048024027⟩ [c4,c28,c29,c51,c69,c112,c113,c169,c217,c225,c292,c361,c367,c368,c373,c443,c540,c546,c553,c622,c623,c627,c751,c807,c811,c831,c944,c945,c1043,c1044,c1049,c1051,c1149,c1154,c1259,c1261,c1262,c1263,c1267,c1369,c1370,c1371,c1476,c1478,c1501,c1578,c1579,c1580,c1690,c1692,c1697,c1767,c1776,c1778,c1780,c1834,c1837,c1883,c1885,c1886,c2013,c2040,c2045,c2168,c2233,c2235,c2307,c2384,c2453,c2481,c2530,c2531] (by decide +kernel)
def c2533:=mk ⟨4503599627370496,103,[(2,52)],5,3002001000,51049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2530,c2531,c2532] (by decide +kernel)
def c2534:=mk ⟨4803839602528527,100,[(3,2),(11,1),(139,1),(577,1),(605010191,1)],2,0,43026030012037019023005040023027009034016020002037020024006031013017⟩ [c2415,c2483] (by decide +kernel)
def c2535:=mk ⟨4803839602528528,101,[(2,4),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,33039041044019042044047022029030033007031037039042017040042045020048027028031005049029035037040016038040043018046049025026029003047049027034035038014037038041016044047023049024027001046047050025032033036012035036039014043046021047022025⟩ [c4,c15,c35,c340,c437,c560,c871,c1082,c1501,c1690,c1697,c2384,c2431,c2472,c2509,c2534] (by decide +kernel)
def c2536:=mk ⟨4803839602528529,102,[(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,42042029045032032018046033033019036022023008047034035021037024024010038025025011028014014047⟩ [c1,c16,c24,c74,c138,c184,c209,c243,c256,c294,c307,c450,c518,c671,c699,c749,c762,c826,c851,c941,c1037,c1125,c1385,c1408,c1591,c1657,c1735,c1752,c2095,c2144,c2170,c2258,c2266,c2324,c2349,c2379,c2534,c2535] (by decide +kernel)
def c2537:=mk ⟨4885260612740877,100,[(3,1),(233,1),(1103,1),(2089,1),(3033169,1)],2,0,37039018043022024043002034036015040019021040⟩ [c2484] (by decide +kernel)
def c2538:=mk ⟨4969489243995030,100,[(2,1),(3,1),(5,1),(17,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,40040027043030030017045032033019035022022009049036036022039025025012041028028015031018018004037037024040027027014042029030016032019019006046033033019036022022009038025025012028015015047001038038025041028028015043030031017033020020007047034034021037023024010039026026013029016016048002048035035022038025025012040027028014030017017004044031031018034020021007036023023010026013013045⟩ [c2485] (by decide +kernel)
def c2539:=mk ⟨5146971002709137,100,[(7,1),(17,1),(41,1),(607,1),(1737929729,1)],2,0,40023030013033015022005035018025007027010017⟩ [] (by decide +kernel)
def c2540:=mk ⟨5146971002709138,101,[(2,1),(3,4),(19,1),(73,1),(262657,1),(87211,1)],3,1000,34022026049046013031019023046043010028047016020043040007025048044013048017040037004022045041010048045014037034001032020024047044011029049017021044041008026049046014049018041038005023046043011049046015038035002020043040008046043012035032⟩ [c879,c1096,c1104,c1316,c1319,c1523,c1525,c1719,c1722,c1846,c2078,c2110,c2132,c2171,c2193,c2238,c2242,c2270,c2289,c2309,c2313,c2336,c2359,c2375,c2381,c2427,c2449,c2490,c2512,c2539] (by decide +kernel)
def c2541:=mk ⟨5193340110841653,100,[(3,2),(34519,1),(199679,1),(83717,1)],2,0,34039037005031036034002028033031⟩ [c2428,c2491] (by decide +kernel)
def c2542:=mk ⟨5337599558365032,100,[(2,3),(3,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,33022025048045013028047016020042039008030019022045042010025047044013048017039036005031020023046043012026048045014018040037006028048017020043040009023045042011046015037034003030049018021044041010024046043012047016039036004027049046015018041038007021043040009047044013036033001028047016019042039008022045042010048045014037034002025047044013048016039036005019042039007045042011034031⟩ [c2492] (by decide +kernel)
def c2543:=mk ⟨5651576002974740,101,[(2,2),(5,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,41041028044031031018045032032019035022022008050037037023040026026013041027028014030017017049003039039026042029029016043030030017033020020006048035035022038024025011039025026013028015016047001037037024040027027014041028028015031018018004046033033020036022023010037023024011026013014046⟩ [c1,c24,c49,c2423,c2465,c2478,c2515] (by decide +kernel)
def c2544:=mk ⟨6004799503160659,101,[(315691,1),(127241,1),(149489,1)],2,0,35032033⟩ [] (by decide +kernel)
def c2545:=mk ⟨6004799503160660,102,[(2,2),(5,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,34040042045020043045048023030031034008050030036038041016039040043019047050025027030003032038040043018041043046021049028029032006048049028034036039014037038041017045048023049025028001050030036038041017039041044019047050026027030004046047050026032034037012035036039015043046021047023026⟩ [c4,c15,c28,c35,c51,c52,c86,c225,c308,c340,c361,c367,c373,c406,c463,c469,c473,c579,c585,c589,c663,c831,c859,c862,c871,c964,c998,c1049,c1082,c1113,c1174,c1206,c1292,c1331,c1423,c1494,c1497,c1501,c1623,c1624,c1628,c1684,c1690,c1697,c1748,c1789,c1791,c1796,c1863,c1867,c2384,c2431,c2472,c2481,c2517,c2544] (by decide +kernel)
def c2546:=mk ⟨6004799503160661,103,[(3,3),(7,1),(19,1),(73,1),(262657,1),(87211,1)],4,2001000,36023027050048014030050017021045042008033020024048045011027050047014050018042039005030049017021045042008024047044011051048015039036002027049046014050018042039005021044041008048045012036033⟩ [c79,c151,c166,c274,c289,c389,c430,c446,c573,c607,c756,c757,c950,c951,c952,c1119,c1157,c1159,c1326,c1339,c1342,c1380,c1381,c1534,c1537,c1547,c1550,c1577,c1592,c1670,c1726,c1728,c1738,c1740,c1765,c1766,c1820,c1822,c1848,c1849,c1850,c1860,c1874,c1876,c1910,c1920,c1933,c2008,c2031,c2033,c2068,c2070,c2078,c2104,c2115,c2117,c2132,c2164,c2176,c2178,c2193,c2230,c2242,c2246,c2270,c2304,c2313,c2319,c2368,c2381,c2386,c2439,c2449,c2498,c2544,c2545] (by decide +kernel)
def c2547:=mk ⟨6862628003612183,101,[(11,1),(37,1),(689341,1),(24460309,1)],2,0,16043006046010037046⟩ [] (by decide +kernel)
def c2548:=mk ⟨6862628003612184,102,[(2,3),(3,3),(19,1),(73,1),(262657,1),(87211,1)],3,1000,35023027050047014032020024047044011029048017021044041008026049045014049018041038005033021025048045012030050018022045042009027050047015050019042039006024047044012050047016039036003032019023046043010029048016020043040007026048045013048017040037004023045042010048045014037034001030049017021044041008027049046014050018041038005024046043011050047015038035002021043040008047044012035032⟩ [c151,c230,c274,c374,c430,c554,c607,c734,c879,c1006,c1096,c1104,c1142,c1214,c1222,c1316,c1319,c1357,c1362,c1448,c1449,c1523,c1525,c1572,c1573,c1577,c1648,c1649,c1722,c1761,c1762,c1765,c1806,c1835,c1872,c1874,c2078,c2110,c2132,c2145,c2171,c2185,c2193,c2208,c2238,c2242,c2259,c2270,c2284,c2289,c2309,c2313,c2327,c2332,c2352,c2359,c2374,c2381,c2395,c2401,c2427,c2445,c2449,c2468,c2490,c2506,c2522,c2547] (by decide +kernel)
def c2549:=mk ⟨7116799411153376,101,[(2,5),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,34023026049046014029048017021043040009032021024047044013027049046015019041038007031019022045042011025047044013048017040037005029048017020043040009023046043011049046015038035003027049046015019041038007021044041010047044013036033001025047044013048017039036005019042039008046043011034031⟩ [c2492,c2523] (by decide +kernel)
def c2550:=mk ⟨7205759403792792,101,[(2,3),(3,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],2,0,33039041044019042044047022029030033008030036038041016039041044019047026027030005031037039042017040042045020048027028031006048028034036039014037039042017045048024025028003049029035037040016038040043018046049025026029004046048026032034037013035037040015043046022048023026001047049027034035038014037038041016044047023049024027002044046049024031032035011034035038013041044020046021024⟩ [c2431,c2472,c2494,c2509,c2524] (by decide +kernel)
def c2551:=mk ⟨7205759403792793,102,[(1871,1),(2207,1),(2621,1),(665789,1)],3,1000,42043021043022022037⟩ [c2550] (by decide +kernel)
def c2552:=mk ⟨8006399337547547,102,[(8006399337547547,1)],2,0,0⟩ [] (by decide +kernel)
def c2553:=mk ⟨8006399337547548,103,[(2,2),(3,2),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,36024028051048015031050018022045042009033021025048045012028050047015051019042039006030049018022045042009025047044012051048016039036003034022026049046013029048016020043040007031051019023046043010026048045013049017040037004028051048016051020043040007023045042010049046014037034001033020024047044011027049046014050018042039005030049017021044041008024046043011050047015039036002027049046014049018041038005021043040008047044012036033⟩ [c79,c125,c151,c166,c191,c230,c237,c274,c289,c312,c321,c374,c385,c389,c430,c474,c485,c503,c554,c573,c616,c652,c692,c756,c757,c803,c879,c882,c950,c952,c1006,c1008,c1096,c1104,c1119,c1157,c1159,c1214,c1222,c1250,c1316,c1319,c1339,c1342,c1381,c1393,c1448,c1449,c1470,c1473,c1525,c1547,c1550,c1577,c1600,c1602,c1649,c1664,c1665,c1670,c1683,c1740,c1765,c1775,c1777,c1782,c1788,c1816,c1820,c1822,c1829,c1830,c1874,c1881,c1887,c1888,c1892,c1893,c2078,c2104,c2110,c2132,c2140,c2145,c2164,c2171,c2176,c2180,c2193,c2202,c2208,c2223,c2230,c2238,c2242,c2246,c2253,c2271,c2278,c2284,c2289,c2294,c2313,c2319,c2321,c2332,c2338,c2359,c2364,c2368,c2381,c2401,c2405,c2408,c2427,c2439,c2451,c2468,c2476,c2498,c2514,c2527,c2552] (by decide +kernel)
def c2554:=mk ⟨8477364004462110,102,[(2,1),(3,1),(5,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,42042029045032032019046033033020036023023009038038024041027027014042028029015031018018004039039026042029029016043030030017033020020006048035035021038024024011039025026012028015015047001040040027043030030017044031031018034021021007049036036023039025026012040026027014029016017048002050037037024040027027014041028028015031018018050004046033033020036022023009037023024011026013014045⟩ [c24,c61,c2423,c2478,c2488,c2515,c2529] (by decide +kernel)
def c2555:=mk ⟨9007199254740989,102,[(2203,1),(5741,1),(712176643,1)],2,0,45021024⟩ [] (by decide +kernel)
def c2556:=mk ⟨9007199254740990,103,[(2,1),(3,1),(5,1),(53,1),(157,1),(1613,1),(2731,1),(8191,1)],3,1000,35041043046021044046049024031032035009051031037039042017040041044020048051026028031004032038040043018041043046021049028029032006048049028034036039014037038041017045048023049025028001033039041044019042044047022050029030033007049050029035037040015038039042018046049024050026029002050030036038041016039041044019047050026027030004046047050026032034037012035036039015043046021047023026⟩ [c4,c15,c28,c29,c52,c53,c69,c120,c225,c308,c361,c367,c368,c373,c463,c469,c472,c473,c540,c546,c553,c645,c648,c651,c831,c871,c964,c1049,c1051,c1082,c1086,c1174,c1175,c1267,c1292,c1305,c1401,c1494,c1497,c1498,c1501,c1628,c1684,c1685,c1686,c1690,c1692,c1697,c1791,c1792,c1796,c1831,c1834,c1837,c1897,c1898,c2384,c2431,c2453,c2481,c2494,c2517,c2532,c2555] (by decide +kernel)
def c2557:=mk ⟨9007199254740991,104,[(6361,1),(69431,1),(20394401,1)],4,2001000,26032048⟩ [c336,c714,c1768,c2555,c2556] (by decide +kernel)
def c2558:=mk ⟨9007199254740992,105,[(2,53)],5,3002001000,51049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2555,c2556,c2557] (by decide +kernel)
def c2559:=mk ⟨9607679205057057,102,[(3,1),(163,1),(332567,1),(59078639,1)],2,0,17038002048014035049⟩ [c2518] (by decide +kernel)
def c2560:=mk ⟨9607679205057058,103,[(2,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,43043030046033033020047034034021037024024010048035036022038025025012039026026013029016016048001041041028044031031018045032032019035022022008046033034020036023023010037024024011027014014046⟩ [c1,c5,c16,c24,c38,c49,c74,c122,c184,c209,c261,c280,c346,c671,c789,c851,c861,c978,c1075,c1721,c2423,c2536,c2559] (by decide +kernel)
def c2561:=mk ⟨10293942005418275,102,[(5,2),(79,1),(131,1),(359,1),(6829,1),(16229,1)],2,0,50034036045047020038046048022049024033035009045029032040042016033042044017044047020028030004041049025028036038012029037039013040042016024026⟩ [] (by decide +kernel)
def c2562:=mk ⟨10293942005418276,103,[(2,2),(3,4),(19,1),(73,1),(262657,1),(87211,1)],3,1000,36024028051048015033021025048045012030049018022045042009027050046015050019042039006024047043012050047016039036003034022026049046013031051019023046043010028051048016020043040007025048045013048017040037004022045042010048045014037034001033020024047044011030049017021044041008027049046014049018041038005024046043011049046015038035002021043040008046043012035032⟩ [c151,c274,c430,c607,c793,c879,c1006,c1096,c1104,c1214,c1222,c1316,c1319,c1448,c1449,c1523,c1525,c1648,c1649,c1719,c1722,c1803,c1806,c1846,c1900,c2078,c2110,c2132,c2145,c2171,c2193,c2208,c2238,c2242,c2270,c2284,c2289,c2309,c2313,c2332,c2336,c2352,c2359,c2375,c2381,c2401,c2416,c2427,c2449,c2468,c2490,c2512,c2522,c2540,c2561] (by decide +kernel)
def c2563:=mk ⟨10675199116730064,102,[(2,4),(3,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,35024027050047015030049018022044041010032021024047044012027049046015050019041038007033022025048045014028047016020042039008030050019022045042011025047044013048017039036005032020023046043012026048045014049018041038006029048017020043040009023045042011049046015038035003030049018021044041010024047044012047016039036004027049046015050018041038007021044041009047044013036033001028047016020042039008022045042011048045014037034002025047044013048017039036005019042039008045042011034031⟩ [c2492,c2523,c2542] (by decide +kernel)
def c2564:=mk ⟨12009599006321321,103,[(12009599006321321,1)],2,0,0⟩ [] (by decide +kernel)
def c2565:=mk ⟨12009599006321322,104,[(2,1),(3,3),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,37025029051049016032051019023046043010034022026049046013029051048016020043040007031050019023046043010026048045013049017040037004028051047016051020043040007023045042010049046014037034001035023027050047014030049017021044041008032051020024047044011027049046014050018041038005029052049017021044041008024046043011050047015038035002026049046014049018041038005021043040008047044012035032⟩ [c79,c125,c151,c166,c230,c237,c274,c289,c374,c385,c430,c446,c503,c554,c568,c607,c692,c734,c879,c882,c1096,c1099,c1104,c1119,c1250,c1316,c1319,c1339,c1342,c1470,c1473,c1523,c1525,c1547,c1550,c1577,c1664,c1665,c1670,c1683,c1722,c1738,c1740,c1765,c1815,c1816,c1820,c1822,c1829,c1830,c1860,c1874,c1888,c1910,c1917,c1920,c2078,c2104,c2110,c2132,c2140,c2164,c2171,c2176,c2193,c2202,c2223,c2230,c2238,c2242,c2246,c2270,c2278,c2289,c2294,c2304,c2309,c2313,c2319,c2347,c2359,c2364,c2368,c2381,c2386,c2408,c2427,c2433,c2439,c2449,c2476,c2490,c2498,c2527,c2546,c2564] (by decide +kernel)
def c2566:=mk ⟨14411518807585585,103,[(5,1),(7,1),(79,1),(131,1),(359,1),(6829,1),(16229,1)],2,0,35037046048021039047049023050025034036010045030032040043016034042044018044047020028031004046030033041043017034043045018045048021029031005041049025028036038012029037040013040042016050024026⟩ [] (by decide +kernel)
def c2567:=mk ⟨14411518807585586,104,[(2,1),(1871,1),(2207,1),(2621,1),(665789,1)],3,1000,44045023045024024039001042043021043022022037⟩ [c2551,c2566] (by decide +kernel)
def c2568:=mk ⟨14411518807585587,105,[(3,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,45045032048035035021049036036022039025026011050037038024040027027013041028028014031017017050002042042029045032032018046033033019036022023008047034035021037024024010038025025011028014014047⟩ [c1,c11,c16,c24,c54,c61,c74,c138,c163,c184,c209,c243,c256,c258,c294,c307,c314,c342,c392,c410,c450,c452,c470,c518,c632,c671,c699,c701,c749,c762,c826,c851,c864,c895,c941,c943,c957,c1037,c1040,c1070,c1125,c1150,c1256,c1345,c1385,c1408,c1591,c1594,c1613,c1657,c1735,c1752,c1771,c1812,c1855,c1866,c2095,c2144,c2155,c2170,c2207,c2237,c2258,c2266,c2324,c2326,c2333,c2349,c2379,c2393,c2413,c2447,c2536,c2566,c2567] (by decide +kernel)
def c2569:=mk ⟨16012798675095096,103,[(2,3),(3,2),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,36025028048016031050019023045042011033022025048045013028050047016020042039008030049019022045042010025047044013048017039036005034023026049046015029048017021043040009031020023046043012026048045014049018040037006028048017020043040009023045042011049046015037034003033021024047044013027049046015050019042039007030049018021044041010024046043012050047016039036004027049046015049018041038007021043040009047044013036033001031050019022045042011025048045013048017040037005028050047016019042039008022045042010048045014037034002025047044013048016039036005050019042039007045042011034031⟩ [c2492,c2542] (by decide +kernel)
def c2570:=mk ⟨18014398509481981,104,[(36217,1),(497401731493,1)],2,0,29⟩ [] (by decide +kernel)
def c2571:=mk ⟨18014398509481982,105,[(2,1),(6361,1),(69431,1),(20394401,1)],3,1000,27033049001025032047⟩ [c336,c435,c714,c1840,c2557,c2570] (by decide +kernel)
def c2572:=mk ⟨18014398509481983,106,[(3,4),(7,1),(19,1),(73,1),(262657,1),(87211,1)],4,2001000,39026030051017033020024048045011036023027051048014030050017021045042008033052020024048045011027050047014051018042039005030052049017052021045042008024047044011051048015039036002027050046014053050018042039005052021044041008048045012036033⟩ [c79,c151,c166,c274,c289,c389,c430,c446,c573,c607,c626,c756,c757,c793,c950,c951,c952,c1119,c1157,c1158,c1159,c1326,c1339,c1342,c1380,c1381,c1534,c1537,c1547,c1550,c1577,c1589,c1592,c1670,c1726,c1728,c1738,c1740,c1765,c1766,c1772,c1820,c1822,c1848,c1849,c1850,c1858,c1860,c1874,c1876,c1909,c1910,c1920,c1921,c1923,c1929,c1933,c2008,c2031,c2033,c2068,c2070,c2078,c2104,c2115,c2117,c2132,c2164,c2176,c2178,c2184,c2193,c2230,c2242,c2246,c2250,c2270,c2304,c2313,c2319,c2336,c2368,c2371,c2381,c2386,c2439,c2449,c2455,c2498,c2512,c2546,c2570,c2571] (by decide +kernel)
def c2573:=mk ⟨18014398509481984,107,[(2,54)],5,3002001000,53051049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2558,c2570,c2571,c2572] (by decide +kernel)
def c2574:=mk ⟨19215358410114115,104,[(5,1),(2423,1),(1586079934801,1)],2,0,26004021⟩ [] (by decide +kernel)
def c2575:=mk ⟨19215358410114116,105,[(2,2),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,45045032048035035022049036036023039026026012050037038024040027027014041028028015031018018050003043043030046033033020047034034021037024024010048035036022038025025012039026026013029016016048001041041028044031031018045032032019035022022008047033034020036023023010038024024011027014014046⟩ [c1,c5,c16,c18,c24,c38,c49,c66,c74,c77,c122,c184,c185,c209,c261,c280,c346,c357,c380,c442,c506,c671,c687,c789,c851,c861,c928,c978,c989,c1075,c1125,c1131,c1200,c1721,c1752,c1805,c1842,c2423,c2465,c2536,c2560,c2574] (by decide +kernel)
def c2576:=mk ⟨20587884010836551,104,[(227,1),(90695524276813,1)],2,0,15⟩ [] (by decide +kernel)
def c2577:=mk ⟨20587884010836552,105,[(2,3),(3,4),(19,1),(73,1),(262657,1),(87211,1)],3,1000,38026030050017035023027050047014032051020024047044011029052048017021044041008026049045014049018041038005036024028051048015033021025048045012030050018022045042009027050047015050019042039006024047044012050047016039036003035022026049046013032051019023046043010029051048016051020043040007026048045013051048017040037004023045042010048045014037034001033052020024047044011030052049017021044041008027049046014050018041038005024046043011050047015038035002052021043040008047044012035032⟩ [c151,c230,c274,c374,c430,c554,c607,c734,c793,c879,c932,c1006,c1096,c1104,c1142,c1214,c1222,c1316,c1319,c1357,c1362,c1448,c1449,c1523,c1525,c1572,c1573,c1577,c1648,c1649,c1719,c1722,c1761,c1762,c1765,c1803,c1806,c1835,c1846,c1871,c1872,c1874,c1900,c1919,c1920,c2078,c2110,c2132,c2145,c2171,c2185,c2193,c2208,c2238,c2242,c2259,c2270,c2284,c2289,c2309,c2313,c2327,c2332,c2336,c2352,c2359,c2374,c2375,c2381,c2395,c2401,c2416,c2427,c2445,c2449,c2459,c2468,c2490,c2506,c2512,c2522,c2540,c2548,c2562,c2576] (by decide +kernel)
def c2578:=mk ⟨20587884010836553,106,[(32377,1),(524287,1),(1212847,1)],4,2001000,30038040⟩ [c581,c1100,c1247,c2576,c2577] (by decide +kernel)
def c2579:=mk ⟨21350398233460128,104,[(2,5),(3,1),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,37026029049017032020024046043012034023026049046014029048017021043040009035024027050047016030049018022044041010032021024047044013027049046015050019041038007034022025048045014028050047016020043040008031050019022045042011025047044013048017040037005032051020023046043012026049046014049018041038006029051048017020043040009023046043011049046015038035003030049018022044041010024047044013050047016039036004027049046015050019041038007021044041010047044013036033001028050047016051020042039008022045042011049046014037034002025047044013051048017039036005050019042039008046043011034031⟩ [c2492,c2523,c2542,c2549,c2563] (by decide +kernel)
def c2580:=mk ⟨21350398233460129,105,[(37,1),(34519,1),(199679,1),(83717,1)],3,1000,39044042010029034032⟩ [c1444,c2428,c2579] (by decide +kernel)
def c2581:=mk ⟨24019198012642643,105,[(24019198012642643,1)],2,0,0⟩ [] (by decide +kernel)
def c2582:=mk ⟨24019198012642644,106,[(2,2),(3,3),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,39027031051018034021025048045012036024028051048015031050018022045042009033052021025048045012028050047015051019042039006030053049018022045042009025047044012051048016039036003037025029052049016032051019023046043010034022026049046013029051048016052020043040007031051019023046043010026048045013052049017040037004028051048016051020043040007023045042010049046014037034001036023027050047014030052049017021045042008033052020024047044011027049046014050018042039005030052049017052021044041008024046043011050047015039036002027049046014052049018041038005052021043040008047044012036033⟩ [c79,c125,c151,c166,c191,c230,c237,c274,c289,c312,c321,c374,c385,c389,c430,c446,c474,c485,c503,c554,c568,c573,c607,c616,c652,c666,c692,c734,c756,c757,c803,c836,c879,c882,c950,c951,c952,c1006,c1008,c1096,c1099,c1104,c1119,c1157,c1159,c1214,c1216,c1222,c1250,c1316,c1319,c1339,c1342,c1380,c1381,c1393,c1448,c1449,c1470,c1473,c1523,c1525,c1547,c1550,c1577,c1592,c1600,c1602,c1648,c1649,c1664,c1665,c1670,c1683,c1722,c1738,c1740,c1765,c1775,c1777,c1782,c1788,c1806,c1815,c1816,c1820,c1822,c1829,c1830,c1860,c1874,c1880,c1881,c1887,c1888,c1892,c1893,c1908,c1909,c1910,c1916,c1917,c1920,c1926,c2078,c2104,c2110,c2132,c2140,c2145,c2164,c2171,c2176,c2180,c2193,c2202,c2208,c2223,c2230,c2238,c2242,c2246,c2253,c2270,c2271,c2278,c2284,c2289,c2294,c2304,c2309,c2313,c2319,c2321,c2332,c2338,c2347,c2352,c2359,c2364,c2368,c2381,c2386,c2389,c2401,c2405,c2408,c2427,c2433,c2439,c2449,c2451,c2468,c2473,c2476,c2490,c2498,c2514,c2522,c2527,c2546,c2553,c2565,c2581] (by decide +kernel)
def c2583:=mk ⟨24019198012642645,107,[(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,47047034050037037023051038038024041027028013052039040026042028029014043030030016033019019051004043043029046032032018047033034019036022023008048035035022038024025010039026026011029014014048⟩ [c1,c16,c24,c36,c74,c82,c88,c138,c184,c209,c219,c243,c254,c256,c294,c307,c329,c388,c402,c450,c471,c487,c518,c542,c565,c671,c699,c722,c749,c762,c778,c826,c851,c941,c959,c976,c1035,c1037,c1066,c1125,c1146,c1161,c1249,c1355,c1385,c1408,c1442,c1591,c1657,c1675,c1699,c1735,c1752,c1824,c1862,c1896,c1904,c1944,c2072,c2095,c2144,c2153,c2170,c2182,c2243,c2258,c2266,c2274,c2324,c2349,c2357,c2365,c2379,c2418,c2446,c2478,c2536,c2581,c2582] (by decide +kernel)
def c2584:=mk ⟨28823037615171173,105,[(11,1),(6596077,1),(397247659,1)],2,0,49006043⟩ [] (by decide +kernel)
def c2585:=mk ⟨28823037615171174,106,[(2,1),(3,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],3,1000,46046033049036036023050037037024040027027013051038039025041028028015042029029016032019019051004043043030046033033020047034034021037024024010048035036022038025025012039026026013029016016048001044044031047034034021048035035022038025025011049036037023039026026013040027027014030017017049002041041028044031031018045032032019035022022008046033034020036023023010037024024011027014014046⟩ [c1,c5,c11,c16,c24,c30,c38,c49,c54,c61,c74,c92,c110,c122,c163,c184,c209,c236,c261,c280,c314,c342,c346,c415,c438,c512,c671,c789,c851,c861,c864,c978,c990,c1070,c1075,c1078,c1195,c1296,c1721,c1845,c2423,c2488,c2536,c2560,c2568,c2584] (by decide +kernel)
def c2586:=mk ⟨32025597350190192,105,[(2,4),(3,2),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,38027030050018033021025047044013035024027050047015030049018022044041010032021024047044012027049046015050019041038007036025028051048017031050019023045042011033022025048045014028050047016051020042039008030050019022045042011025047044013051048017039036005035023026049046015029048017021044041009032051020023046043012026048045014049018041038006029051048017051020043040009023045042011049046015038035003033021024047044013027050047015050019042039007030049018021044041010024047044012050047016039036004027049046015050018041038007021044041009047044013036033001031050019023045042011025048045014051048017040037005028050047016051020042039008022045042011048045014037034002025047044013051048017039036005050019042039008045042011034031⟩ [c2492,c2523,c2542,c2563,c2569] (by decide +kernel)
def c2587:=mk ⟨32025597350190193,106,[(47,1),(681395688301919,1)],3,1000,11⟩ [c2586] (by decide +kernel)
def c2588:=mk ⟨36028797018963965,106,[(5,1),(1871,1),(2207,1),(2621,1),(665789,1)],2,0,46047025047026026041004042042021043021022037⟩ [c2551] (by decide +kernel)
def c2589:=mk ⟨36028797018963966,107,[(2,1),(3,4),(7,1),(19,1),(73,1),(262657,1),(87211,1)],3,1000,40028032052019035022026049046013037025029052049016032051019023046043010034022026049046013029051048016052020043040007031050019023046043010026048045013052049017040037004028051047016051020043040007023045042010049046014037034001038026030053050017033052020024047044011035023027050047014030052049017053021044041008032052020024047044011027049046014053050018041038005029052049017052021044041008024046043011050047015038035002026049046014052049018041038005052021043040008047044012035032⟩ [c79,c125,c151,c166,c230,c237,c274,c289,c374,c385,c430,c446,c503,c554,c568,c607,c626,c692,c734,c750,c793,c879,c882,c932,c1096,c1099,c1104,c1119,c1250,c1316,c1318,c1319,c1339,c1342,c1470,c1473,c1523,c1525,c1547,c1550,c1577,c1664,c1665,c1670,c1683,c1719,c1722,c1738,c1740,c1765,c1815,c1816,c1820,c1822,c1829,c1830,c1846,c1858,c1860,c1874,c1888,c1907,c1908,c1909,c1910,c1916,c1917,c1920,c1929,c1933,c2078,c2104,c2110,c2132,c2140,c2164,c2171,c2176,c2193,c2202,c2223,c2230,c2238,c2242,c2246,c2270,c2278,c2289,c2294,c2304,c2309,c2313,c2319,c2336,c2347,c2359,c2364,c2368,c2371,c2375,c2381,c2386,c2408,c2411,c2427,c2433,c2439,c2449,c2455,c2476,c2490,c2495,c2498,c2512,c2527,c2540,c2546,c2565,c2572,c2588] (by decide +kernel)
def c2590:=mk ⟨36028797018963967,108,[(23,1),(31,1),(89,1),(881,1),(3191,1),(201961,1)],4,2001000,51032039042053020042045023051029033044010042046024052030034045010033036048014043053020024036⟩ [c0,c2,c12,c103,c116,c193,c227,c241,c515,c566,c700,c728,c743,c770,c907,c962,c1130,c1336,c1376,c1389,c1419,c1520,c1571,c1581,c1627,c1755,c1870,c1879,c1903,c1928,c1936,c1940,c2262,c2404,c2470,c2482,c2588,c2589] (by decide +kernel)
def c2591:=mk ⟨36028797018963968,109,[(2,55)],5,3002001000,53051049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2558,c2573,c2588,c2589,c2590] (by decide +kernel)
def c2592:=mk ⟨41175768021673105,106,[(5,1),(1901,1),(8069,1),(536870909,1)],2,0,49025029004045021024⟩ [] (by decide +kernel)
def c2593:=mk ⟨41175768021673106,107,[(2,1),(32377,1),(524287,1),(1212847,1)],3,1000,31039041001029037039⟩ [c1100,c1218,c2578,c2592] (by decide +kernel)
def c2594:=mk ⟨48038396025285288,106,[(2,3),(3,3),(7,1),(19,1),(73,1),(262657,1),(87211,1)],2,0,39028031051019034022026048045014036025028051048016031050019023045042011033022025048045013028050047016051020042039008030049019022045042010025047044013051048017039036005037026029052049018032051020024046043012034023026049046015029051048017021043040009031051020023046043012026048045014049018040037006028051048017051020043040009023045042011049046015037034003036024027050047016030049018022045042010033052021024047044013027049046015050019042039007030052049018021044041010024046043012050047016039036004027049046015049018041038007021043040009047044013036033001034022025048045014028051048016051020043040008031050019022045042011025048045013051048017040037005028050047016051019042039008022045042010048045014037034002025047044013051048016039036005050019042039007045042011034031⟩ [c2492,c2542,c2569] (by decide +kernel)
def c2595:=mk ⟨48038396025285289,107,[(13,1),(3695261232714253,1)],3,1000,7⟩ [c2525,c2594] (by decide +kernel)
def c2596:=mk ⟨48038396025285290,108,[(2,1),(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,48048035051038038025052039039026042028029015053040041027043030030016044031031018034021021053006044044030047033033020048034035021037024024010049036036023039026026012040027027013030016016049001046046033049036036023050037037024040027027013051038039025041028028014042029029016032019019051004042042029045031032018046032033019035022023008047034034021037024024010038025025011028014014047⟩ [c1,c5,c16,c24,c36,c38,c49,c63,c74,c82,c88,c122,c134,c138,c140,c184,c209,c219,c220,c243,c254,c256,c261,c280,c294,c295,c307,c329,c346,c352,c353,c388,c390,c402,c405,c428,c450,c471,c487,c500,c518,c521,c542,c571,c588,c603,c646,c662,c671,c699,c722,c762,c778,c789,c826,c829,c851,c861,c893,c917,c959,c960,c976,c978,c1035,c1037,c1066,c1075,c1110,c1125,c1128,c1146,c1161,c1166,c1167,c1189,c1249,c1252,c1287,c1322,c1355,c1385,c1392,c1408,c1442,c1488,c1532,c1545,c1567,c1591,c1657,c1675,c1699,c1721,c1735,c1752,c1769,c1785,c1797,c1814,c1824,c1825,c1862,c1889,c1896,c1911,c1932,c2095,c2291,c2349,c2357,c2390,c2399,c2418,c2423,c2460,c2478,c2485,c2515,c2536,c2560,c2583,c2594,c2595] (by decide +kernel)
def c2597:=mk ⟨64051194700380386,107,[(2,1),(47,1),(681395688301919,1)],2,0,12001010⟩ [c2587] (by decide +kernel)
def c2598:=mk ⟨64051194700380387,108,[(3,1),(37,1),(34519,1),(199679,1),(83717,1)],3,1000,42047045013032037035002039044042010029034032⟩ [c1444,c1645,c2428,c2491,c2580,c2597] (by decide +kernel)
def c2599:=mk ⟨72057594037927933,108,[(181,1),(313,1),(431,1),(9923,1),(297397,1)],2,0,47030031040049015033041051016042051017026035⟩ [] (by decide +kernel)
def c2600:=mk ⟨72057594037927934,109,[(2,1),(23,1),(31,1),(89,1),(881,1),(3191,1),(201961,1)],3,1000,52033040043021043046024052030034045011043047025053031035046012034037049015044022025037001050054031038041053019041044022051028032043010042045023051029033044010054032036047014042053020024035⟩ [c0,c2,c7,c12,c103,c116,c155,c174,c193,c227,c241,c269,c309,c337,c664,c728,c743,c770,c834,c848,c904,c907,c962,c1032,c1130,c1258,c1336,c1389,c1419,c1466,c1513,c1520,c1553,c1571,c1627,c1644,c1681,c1687,c1747,c1755,c1828,c1870,c1879,c1915,c1928,c1936,c1940,c2404,c2470,c2482,c2507,c2590,c2599] (by decide +kernel)
def c2601:=mk ⟨72057594037927935,110,[(3,1),(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,50050037053040040026054041041027044030031016054042043029045031032017046033033019036022022054007046046032049035035021050036037022039025026011051038038025041027028013042029029014032017017051002047047034050037037023051038038024041027028013052039040026042028029014043030030016033019019052004043043029046032032018047033034019036022023008048035035022038024025010039026026011029014014048⟩ [c1,c11,c16,c24,c36,c54,c61,c74,c82,c88,c89,c138,c163,c173,c183,c184,c209,c219,c243,c254,c256,c258,c294,c307,c314,c329,c342,c354,c388,c392,c402,c407,c410,c450,c452,c470,c471,c487,c494,c518,c542,c565,c572,c583,c632,c649,c668,c671,c699,c701,c722,c725,c747,c749,c762,c778,c826,c851,c864,c895,c920,c941,c943,c957,c959,c976,c980,c1035,c1037,c1040,c1066,c1070,c1125,c1146,c1150,c1161,c1169,c1193,c1249,c1254,c1256,c1284,c1345,c1355,c1365,c1383,c1385,c1408,c1442,c1469,c1569,c1591,c1594,c1613,c1643,c1657,c1675,c1699,c1735,c1752,c1771,c1812,c1824,c1827,c1839,c1855,c1862,c1866,c1896,c1904,c1913,c1931,c1939,c1942,c1944,c2072,c2095,c2119,c2144,c2153,c2155,c2170,c2182,c2207,c2218,c2237,c2243,c2256,c2258,c2266,c2274,c2314,c2324,c2326,c2333,c2343,c2349,c2357,c2365,c2379,c2393,c2413,c2418,c2425,c2434,c2446,c2447,c2478,c2487,c2510,c2529,c2536,c2568,c2583,c2599,c2600] (by decide +kernel)
def c2602:=mk ⟨72057594037927936,111,[(2,56)],5,3002001000,55053051049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2558,c2573,c2591,c2599,c2600,c2601] (by decide +kernel)
def c2603:=mk ⟨96076792050570578,108,[(2,1),(13,1),(3695261232714253,1)],2,0,9001007⟩ [c2595] (by decide +kernel)
def c2604:=mk ⟨96076792050570579,109,[(3,1),(47,1),(681395688301919,1)],3,1000,14002011⟩ [c2587,c2603] (by decide +kernel)
def c2605:=mk ⟨96076792050570580,110,[(2,2),(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,50050037053040040027054041041028044030031017042043029045032032018046033033020036022023008046046032049035035022050036037023039026026012051038038025041027028014042029029015032018018051003048048035051038038025052039039026042029029015053040041027043030030016044031031018034021021053006044044031047033034020048034035021037024025010049036036023039026026012040027027013030016016049001046046033049036036023050037037024040027027013052038039025041028028014043029029016032019019051004055042042029045031032018046032033019035022023054008047034034021037024024010038025025011028014014047⟩ [c1,c5,c16,c18,c24,c36,c38,c49,c63,c66,c74,c77,c82,c88,c115,c122,c134,c138,c140,c184,c185,c209,c219,c220,c221,c243,c254,c256,c261,c280,c294,c295,c297,c307,c329,c346,c352,c353,c357,c380,c388,c390,c393,c402,c405,c428,c442,c450,c453,c454,c471,c487,c500,c506,c518,c521,c523,c542,c551,c571,c588,c603,c614,c628,c633,c646,c662,c671,c687,c699,c709,c722,c730,c762,c766,c778,c784,c789,c812,c826,c829,c851,c861,c893,c917,c928,c959,c960,c963,c976,c978,c989,c1020,c1035,c1037,c1042,c1066,c1075,c1110,c1112,c1125,c1128,c1131,c1146,c1161,c1166,c1167,c1189,c1200,c1233,c1249,c1252,c1257,c1287,c1322,c1325,c1328,c1346,c1355,c1385,c1392,c1395,c1408,c1420,c1442,c1453,c1488,c1532,c1533,c1545,c1567,c1591,c1617,c1653,c1657,c1662,c1675,c1677,c1699,c1721,c1735,c1752,c1769,c1785,c1797,c1805,c1814,c1824,c1825,c1842,c1856,c1862,c1868,c1878,c1889,c1890,c1896,c1904,c1911,c1927,c1932,c1937,c1944,c1946,c2095,c2153,c2266,c2291,c2334,c2349,c2357,c2361,c2390,c2399,c2418,c2423,c2436,c2443,c2460,c2465,c2478,c2485,c2500,c2515,c2519,c2536,c2543,c2560,c2575,c2583,c2596,c2603,c2604] (by decide +kernel)
def c2606:=mk ⟨96076792050570581,111,[(59,1),(233,1),(1103,1),(2089,1),(3033169,1)],5,3002001000,48050029053033035054013037038017043022023043⟩ [c6,c41,c132,c201,c445,c706,c809,c948,c1074,c1379,c1437,c1730,c1809,c1925,c1935,c1956,c2484,c2603,c2604,c2605] (by decide +kernel)
def c2607:=mk ⟨115292150460684697,109,[(2663,1),(43294085790719,1)],2,0,22⟩ [] (by decide +kernel)
def c2608:=mk ⟨144115188075855868,109,[(2,2),(23,1),(31,1),(89,1),(881,1),(3191,1),(201961,1)],2,0,52033040043021043046024052030034045012043047025053031035046013034037049016044022025037003050031038041053019041044022051028032043010042045023051029033044011032036047014042053020024035001048052030036039051018039042020049027030042008040043021049027031042009052030034045012040051018022033⟩ [] (by decide +kernel)
def c2609:=mk ⟨144115188075855869,110,[(1009,1),(1524287,1),(93702643,1)],3,1000,19039051⟩ [c2608] (by decide +kernel)
def c2610:=mk ⟨144115188075855870,111,[(2,1),(3,1),(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],4,2001000,51051038054041041028055042042029045031032018043044030046033033019047034034021037024024009047047033050036036023051037038024040027027013052039039026042029029015043030030016033019019052004048048035051038038025052039039026042028029015053040041027043030030016044031031018034021021053006044044030047033033020048034035021037024024010049036036023039026026012040027027013030016016049001049049036052039039026053040040027043030030016054041042028044031031017045032032019035022022054007045045032048034035021049035036022038025026011050037037024040027027013041028028014031017017050002046046033049036036023050037037024040027027013051038039025041028028014042029029016032019019051004055042042029045031032018046032033019035022023054008047034034021037024024010038025025011028014014047⟩ [c1,c5,c11,c16,c24,c30,c36,c38,c49,c54,c61,c63,c74,c82,c88,c89,c92,c110,c122,c134,c138,c140,c142,c163,c173,c183,c184,c209,c219,c220,c236,c243,c249,c254,c256,c258,c260,c261,c280,c294,c295,c307,c314,c329,c342,c346,c352,c353,c354,c356,c388,c390,c392,c402,c405,c407,c410,c415,c428,c438,c450,c452,c455,c470,c471,c487,c494,c500,c512,c518,c521,c525,c527,c542,c571,c572,c574,c583,c586,c588,c603,c606,c632,c646,c649,c662,c668,c671,c688,c699,c701,c704,c722,c725,c755,c762,c768,c778,c788,c789,c826,c829,c832,c851,c860,c861,c864,c893,c895,c917,c920,c957,c959,c960,c976,c978,c980,c990,c1035,c1037,c1040,c1046,c1066,c1070,c1075,c1078,c1109,c1110,c1125,c1128,c1132,c1146,c1161,c1166,c1167,c1169,c1170,c1189,c1193,c1195,c1249,c1252,c1254,c1256,c1284,c1287,c1296,c1322,c1329,c1345,c1348,c1355,c1365,c1383,c1385,c1392,c1396,c1397,c1408,c1415,c1442,c1469,c1474,c1488,c1491,c1527,c1532,c1545,c1567,c1569,c1591,c1594,c1599,c1613,c1643,c1657,c1675,c1680,c1699,c1721,c1724,c1735,c1736,c1752,c1759,c1769,c1771,c1785,c1797,c1812,c1814,c1824,c1825,c1827,c1839,c1845,c1855,c1862,c1866,c1877,c1889,c1891,c1896,c1899,c1906,c1911,c1913,c1914,c1931,c1932,c1938,c1939,c1944,c1945,c2095,c2155,c2291,c2349,c2357,c2362,c2390,c2399,c2413,c2418,c2423,c2425,c2456,c2460,c2466,c2478,c2485,c2487,c2488,c2515,c2520,c2529,c2536,c2538,c2554,c2560,c2568,c2583,c2585,c2596,c2601,c2608,c2609] (by decide +kernel)
def c2611:=mk ⟨144115188075855871,112,[(7,1),(32377,1),(524287,1),(1212847,1)],5,3002001000,36044046005031039041⟩ [c581,c934,c1100,c1247,c1472,c1622,c2578,c2608,c2609,c2610] (by decide +kernel)
def c2612:=mk ⟨144115188075855872,113,[(2,57)],6,4004003002001000,55053051049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2558,c2573,c2591,c2602,c2608,c2609,c2610,c2611] (by decide +kernel)
def c2613:=mk ⟨192153584101141160,110,[(2,3),(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,50050037053040040027054041041028044031031017042043029045032032019046033033020036023023010046046032049035035022050036037023039026026013051038038025041028028014042029029016032018019051005048048035051038038025052039039026042029029016053040041027043030030017044031031018034021021053008044044031047033034020048034035022037024025011049036036023039026026013040027027014030016017049003046046033049036036023050037037024040027027014052038039025041028028015043029029016032019019051006042042029045031032019046032033020035022023009047034034021037024024011038025025012028014015047001044044031047034034021048035035022038025025012050037037023040026026013041027028014030017017049004053040040027043029030017044031031018034020021053007045032032019035022022009036023023010026013013045⟩ [c2596,c2605] (by decide +kernel)
def c2614:=mk ⟨192153584101141161,111,[(3,2),(37,1),(34519,1),(199679,1),(83717,1)],3,1000,45050048016035040038005042047045013032037035002039044042010029034032⟩ [c1444,c1645,c1799,c2428,c2491,c2541,c2580,c2598,c2613] (by decide +kernel)
def c2615:=mk ⟨192153584101141162,112,[(2,1),(59,1),(233,1),(1103,1),(2089,1),(3033169,1)],4,2001000,49051030055034036055014038039018044023024044001047049028053032034054013036037016042021022042⟩ [c6,c19,c41,c68,c132,c201,c214,c275,c445,c567,c706,c809,c815,c942,c948,c1074,c1089,c1199,c1379,c1437,c1517,c1565,c1730,c1809,c1810,c1875,c1925,c1935,c1943,c1948,c2484,c2606,c2613,c2614] (by decide +kernel)
def c2616:=mk ⟨288230376151711740,111,[(2,2),(3,1),(5,1),(17,1),(29,1),(43,1),(113,1),(127,1),(15790321,1)],2,0,51051038054041041028042042029045032032018043044030046033033020047034034021037024024011047047033050036036023051037038024040027027014052039039026042029029015043030030017033019020052006048048035051038038025052039039026042029029015053040041027043030030017044031031018034021021053008044044030047033033020048034035021037024024011049036036023039026026012040027027014030016017049003049049036052039039026053040040027043030030017054041042028044031031018045032032019035022022054009045045032048034035021049035036023038025026012050037037024040027027014041028028015031017018050004046046033049036036023050037037024040027027014051038039025041028028015042029029016032019019051006042042029045031032018046032033020035022023009047034034021037024024011038025025012028014015047001047047034050037037024051038038025041028028015053039040026042029029016044030030017033020020052007043043030046032033020047033034021036023024010048035035022038025025012039026026013029015016048002044044031047034034021048035035022038025025012050036037023039026026013041027027014030017017049004053040040027043029030017044030031018033020021053007045032032019035022022054009036023023010026012013045⟩ [c2596,c2605,c2610] (by decide +kernel)
def c2617:=mk ⟨288230376151711741,112,[(11,1),(26202761468337431,1)],3,1000,7⟩ [c2616] (by decide +kernel)
def c2618:=mk ⟨288230376151711742,113,[(2,1),(7,1),(32377,1),(524287,1),(1212847,1)],4,2001000,37045047007032040042001035043045005030038040⟩ [c581,c703,c934,c1060,c1100,c1218,c1247,c1388,c1472,c1601,c1622,c1744,c2578,c2593,c2611,c2616,c2617] (by decide +kernel)
def c2619:=mk ⟨288230376151711743,114,[(3,1),(59,1),(233,1),(1103,1),(2089,1),(3033169,1)],5,3002001000,51053032056036038016040041020046025026046002048050029054033035054013057037038017043022023043⟩ [c6,c31,c41,c100,c132,c201,c245,c331,c445,c625,c706,c809,c900,c948,c1019,c1074,c1156,c1295,c1379,c1437,c1588,c1639,c1730,c1809,c1853,c1902,c1925,c1935,c1950,c1953,c1956,c2484,c2537,c2606,c2616,c2617,c2618] (by decide +kernel)
def c2620:=mk ⟨288230376151711744,115,[(2,58)],6,4004003002001000,57055053051049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2558,c2573,c2591,c2602,c2612,c2616,c2617,c2618,c2619] (by decide +kernel)
def c2621:=mk ⟨576460752303423484,113,[(2,2),(7,1),(32377,1),(524287,1),(1212847,1)],2,0,37045047009032040042003035043045007030038040001033041043005028036038⟩ [c2611,c2618] (by decide +kernel)
def c2622:=mk ⟨576460752303423485,114,[(5,1),(2663,1),(43294085790719,1)],3,1000,27004022⟩ [c2607,c2621] (by decide +kernel)
def c2623:=mk ⟨576460752303423486,115,[(2,1),(3,1),(59,1),(233,1),(1103,1),(2089,1),(3033169,1)],4,2001000,52054033037039017041042021047026027047004049051030055034036055014038039018044023024044001050052031056035037057016039040019045024025045002047049028053032034054013057036037057016042021022042⟩ [c6,c19,c31,c41,c58,c68,c100,c132,c152,c201,c214,c245,c275,c331,c348,c432,c445,c567,c625,c706,c748,c809,c815,c900,c942,c948,c1019,c1026,c1074,c1089,c1151,c1156,c1199,c1295,c1310,c1379,c1426,c1437,c1517,c1565,c1588,c1639,c1711,c1730,c1758,c1809,c1810,c1853,c1875,c1902,c1905,c1925,c1934,c1935,c1943,c1948,c1950,c1953,c1955,c1956,c2484,c2537,c2606,c2615,c2619,c2621,c2622] (by decide +kernel)
def c2624:=mk ⟨576460752303423487,116,[(179951,1),(3203431780337,1)],5,3002001000,36⟩ [c890,c2621,c2622,c2623] (by decide +kernel)
def c2625:=mk ⟨576460752303423488,117,[(2,59)],6,4004003002001000,57055053051049047045043041039037035033031029027025023021019017015013011009007005003001⟩ [c1101,c1219,c1359,c1489,c1620,c1741,c1818,c1882,c1922,c1941,c1954,c1959,c1966,c1971,c1979,c1986,c1993,c1995,c2007,c2021,c2043,c2064,c2087,c2122,c2161,c2200,c2249,c2297,c2341,c2378,c2422,c2464,c2504,c2533,c2558,c2573,c2591,c2602,c2612,c2620,c2621,c2622,c2623,c2624] (by decide +kernel)

theorem all_range : ∀ n, 46 ≤ n → n ≤ 59 → ∀ k < 2*n, ¬ Reachable (2^n) k := by
  intro n hn hn' k hk hr
  interval_cases n
  · have h : ¬ Reachable 70368744177664 91 := c2297.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 140737488355328 93 := c2341.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 281474976710656 95 := c2378.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 562949953421312 97 := c2422.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 1125899906842624 99 := c2464.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 2251799813685248 101 := c2504.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 4503599627370496 103 := c2533.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 9007199254740992 105 := c2558.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 18014398509481984 107 := c2573.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 36028797018963968 109 := c2591.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 72057594037927936 111 := c2602.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 144115188075855872 113 := c2612.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 288230376151711744 115 := c2620.valid
    exact h (hr.le (by omega))
  · have h : ¬ Reachable 576460752303423488 117 := c2625.valid
    exact h (hr.le (by omega))

end PowerTwoRange46to59

open PowerTwoRange46to59 Mathoverflow75792

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn' k hk
  exact all_range n hn hn' k hk
