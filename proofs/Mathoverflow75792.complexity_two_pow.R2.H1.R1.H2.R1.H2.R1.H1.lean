import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1
-- Credit: @yaosio; checker framework adapted with attribution from @pankajarm
-- proof of n=20..44, building on @zxcipo753 / PR #282398.
-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H1

/-!
The Selfridge bound is discretely convex. For a number of complexity at most 89,
removing each factor of three saves three units in the bound for its cofactor.
-/

namespace PowerTwo45Certificate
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
private lemma slopeE (k : ℕ) (h : k ≤ 87) :
    E (k+1) + E (k+1) ≤ E k + E (k+2) := by
  have aux : ∀ j : Fin 88, E (j.val+1) + E (j.val+1) ≤ E j.val + E (j.val+2) := by
    decide
  exact aux ⟨k, by omega⟩

private lemma pushE (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 88) :
    E (a+1) + E b ≤ E a + E (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b h ih =>
    have hs := slopeE b (by omega)
    specialize ih (by omega)
    change E (a+1) + E (b+1) ≤ E a + E (b+2)
    omega

private lemma sumE (c a b : ℕ) (ha : c ≤ a) (hb : a ≤ b) (h : a + b ≤ 89) :
    E a + E b ≤ E c + E (a+b-c) := by
  induction a, ha using Nat.le_induction generalizing b with
  | base => rw [Nat.add_sub_cancel_left]
  | succ a hca ih =>
    have hx := pushE a b (by omega) (by omega)
    have hy := ih (b+1) (by omega) (by omega)
    rw [show a.succ + b - c = a + (b+1) - c by omega]
    exact hx.trans hy

private lemma pairE (c a b : ℕ) (ha : c ≤ a) (hb : c ≤ b) (h : a+b ≤ 89) :
    E a + E b ≤ E c + E (a+b-c) := by
  rcases le_total a b with hle|hle
  · exact sumE c a b ha hle h
  · rw [add_comm (E a), add_comm a]
    exact sumE c b a hb hle (by omega)

lemma fourSum (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h : a+b ≤ 89) :
    E a + E b ≤ 4 + E (a+b-4) :=
  pairE 4 a b ha hb h

set_option maxHeartbeats 3000000 in
private lemma multG : ∀ a b : Fin 90, a.val + b.val ≤ 89 →
    G a.val * G b.val ≤ G (a.val + b.val) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma sumG : ∀ k : Fin 90, ∀ t : Fin 30,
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

private lemma addG {k t u : ℕ} (hk : k ≤ 89) (hs : 3^t*u ≤ 1 + E (k-1)) (hu : ¬ 3 ∣ u) :
    3*t ≤ k ∧ u ≤ G (k-3*t) := by
  have ht : 3^t ≤ 1 + E (k-1) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hs
  have h30 : t < 30 := by
    have hmax : ∀ i : Fin 90, 1 + E (i.val-1) < 3^30 := by decide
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

lemma gBound {m k t u : ℕ} (hr : Reachable m k) (hk : k ≤ 89)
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

theorem p2 : Nat.Prime 2 := Nat.prime_two

set_option maxHeartbeats 4000000 in
theorem p3 : Nat.Prime 3 :=
  trialPrime 3 0 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5 : Nat.Prime 5 :=
  trialPrime 5 0 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7 : Nat.Prime 7 :=
  trialPrime 7 0 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11 : Nat.Prime 11 :=
  trialPrime 11 1 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13 : Nat.Prime 13 :=
  trialPrime 13 1 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p17 : Nat.Prime 17 :=
  trialPrime 17 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19 : Nat.Prime 19 :=
  trialPrime 19 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p23 : Nat.Prime 23 :=
  trialPrime 23 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p31 : Nat.Prime 31 :=
  trialPrime 31 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p37 : Nat.Prime 37 :=
  trialPrime 37 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p41 : Nat.Prime 41 :=
  trialPrime 41 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p43 : Nat.Prime 43 :=
  trialPrime 43 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p71 : Nat.Prime 71 :=
  trialPrime 71 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p73 : Nat.Prime 73 :=
  trialPrime 73 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p79 : Nat.Prime 79 :=
  trialPrime 79 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p89 : Nat.Prime 89 :=
  trialPrime 89 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p109 : Nat.Prime 109 :=
  trialPrime 109 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p127 : Nat.Prime 127 :=
  trialPrime 127 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p151 : Nat.Prime 151 :=
  trialPrime 151 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p223 : Nat.Prime 223 :=
  trialPrime 223 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p257 : Nat.Prime 257 :=
  trialPrime 257 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p331 : Nat.Prime 331 :=
  trialPrime 331 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p337 : Nat.Prime 337 :=
  trialPrime 337 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p397 : Nat.Prime 397 :=
  trialPrime 397 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p431 : Nat.Prime 431 :=
  trialPrime 431 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p467 : Nat.Prime 467 :=
  trialPrime 467 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p631 : Nat.Prime 631 :=
  trialPrime 631 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p683 : Nat.Prime 683 :=
  trialPrime 683 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2113 : Nat.Prime 2113 :=
  trialPrime 2113 6 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5419 : Nat.Prime 5419 :=
  trialPrime 5419 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8191 : Nat.Prime 8191 :=
  trialPrime 8191 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9719 : Nat.Prime 9719 :=
  trialPrime 9719 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13367 : Nat.Prime 13367 :=
  trialPrime 13367 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p23311 : Nat.Prime 23311 :=
  trialPrime 23311 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p43691 : Nat.Prime 43691 :=
  trialPrime 43691 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p61681 : Nat.Prime 61681 :=
  trialPrime 61681 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p65537 : Nat.Prime 65537 :=
  trialPrime 65537 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p121369 : Nat.Prime 121369 :=
  trialPrime 121369 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p122921 : Nat.Prime 122921 :=
  trialPrime 122921 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p131071 : Nat.Prime 131071 :=
  trialPrime 131071 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p174763 : Nat.Prime 174763 :=
  trialPrime 174763 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p524287 : Nat.Prime 524287 :=
  trialPrime 524287 10 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p599479 : Nat.Prime 599479 :=
  trialPrime 599479 10 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2099863 : Nat.Prime 2099863 :=
  trialPrime 2099863 11 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p164511353 : Nat.Prime 164511353 :=
  trialPrime 164511353 14 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p174401083 : Nat.Prime 174401083 :=
  trialPrime 174401083 14 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p616318177 : Nat.Prime 616318177 :=
  trialPrime 616318177 15 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2147483647 : Nat.Prime 2147483647 :=
  trialPrime 2147483647 16 (by decide) (by decide) (by decide +kernel)
/-
A finite certificate for the remaining near-extremal values.
A row (m,k) rules out an expression for m with k or fewer ones. The certificate
is checked by strong induction on m, so rows may point to each other only at
strictly smaller arguments. Trial division is unnecessary: a factored product
covers all possible last multiplications, and the additive estimate leaves
only summands of cost one, two, or three.
-/

def v (m : ℕ) : ℕ :=
  if m % 3 != 0 then 0 else if m % 9 != 0 then 1 else
  if m % 27 != 0 then 2 else if m % 81 != 0 then 3 else
  if m % 243 != 0 then 4 else 5

def cheap (m k : ℕ) : Bool :=
  decide (E k < m) ||
  let t := v m
  let u := m / 3^t
  (u % 3 != 0 && m == 3^t * u && (decide (k < 3*t) || decide (G (k-3*t) < u)))

lemma cheap_sound {m k : ℕ} (hk : k ≤ 89) (hc : cheap m k = true) : ¬ Reachable m k := by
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
  code : ℕ

def blocked (L : List Row) (m k : ℕ) : Bool :=
  cheap m k || L.any (fun r => r.m == m && decide (k ≤ r.k))

def Below (L : List Row) (M : ℕ) : Prop :=
  ∀ r ∈ L, r.m < M → ¬ Reachable r.m r.k

lemma blocked_sound {L : List Row} {M m k n : ℕ} (ih : Below L M)
    (hm : m < M) (hk : k ≤ 89) (hc : blocked L m k = true)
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

/-- Base-100 digits give a proposed threshold for the smaller factor.
Each is checked on both sides of the split. -/
def splits (L : List Row) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    let y := m / x
    if 1 < x ∧ x ≤ y then
      let a := z % 100
      decide (a < k) && blocked L x a && blocked L y (k-a-1) &&
        splits L m k xs (z / 100)
    else splits L m k xs z

lemma splits_sound {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 89) (xs : List ℕ) (z : ℕ) (hs : splits L m k xs z = true)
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


lemma smallSummand {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 89) (h1 : blocked L (m-1) (k-1) = true)
    (h2 : blocked L (m-2) (k-2) = true) (h3 : blocked L (m-3) (k-3) = true)
    {x y a b : ℕ} (hy : y < m) (hxy : x + y = m) (h : a ≤ 3)
    (hr : Reachable x a) (hr' : Reachable y b) : k < a+b := by
  have ha := reachable_pos_snd hr
  have hx : x ≤ E a := reachable_le_E hr
  have hxa : x ≤ a := by interval_cases a <;> norm_num [E] at hx ⊢ <;> omega
  have hxy' : blocked L y (k-x) = true := by
    have : 1 ≤ x := by omega
    have : x ≤ 3 := by omega
    rw [show y = m - x by omega]
    interval_cases x <;> assumption
  have : k - x < b := blocked_sound ih hy (by omega) hxy' hr'
  omega

def checkRow (primes : List ℕ) (L : List Row) (r : Row) : Bool :=
  decide (2 ≤ r.m) && decide (r.k ≤ 89) &&
  decide (4 + E (r.k - 4) < r.m) &&
  r.fs.all (fun f => primes.contains f.1) &&
  (r.m == value r.fs) &&
  blocked L (r.m-1) (r.k-1) && blocked L (r.m-2) (r.k-2) && blocked L (r.m-3) (r.k-3) &&
  splits L r.m r.k (divs r.fs) r.code

lemma row_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : List Row} (r : Row) (ih : Below L r.m)
    (hc : checkRow primes L r = true) : ¬ Reachable r.m r.k := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm,hk⟩,h4⟩,hf⟩,he⟩,h1⟩,h2⟩,h3⟩,hs⟩ := hc
  have hpr : ∀ f ∈ r.fs, Nat.Prime f.1 :=
    fun f h => hp _ (List.contains_iff_mem.mp (List.all_eq_true.mp hf f h))
  intro hr
  obtain ⟨x,hx,y,hy,a,ha,b,hb,hab,hrx,hry,h⟩ :=
    (reachable_iff_of_two_le _ _ hm).mp hr
  rcases h with hadd | hmul
  · by_cases a3 : a ≤ 3
    · exact (ne_of_lt (smallSummand ih hk h1 h2 h3 hy hadd a3 hrx hry)) hab.symm
    by_cases b3 : b ≤ 3
    · have := smallSummand ih hk h1 h2 h3 hx ((Nat.add_comm _ _).trans hadd) b3 hry hrx
      omega
    have hsum := fourSum a b (by omega) (by omega) (by omega)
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

lemma rows_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : List Row} (hc : L.all (checkRow primes L) = true) (M : ℕ) :
    Below L M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro r h hr
    exact row_sound hp r (ih _ hr) (List.all_eq_true.mp hc r h)


def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 71, 73, 79, 89, 109, 127, 151, 223, 257, 331, 337, 397, 431, 467, 631, 683, 2113, 5419, 8191, 9719, 13367, 23311, 43691, 61681, 65537, 121369, 122921, 131071, 174763, 524287, 599479, 2099863, 164511353, 174401083, 616318177, 2147483647]

lemma primes_sound : ∀ p ∈ ps, Nat.Prime p := by
  intro p hp
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p5
  · exact p7
  · exact p11
  · exact p13
  · exact p17
  · exact p19
  · exact p23
  · exact p31
  · exact p37
  · exact p41
  · exact p43
  · exact p71
  · exact p73
  · exact p79
  · exact p89
  · exact p109
  · exact p127
  · exact p151
  · exact p223
  · exact p257
  · exact p331
  · exact p337
  · exact p397
  · exact p431
  · exact p467
  · exact p631
  · exact p683
  · exact p2113
  · exact p5419
  · exact p8191
  · exact p9719
  · exact p13367
  · exact p23311
  · exact p43691
  · exact p61681
  · exact p65537
  · exact p121369
  · exact p122921
  · exact p131071
  · exact p174763
  · exact p524287
  · exact p599479
  · exact p2099863
  · exact p164511353
  · exact p174401083
  · exact p616318177
  · exact p2147483647

def table : List Row := [
  ⟨524288,37,[(2, 19)],171513110907050301⟩,
  ⟨1048576,39,[(2, 20)],19171513110907050301⟩,
  ⟨2097152,41,[(2, 21)],19171513110907050301⟩,
  ⟨4194304,43,[(2, 22)],2119171513110907050301⟩,
  ⟨8388608,45,[(2, 23)],2119171513110907050301⟩,
  ⟨16777216,47,[(2, 24)],232119171513110907050301⟩,
  ⟨33554432,49,[(2, 25)],232119171513110907050301⟩,
  ⟨67108864,51,[(2, 26)],25232119171513110907050301⟩,
  ⟨134217728,53,[(2, 27)],25232119171513110907050301⟩,
  ⟨268435456,55,[(2, 28)],2725232119171513110907050301⟩,
  ⟨536870912,57,[(2, 29)],2725232119171513110907050301⟩,
  ⟨1073741824,59,[(2, 30)],292725232119171513110907050301⟩,
  ⟨2147483648,61,[(2, 31)],292725232119171513110907050301⟩,
  ⟨4294967296,63,[(2, 32)],31292725232119171513110907050301⟩,
  ⟨8589934592,65,[(2, 33)],31292725232119171513110907050301⟩,
  ⟨17179869184,67,[(2, 34)],3331292725232119171513110907050301⟩,
  ⟨34359738368,69,[(2, 35)],3331292725232119171513110907050301⟩,
  ⟨68719476736,71,[(2, 36)],353331292725232119171513110907050301⟩,
  ⟨9972894583,64,[(43, 1), (127, 1), (337, 1), (5419, 1)],23261029131523⟩,
  ⟨137438953472,73,[(2, 37)],353331292725232119171513110907050301⟩,
  ⟨31,10,[(31, 1)],0⟩,
  ⟨363595115,55,[(5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],19212324112224251225141617042426151618190718192107212209241112⟩,
  ⟨509033161,56,[(7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],20222425122325261326151718052526151718190717192008212210241113⟩,
  ⟨274877906944,75,[(2, 38)],37353331292725232119171513110907050301⟩,
  ⟨279241048324,73,[(2, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3235192224320927291332161927033033172022300725273512301517250128311534182128052325331028131523⟩,
  ⟨488671834567,76,[(7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3522252735113032163519223005242735113037141724⟩,
  ⟨549755813888,77,[(2, 39)],37353331292725232119171513110907050301⟩,
  ⟨127,14,[(127, 1)],0⟩,
  ⟨2107,22,[(7, 2), (43, 1)],510⟩,
  ⟨6223,25,[(7, 2), (127, 1)],1105⟩,
  ⟨37933,30,[(7, 1), (5419, 1)],5⟩,
  ⟨38227,30,[(7, 1), (43, 1), (127, 1)],51013⟩,
  ⟨1090785345,58,[(3, 1), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],222426271425272815171920072718192122102122241024251227141502192123241122242512252714161704242627151618190718192107212209241112⟩,
  ⟨1527099483,59,[(3, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],232527281526281618202108281820212210202223112425132714160220222425122325261326281517180525262815281718190717192008212210241113⟩,
  ⟨29918683749,67,[(3, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],262913321618260223261029131523⟩,
  ⟨69810262081,70,[(7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],293216192129052426341029131624⟩,
  ⟨1099511627776,79,[(2, 40)],3937353331292725232119171513110907050301⟩,
  ⟨233017,35,[(43, 1), (5419, 1)],10⟩,
  ⟨91625968981,71,[(174763, 1), (524287, 1)],34⟩,
  ⟨366503875925,75,[(5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3334243626261637272717291920092930193121221132222313241415350435242515271717072818180820101131⟩,
  ⟨837723144972,76,[(2, 2), (3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3522252735123032163519223006323519222432092729133216192703333620232533102830153318202804303317362022300725273512301517250131341837212431082628361331161826022831153418212805232533102836131523⟩,
  ⟨977343669134,77,[(2, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3623262836133133173620233107252836123115182501343721242634112931163419212905232634102937131623⟩,
  ⟨1466015503701,79,[(3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3825283038143335193822253308273038143317202702353822252735113032163519223005242735113037141724⟩,
  ⟨2199023255552,81,[(2, 41)],3937353331292725232119171513110907050301⟩,
  ⟨23,10,[(23, 1)],0⟩,
  ⟨115,14,[(5, 1), (23, 1)],4⟩,
  ⟨381,17,[(3, 1), (127, 1)],2⟩,
  ⟨445,18,[(5, 1), (89, 1)],4⟩,
  ⟨683,19,[(683, 1)],0⟩,
  ⟨1985,22,[(5, 1), (397, 1)],4⟩,
  ⟨2047,22,[(23, 1), (89, 1)],8⟩,
  ⟨2113,22,[(2113, 1)],0⟩,
  ⟨6321,25,[(3, 1), (7, 2), (43, 1)],802100510⟩,
  ⟨8525,26,[(5, 2), (11, 1), (31, 1)],811040609⟩,
  ⟨15709,28,[(23, 1), (683, 1)],9⟩,
  ⟨18669,28,[(3, 1), (7, 2), (127, 1)],802110513⟩,
  ⟨19561,28,[(31, 1), (631, 1)],9⟩,
  ⟨35333,30,[(89, 1), (397, 1)],12⟩,
  ⟨38335,30,[(5, 1), (11, 1), (17, 1), (41, 1)],11120414060710⟩,
  ⟨45655,31,[(5, 1), (23, 1), (397, 1)],130409⟩,
  ⟨48599,31,[(23, 1), (2113, 1)],9⟩,
  ⟨78545,32,[(5, 1), (23, 1), (683, 1)],130408⟩,
  ⟨113799,33,[(3, 1), (7, 1), (5419, 1)],80205⟩,
  ⟨114681,33,[(3, 1), (7, 1), (43, 1), (127, 1)],8130216051013⟩,
  ⟨176665,34,[(5, 1), (89, 1), (397, 1)],41216⟩,
  ⟨940285,39,[(5, 1), (89, 1), (2113, 1)],170412⟩,
  ⟨2545165805,61,[(5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],252729301728301820222310302022232412222425132627152916180421222425132425271327281517180525272815291719200718202108222310251213⟩,
  ⟨3272356035,61,[(3, 2), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2527291728182022231021222425132425271327281517180522242627142527281528171920072729181921221021222410242512271415022919212324112224251225271428161704242627152829161819072918192107212209241112⟩,
  ⟨4581298449,62,[(3, 2), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2628301829192123241121232425132325261427281617190523252728152628291629182021082829182021221020222311242513271416023020222425122325261326281529171805252628152829171819072917192008212210241113⟩,
  ⟨6663706835,63,[(5, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],212212241414042717180719091030⟩,
  ⟨73300775185,70,[(5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],28291931212111322222122414150434242514261617072717180819091030⟩,
  ⟨81445305761,70,[(467, 1), (174401083, 1)],16⟩,
  ⟨209430786243,73,[(3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],32351922243208272913321619270229321635192129052426341029131624⟩,
  ⟨1172812402961,78,[(23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],382126273009293034133538171821⟩,
  ⟨2345624805922,79,[(2, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],22272831103031351436181922013738212526290828303312343716381821⟩,
  ⟨4398046511104,83,[(2, 42)],413937353331292725232119171513110907050301⟩,
  ⟨5864062014805,83,[(5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],26313235143435391840222326043840222628311030313413353817401922⟩,
  ⟨174763,34,[(174763, 1)],0⟩,
  ⟨349525,36,[(5, 2), (11, 1), (31, 1), (41, 1)],1508111314041516060910⟩,
  ⟨699051,38,[(3, 1), (43, 1), (5419, 1)],130210⟩,
  ⟨1355755,40,[(5, 1), (397, 1), (683, 1)],41618⟩,
  ⟨1398101,40,[(23, 1), (89, 1), (683, 1)],81218⟩,
  ⟨1443179,40,[(683, 1), (2113, 1)],18⟩,
  ⟨119304647,52,[(7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],211214192105162022062325091315⟩,
  ⟨7635497415,64,[(3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],28302031212325261323252627152527281629301819210724252728162728301630311820210828303118202223102123241125261328151602252729301728303118202223103020222324122224251326271529161804302122242513242527132728153017180525272815293017192007303118202108222310251213⟩,
  ⟨10180663220,64,[(2, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2830203121232526132325262715252728162930181921082425272816272830163018202109283018202223102123241125261328151603262830311829311921232411312123242513242527142728163018190622242527142527281528291618190726282916301820210819212209232411261314012426282916272930173119212209293119212224112224251225271428161704302022242512232526132627152916180524262715282916181906293017192007212209241112⟩,
  ⟨89756051247,70,[(3, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2932161921290526291332161826022326331029131523⟩,
  ⟨183251937962,72,[(2, 1), (174763, 1), (524287, 1)],350133⟩,
  ⟨274877906942,73,[(2, 1), (223, 1), (616318177, 1)],160114⟩,
  ⟨274877906943,74,[(3, 1), (174763, 1), (524287, 1)],23437⟩,
  ⟨549755813886,75,[(2, 1), (3, 1), (174763, 1), (524287, 1)],4350136023336⟩,
  ⟨549755813887,76,[(7, 1), (79, 1), (8191, 1), (121369, 1)],18300537132533⟩,
  ⟨558482096648,75,[(2, 3), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],342124263411293115341821290532351922243209272914321719270330331736202330072527351230151725012831153418212805232633102936131523⟩,
  ⟨733007751850,76,[(2, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3435253727271728281830202110303120322223133323241425151636063625261628181808291919092111123201323323352525153626271628181909282918302021113121221224131434043424241426161636062717180719091030⟩,
  ⟨1099511627774,77,[(2, 1), (7, 1), (79, 1), (8191, 1), (121369, 1)],193107142634011729370536122432⟩,
  ⟨1099511627775,78,[(3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3637273829291930302032222312323322342425143525261627171838073827281830202010312121112313143402333424362626163727271729192009293019312122113222231324141535043524251527171737072818180820101131⟩,
  ⟨2199023255550,79,[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3738283030203131213323241333342335252616362627172818190939282919312121113222221224141535043435253727271738282818302021103031203222231333232414251516360636252616281818380829191909211112320135362638282818293019312122123132213323241434242515271617370737272717291919093020211022121333023233233525251536262716281819093828291830202111312122122413143404342424142616163606271718380719091030⟩,
  ⟨2199023255551,80,[(13367, 1), (164511353, 1)],27⟩,
  ⟨2932031007402,80,[(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3926293139163436202326341028313915341821280436392326283613313317362023310725283612313815182501372427293714323419372224320826293713321619260234372124263411293139163419212905232634102937131623⟩,
  ⟨4398046511102,81,[(2, 1), (13367, 1), (164511353, 1)],280126⟩,
  ⟨4398046511103,82,[(3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2831331736382225283611303317362023300538252830381433351938222533082730381433401720270235382241252735113032401635192230054024273511303714401724⟩,
  ⟨8796093022206,83,[(2, 1), (3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2932341937392326293713313418372124310739262931391634362039232634102831391534182128043639232628361331331736202331072528361231381518250140273032401735372240252735112932401635192229053740242729371432341937222432082629371332401619260234372140242634112931391634192129054023263410293713391623⟩,
  ⟨8796093022207,84,[(431, 1), (9719, 1), (2099863, 1)],182641⟩,
  ⟨8796093022208,85,[(2, 43)],413937353331292725232119171513110907050301⟩,
  ⟨17592186044414,85,[(2, 1), (431, 1), (9719, 1), (2099863, 1)],19270142172540⟩,
  ⟨17592186044415,86,[(3, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],293435381737384221422526290741422529313413333437163841202225024326313235143435391840222326043840222628311030313413353817401922⟩,
  ⟨35184372088830,87,[(2, 1), (3, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],30353639183839432226273009422630323514343538173942212326042732333615353640194123242706394123272932113132351436391841202301293334371636384120422426290740422428303312323336153741204221240242263031341333353817394221232604373942212527300929303312343817391821⟩,
  ⟨69,13,[(3, 1), (23, 1)],2⟩,
  ⟨79,13,[(79, 1)],0⟩,
  ⟨93,13,[(3, 1), (31, 1)],2⟩,
  ⟨151,15,[(151, 1)],0⟩,
  ⟨345,17,[(3, 1), (5, 1), (23, 1)],70204⟩,
  ⟨431,18,[(431, 1)],0⟩,
  ⟨511,18,[(7, 1), (73, 1)],5⟩,
  ⟨631,19,[(631, 1)],0⟩,
  ⟨1143,20,[(3, 2), (127, 1)],502⟩,
  ⟨1335,21,[(3, 1), (5, 1), (89, 1)],70204⟩,
  ⟨2049,22,[(3, 1), (683, 1)],2⟩,
  ⟨5955,25,[(3, 1), (5, 1), (397, 1)],70204⟩,
  ⟨6141,25,[(3, 1), (23, 1), (89, 1)],110208⟩,
  ⟨6339,25,[(3, 1), (2113, 1)],2⟩,
  ⟨11023,27,[(73, 1), (151, 1)],12⟩,
  ⟨15841,28,[(7, 1), (31, 1), (73, 1)],51012⟩,
  ⟨18963,28,[(3, 2), (7, 2), (43, 1)],1105081302100510⟩,
  ⟨23311,29,[(23311, 1)],0⟩,
  ⟨25575,29,[(3, 1), (5, 2), (11, 1), (31, 1)],1107091202081114040609⟩,
  ⟨32767,30,[(7, 1), (31, 1), (151, 1)],50914⟩,
  ⟨46063,31,[(73, 1), (631, 1)],12⟩,
  ⟨47127,31,[(3, 1), (23, 1), (683, 1)],120209⟩,
  ⟨56007,31,[(3, 2), (7, 2), (127, 1)],1105140802110513⟩,
  ⟨77161,32,[(7, 1), (73, 1), (151, 1)],51114⟩,
  ⟨95281,33,[(151, 1), (631, 1)],14⟩,
  ⟨105999,33,[(3, 1), (89, 1), (397, 1)],150212⟩,
  ⟨115005,33,[(3, 1), (5, 1), (11, 1), (17, 1), (41, 1)],141507091013021112140414060710⟩,
  ⟨136927,34,[(7, 1), (31, 1), (631, 1)],150509⟩,
  ⟨136965,34,[(3, 1), (5, 1), (23, 1), (397, 1)],16071202130409⟩,
  ⟨145797,34,[(3, 1), (23, 1), (2113, 1)],120209⟩,
  ⟨163177,34,[(7, 1), (23311, 1)],5⟩,
  ⟨235635,35,[(3, 1), (5, 1), (23, 1), (683, 1)],16071102130408⟩,
  ⟨322441,36,[(7, 1), (73, 1), (631, 1)],170511⟩,
  ⟨341397,36,[(3, 2), (7, 1), (5419, 1)],1105080205⟩,
  ⟨341713,36,[(31, 1), (73, 1), (151, 1)],91113⟩,
  ⟨344043,36,[(3, 2), (7, 1), (43, 1), (127, 1)],1116050813160216051013⟩,
  ⟨524287,37,[(524287, 1)],0⟩,
  ⟨529995,37,[(3, 1), (5, 1), (89, 1), (397, 1)],7150216041216⟩,
  ⟨666967,38,[(7, 1), (151, 1), (631, 1)],51317⟩,
  ⟨1048577,39,[(17, 1), (61681, 1)],7⟩,
  ⟨1427953,40,[(31, 1), (73, 1), (631, 1)],91217⟩,
  ⟨2097151,41,[(7, 2), (127, 1), (337, 1)],1018051316⟩,
  ⟨2099863,41,[(2099863, 1)],0⟩,
  ⟨2820855,42,[(3, 1), (5, 1), (89, 1), (2113, 1)],20071502170412⟩,
  ⟨2953711,42,[(31, 1), (151, 1), (631, 1)],91417⟩,
  ⟨4063295,43,[(5, 1), (23, 1), (89, 1), (397, 1)],13162104091216⟩,
  ⟨4194305,43,[(5, 1), (397, 1), (2113, 1)],210416⟩,
  ⟨4325311,43,[(23, 1), (89, 1), (2113, 1)],210812⟩,
  ⟨357913941,55,[(3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],24151722240819232509261216180221251214192105162022062325091315⟩,
  ⟨1073741823,58,[(3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],2718202527112226121519210524151722240819232509262812161802212527122814192105162022062325091315⟩,
  ⟨1431655765,59,[(5, 1), (17, 1), (257, 1), (65537, 1)],27121904230815⟩,
  ⟨2147483647,60,[(2147483647, 1)],0⟩,
  ⟨4294967295,62,[(3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)],301522072611180227121904230815⟩,
  ⟨5726623061,63,[(131071, 1), (43691, 1)],29⟩,
  ⟨8589934591,64,[(7, 1), (23, 1), (89, 1), (599479, 1)],26141805210912⟩,
  ⟨9817068105,64,[(3, 3), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],28302031212325261324252728162728301630182021082527293017283031182022231030212224251324252713272815301718052224262714252728152830171920072729301819212210212224102425122714150229311921232411222425122527142816170424262715282916181907293018192107212209241112⟩,
  ⟨13743895347,65,[(3, 3), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],29312122242627142426272816262829173031192022082628303118293119212324113121232425132325261427281630171905232527281526282916293118202108282931183120212210202223112425132714160230202224251223252613262815291718052526281528291731181907293017192008212210241113⟩,
  ⟨17179869183,66,[(3, 1), (131071, 1), (43691, 1)],23229⟩,
  ⟨19991120505,66,[(3, 1), (5, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],24251527171707302021102212130231212212241414042717180719091030⟩,
  ⟨22906492245,67,[(3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],3123242628291626282930182830311932212224102728303119303133192123241131212325261324262714282916311819052830323320313321232526133323252627152527281629301832192107242527281627283016303118202108283031183220222310212324112526132815160225272930172830311831332022231030313320222324122224251326271529161804303221222425132425271327281530171805252728152930173219200730311833202108222310251213⟩,
  ⟨30541989660,67,[(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],3123242628291626282930182830311932212224112728303119303133192123241231212325261324262714282916311819062830322031212325261323252627152527281629301832192108242527281627283016303118202109283031183220222310212324112526132815160329312132222426271424262728162728301730311921220925272830172830311831321921221029313219212324112224251226271429161704262830311829313219212324113121232425132425271427281630181906312224252714252728152829163118190726282916303118202108313219212209232411261314012729313219303220222425123222242527142527281528301731192007232527281526282916293018321921082729301831321921220932202223102425122714150224262829162729301731321921220929313219212224112224251225271428161704303120222425122325261326271529161805242627152829163118190629301732192007212209241112⟩,
  ⟨34359738367,68,[(31, 1), (71, 1), (127, 1), (122921, 1)],21231025121332⟩,
  ⟨68719476735,70,[(3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],342627293132192931323321313322242527133031332233342224262714342426282916272930173132193421220831332334242628291626282930182830311932332122241027283031193031331933342123241131333421232526132426271428291631181905283032332031333421232526133323252627152527281629301832192107332425272816272830163031183320210828303118323320222310333421232411252613281516022527293017283031183133202223103031332033222324123422242513262715291618043032332134222425132425271327281530171805252728152930173219200730311833202108222310251213⟩,
  ⟨78536544841,70,[(79, 1), (8191, 1), (121369, 1)],122432⟩,
  ⟨91625968980,70,[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2627293132192931323321313322242527143031332233222426271524262829162729301731321934212209313323342426282916262829301828303119323321222411272830311930313319332123241231332123252613242627142829163118190628303233203133342123252613332325262715252728162930183219210833242527281627283016303118332021092830311832332022231033212324112526132815160332242527293017272930311930313320332224251228303133203133342122242513322224262714252728152930173219200729313334213234222426271434242627281627283017303119332122092527283017283031183132192122102931321933212324112224251226271429161704262830311829313219333421232411313334212324251324252714272816301819063133222425271425272815282916311819072628291630311833202108313219342122092324112613140130323422332325272815252728301728303118313320222310262830311829313219323321222411303233212224251223252613272815301718052729313219303233203422242512323422242527142527281528301731192007332325272815262829162930183219210827293018313219212209323320222310242512271415022426282916272930173132193421220929313219333421222411332224251225271428161704303133203322242512232526132627152916180524262715282916311819062930173219200734212209241112⟩,
  ⟨137438953471,72,[(223, 1), (616318177, 1)],15⟩,
  ⟨162139963543,72,[(73, 1), (151, 1), (631, 1), (23311, 1)],25291231141827⟩,
  ⟨162890611522,72,[(2, 1), (467, 1), (174401083, 1)],180117⟩,
  ⟨219902325555,73,[(3, 1), (5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],313222342424143525251527171807272817291920103020211122121333022829193121211132222212241415340434242514261617072717180819091030⟩,
  ⟨244335917283,73,[(3, 1), (467, 1), (174401083, 1)],190216⟩,
  ⟨366503875924,74,[(2, 2), (174763, 1), (524287, 1)],335013336⟩,
  ⟨481977699847,75,[(7, 1), (31, 1), (151, 1), (631, 1), (23311, 1)],283215361923330523270931141827⟩,
  ⟨488671834566,75,[(2, 1), (3, 1), (467, 1), (174401083, 1)],21041801200217⟩,
  ⟨628292358729,76,[(3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3522252735113032163519223005323519222432082729371332161927022932163519212905242634102937131624⟩,
  ⟨1466015503700,78,[(2, 2), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3637272929193030203222231232332234242515352526162717180838272818302020103121211123131434033435253727271738282918302021113031203222231333232414261516360636262616281818082919200921111232013233233525251536262717281819093828291830202111322122122414143504342424142616173606271718380820091030⟩,
  ⟨1675446289944,78,[(2, 3), (3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],37242729371432341837212432083437212426341129311534182129053538222527351230321735202230063235193822243209272937143217192703333620232633102830153318202804303317362023300725273512301517250131341837212431082629361332161826022831153418212805232633102936131523⟩,
  ⟨1954687338268,79,[(2, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3825283038153335193822253309273038143317202703362326283613313318362123310725283612313915182501343721242734112931163419212905242634102937131624⟩,
  ⟨2513169434916,79,[(2, 2), (3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3825283038153335193822253309353822252735123032163519223006323519382224320927293713321619270336232628361331331836212331073336202325331028303815331820280430331736202230072527351230381517250134372124273411293116341921290531341837212431082628361331161826022831153418212805232533102836131523⟩,
  ⟨3518437208883,81,[(3, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],24293033123233371638202124023839212627300929303413353817391821⟩,
  ⟨5026338869832,81,[(2, 3), (3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2730321735372124273511372427293714323418372124320834372124263411293139153418212905382528303815333520382325330935382225273512303217352022300632351938222432092729371432171927033639232629361331331836212331073336203923263310283038153318202804303317362023300725273512303815172501343721242734112932391635192129053134183721243108262936133239161826022831391534182128053923263310293613391523⟩,
  ⟨5026338869833,82,[(31, 1), (73, 1), (151, 1), (631, 1), (23311, 1)],353922242837102630401232141828⟩,
  ⟨5864062014804,82,[(2, 2), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2831331836382225283612303317362023300638252830381533351938222533092730381433172027033926293139163436213924263410283139153418212804363923262836133133183621233107252836123139151825013740242730371432341937222432082729371332401619270234372140242734112931391634192129054024263410293713391624⟩,
  ⟨7036874417766,82,[(2, 1), (3, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],253031341333343817392122250439222728311030313514363918192201402428293211313336153740192124023738212526290828303312343716381821⟩,
  ⟨11728124029610,84,[(2, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],273233361535364019412324270639412327293211313235143639184120230126303134133335381739212326043739212527300929303312343817391821⟩,
  ⟨17592186044416,87,[(2, 44)],43413937353331292725232119171513110907050301⟩,
  ⟨35184372088831,88,[(7, 1), (31, 1), (73, 1), (151, 1), (631, 1), (23311, 1)],41283034431532361838202434053640224224283810273140123342151929⟩,
  ⟨35184372088832,89,[(2, 45)],43413937353331292725232119171513110907050301⟩]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma table_checked : table.all (checkRow ps table) = true := by
  decide +kernel

lemma covered : table.any (fun r => r.m == 2^45 && decide (89 ≤ r.k)) = true := by
  decide +kernel

end PowerTwo45Certificate

open PowerTwo45Certificate Mathoverflow75792
theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn' he k hk hr
  subst n
  obtain ⟨r,hm,h'⟩ := List.any_eq_true.mp covered
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  have hh : ¬ Reachable r.m r.k := rows_sound primes_sound table_checked (r.m+1) r hm (by omega)
  rw [h'.1] at hh
  exact hh (hr.le (by omega))
#print axioms OMA.solution
