import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3: v_3=5, 5∤b, 7∤b, 11∣b
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/- The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.ThreeHighSingle
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

def pMin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*pMin (q+1) r

theorem pMin_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    pMin p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [pMin,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

def pCeil : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*pCeil (q+1) r

theorem pCeil_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ pCeil p r := by
  induction r generalizing p with
  | zero => simp [pCeil]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_pCeil {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ pCeil p xs.length := by
  induction xs generalizing p with
  | nil => simp [pCeil]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

def pNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * pNum (q+1) r

def pDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * pDen (q+1) r

theorem pDen_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<pDen p r := by
  induction r generalizing p with
  | zero => simp [pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem pCeil_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    pCeil p r = (pNum p r : ℚ) / pDen p r := by
  induction r generalizing p with
  | zero => simp [pCeil,pNum,pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [pCeil,pNum,pDen]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)]; rfl


theorem pMin_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (pMin p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing p with
  | zero =>
    simp only [pMin, mul_one]
    exact hp.trans (advance_ge p 32)
  | succ r ih =>
    simp only [pMin]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private theorem beq_false_iff {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b :=
  ⟨fun h hab => by subst hab; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl a)),
   fun h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))⟩

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Nat.beq (m%n) 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  !(Nat.beq (z % Nat.gcd (2*m) s) 0) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   (Nat.blt 0 a && Nat.blt 0 b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    Nat.ble cap x || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

theorem powers_split {p cap m s : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s)) = true)
    (h2 : powLoop p cap f 29 (m*p) (s*p + s) s = true) :
    powers p cap m s f = true := by
  rw [powers, powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩
def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if Nat.blt (m*(i*u)^(i+1)) (10^21) then (i+1)*u else ceiling m u i

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

def hasSmallFactor (lim y : ℕ) : Bool :=
  smallPrimes.any fun q => Nat.ble q lim && Nat.beq (y % q) 0

def rough (p : ℕ) : Bool :=
  !(Nat.beq (p % 3) 0) && !(Nat.beq (p % 5) 0) && !(Nat.beq (p % 7) 0) &&
  (Nat.ble p 101 ||
    (!(Nat.beq (p % 11) 0) && !(Nat.beq (p % 13) 0) && !(Nat.beq (p % 17) 0) &&
     !(Nat.beq (p % 19) 0) && !(Nat.beq (p % 23) 0) && !(Nat.beq (p % 29) 0) &&
     !(Nat.beq (p % 31) 0) && !(Nat.beq (p % 37) 0) && !(Nat.beq (p % 41) 0) &&
     !(Nat.beq (p % 43) 0) && !(Nat.beq (p % 47) 0) && !(Nat.beq (p % 53) 0) &&
     !(Nat.beq (p % 59) 0) && !(Nat.beq (p % 61) 0) && !(Nat.beq (p % 67) 0) &&
     !(Nat.beq (p % 71) 0) && !(Nat.beq (p % 73) 0) && !(Nat.beq (p % 79) 0) &&
     !(Nat.beq (p % 83) 0) && !(Nat.beq (p % 89) 0) && !(Nat.beq (p % 97) 0) &&
     !(Nat.beq (p % 101) 0)))

def testOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, t => f t && testOdd f k (t + 2)

def testRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let s := if Nat.beq (lo % 2) 1 then lo else lo + 1
  testOdd f ((hi - s + 1) / 2) s

def noSuffix (s lo a b top : ℕ) : Bool :=
  Nat.ble top 4 && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    Nat.blt y (lo*lo) || hasSmallFactor (min (lo-1) 101) y

def step (z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => step z minRem (walk z k (minRem - 1)) q m s


def boot2925 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 71000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 2925 m && (Nat.ble (s+120) (2*m) || Nat.ble (5 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (71000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 71000000000 m s (boot2925 i (t+2)))

def boot7605 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 90000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 7605 m && (Nat.ble (s+192) (2*m) || Nat.ble (8 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (90000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 90000000000 m s (boot7605 i (t+2)))

def boot585 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 90000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 585 m && (Nat.ble (s+192) (2*m) || Nat.ble (8 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (90000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 90000000000 m s (boot585 i (t+2)))

def scanBoot2925_13 (m s : ℕ) : Bool :=
  powers 13 71000000000 m s (boot2925 8 17)

def scanStep585 (t : ℕ) : Bool :=
  !(rough t) || powers t 90000000000 585 1092 (boot585 8 (t+2))

def bootStep2925 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 71000000000 m s (boot2925 i (t+2))

def bootStep7605 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 90000000000 m s (boot7605 i (t+2))

def bootStep585 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 90000000000 m s (boot585 i (t+2))

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem powLoop_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s₀ = s1)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s₀ = true) :
    powLoop p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs; exact powLoop_split h1 h2

theorem or_right_true {a b : Bool} (hb : b = true) : (a || b) = true := by
  simp [hb]

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testOdd] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testOdd]
    rw [testOdd, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2)⟩

theorem testOdd_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 2 * a = s2)
    (h1 : testOdd f a s = true) (h2 : testOdd f b s2 = true) :
    testOdd f c s = true := by
  subst hc; subst hs; exact testOdd_split h1 h2

theorem testOdd_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testOdd f 1 s = true := by
  simp [testOdd, h]

theorem boot2925_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 2925 m && (Nat.ble (s+120) (2*m) || Nat.ble (5 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (71000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep2925 i m s) count start = true) :
    boot2925 (i + 1) b m s = true := by
  have hr : testRange b (min (71000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 71000000000 m s (boot2925 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot2925; rw [hpre, hr]; simp

theorem boot7605_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 7605 m && (Nat.ble (s+192) (2*m) || Nat.ble (8 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (90000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep7605 i m s) count start = true) :
    boot7605 (i + 1) b m s = true := by
  have hr : testRange b (min (90000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 90000000000 m s (boot7605 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot7605; rw [hpre, hr]; simp

theorem boot585_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 585 m && (Nat.ble (s+192) (2*m) || Nat.ble (8 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (90000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep585 i m s) count start = true) :
    boot585 (i + 1) b m s = true := by
  have hr : testRange b (min (90000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 90000000000 m s (boot585 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot585; rw [hpre, hr]; simp

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    (!(Nat.beq (p % q) 0)) = true := by
  simp only [Bool.not_eq_true', beq_false_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨not_mod_zero_of_prime hp (by decide) (by omega),
            not_mod_zero_of_prime hp (by decide) (by omega)⟩,
            not_mod_zero_of_prime hp (by decide) (by omega)⟩, ?_⟩
  by_cases h101 : p ≤ 101
  · exact Or.inl h101
  · right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      not_mod_zero_of_prime hp (by decide) (by omega),
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    simp only [Nat.blt_eq]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem testOdd_sound {f : ℕ → Bool} {k s t : ℕ} (ok : testOdd f k s = true)
    (hs : s % 2 = 1) (ht : t % 2 = 1) (lb : s ≤ t) (ub : t < s + 2 * k) : f t = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testOdd, Bool.and_eq_true] at ok
    by_cases heq : t = s
    · exact heq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (ht : Odd t) (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  obtain ⟨m, hm⟩ := ht
  have htm : t % 2 = 1 := by omega
  unfold testRange at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have hsm : lo % 2 = 1 := Nat.beq_eq.mp h
    exact testOdd_sound ok hsm htm lb (by omega)
  · rename_i h
    have hsm : lo % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    exact testOdd_sound ok (by omega) htm (by omega) (by omega)

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))


structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega



theorem powers2_sound {p cap k m s m1 s1 e : ℕ} {f : ℕ → ℕ → Bool}
    (_hp : 5 ≤ p) (ep : 2 ≤ e) (_mp : 0 < m) (ek : e - 1 ≤ k) (ub : m * p ^ e < cap)
    (hm1 : m * p = m1) (hs1 : s * (p + 1) = s1)
    (ok : powLoop p cap f k m1 s1 s = true) :
    f (m * p ^ e) (s * powerSum p e) = true := by
  subst hm1; subst hs1
  have go : ∀ kk u m0 s0, 1 ≤ u → u ≤ kk → m0 * p ^ u < cap →
      powLoop p cap f kk m0 s0 s = true →
      f (m0 * p ^ u) (s0 * p ^ u + s * powerSum p (u - 1)) = true := by
    intro kk
    induction kk with
    | zero => intro u _ _ hu hle; omega
    | succ kk ih =>
      intro u m0 s0 hu hle hlt' hok'
      simp only [powLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok'
      have hstep : m0 * p < cap := lt_of_le_of_lt (Nat.mul_le_mul_left m0 (Nat.le_self_pow (by omega) p)) hlt'
      have hok2 := hok'.resolve_left (by omega)
      rcases eq_or_lt_of_le hu with rfl | hgt
      · simpa [powerSum] using hok2.1
      · have hu1 : 1 ≤ u - 1 := by omega
        have hlt2 : (m0 * p) * p ^ (u - 1) < cap := by
          rw [mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega]; exact hlt'
        have hres := ih (u - 1) (m0 * p) (s0 * p + s) hu1 (by omega) hlt2 hok2.2
        have hm_eq : m0 * p * p ^ (u - 1) = m0 * p ^ u := by
          rw [mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega]
        have hs_eq : (s0 * p + s) * p ^ (u - 1) + s * powerSum p (u - 1 - 1) =
            s0 * p ^ u + s * powerSum p (u - 1) := by
          have hps : powerSum p (u - 1) = p ^ (u - 1) + powerSum p (u - 1 - 1) := by
            cases hu' : u - 1 with
            | zero => omega
            | succ r => simp only [Nat.add_sub_cancel]; rw [powerSum, add_comm]
          rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]
          ring
        rw [hm_eq, hs_eq] at hres
        exact hres
  have h1 : 1 ≤ e - 1 := by omega
  have hlt1 : (m * p) * p ^ (e - 1) < cap := by
    rw [mul_assoc, ← pow_succ', show e - 1 + 1 = e by omega]; exact ub
  have hres := go k (e - 1) (m * p) (s * (p + 1)) h1 ek hlt1 ok
  have hm_eq : m * p * p ^ (e - 1) = m * p ^ e := by
    rw [mul_assoc, ← pow_succ', show e - 1 + 1 = e by omega]
  have hs_eq : s * (p + 1) * p ^ (e - 1) + s * powerSum p (e - 1 - 1) = s * powerSum p e := by
    have hkey : ∀ r, 1 ≤ r → powerSum p (r + 1) = (p + 1) * p ^ r + powerSum p (r - 1) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases r with _ | r
        · simp [powerSum]; ring
        · rw [show r + 1 + 1 + 1 = (r + 1 + 1) + 1 by omega, powerSum_succ_mul, ih (by omega)]
          simp only [Nat.add_sub_cancel]
          rw [powerSum_succ_mul p r, pow_succ]
          ring
    have he1 : e - 1 + 1 = e := by omega
    calc s * (p + 1) * p ^ (e - 1) + s * powerSum p (e - 1 - 1)
        = s * ((p + 1) * p ^ (e - 1) + powerSum p (e - 1 - 1)) := by ring
      _ = s * powerSum p (e - 1 + 1) := by rw [hkey (e - 1) h1]
      _ = s * powerSum p e := by rw [he1]
  rw [hm_eq, hs_eq] at hres
  exact hres

def gaps2925 : List ℕ := [2, 7, 11]
def gaps585 : List ℕ := [2, 7, 11, 35]

def Covers32 (gaps : List ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled32 (gaps : List ℕ) (m : ℕ) := ∃ n : ℕ, 2 * m ≤ 3 * n ∧ Covers32 gaps m.properDivisors n

private def choices32 : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices32 L; bits ||| (bits <<< d)

private def possible32 (L : List ℕ) (z : ℕ) := (choices32 L).testBit z

private theorem possible32_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible32 L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible32, choices32, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible32, choices32, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow32 (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d + g ≤ n) && grow32 g m t (n + d) d L

private theorem enlarge32 {gaps : List ℕ} {g : ℕ} (gb : ∀ z ∈ gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers32 gaps S n) (h : grow32 g m t n last L = true) : Covers32 gaps m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow32, decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T, ht, e⟩ := cov z (hz.trans h) ok
    exact ⟨T, ht.trans sub, e⟩
  | cons a L ih =>
    simp only [grow32, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨la, dv, lt, gap⟩, h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv, lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl | hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T, ht, e⟩ := cov z hz₀ ok
        exact ⟨T, ht.trans (subset_insert ..), e⟩
      obtain ⟨T, ht, e⟩ := cov (z - a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T, insert_subset_insert _ ht, ?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))), e]; omega

private def bank32 (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬ p ∣ d))

private def bankOK32 (B : List ℕ) (m p : ℕ) :=
  (bank32 B p).Nodup ∧ (∀ d ∈ bank32 B p, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible32 (bank32 B p) (r + j * p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK32 B m p) := by
  unfold bankOK32; infer_instance

private def seedCheck32 (gaps : List ℕ) (base g k n last : ℕ) (L D : List ℕ) (prs : List ℕ) : Prop :=
  (∀ z ∈ gaps, z ≤ g) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ base ∧ d < base ∧ d ≤ last) ∧
  (List.range (k + 1)).all (fun z => decide (z ∈ gaps) || possible32 L z) = true ∧
  grow32 g base n k last D = true ∧ 2 * base ≤ 3 * n ∧
  ∀ p ∈ prs, bankOK32 ((L ++ D).take 14) base p

private instance (gaps : List ℕ) (base g k n last : ℕ) (L D prs : List ℕ) :
    Decidable (seedCheck32 gaps base g k n last L D prs) := by
  unfold seedCheck32; infer_instance

private theorem seed_to_cov {gaps : List ℕ} {base g k n last : ℕ} {L D prs : List ℕ}
    (h : seedCheck32 gaps base g k n last L D prs) :
    Covers32 gaps base.properDivisors n ∧ 2 * base ≤ 3 * n ∧ ∀ p ∈ prs, bankOK32 ((L ++ D).take 14) base p := by
  obtain ⟨gb, nod, ld, cov, gr, le, bk⟩ := h
  refine ⟨enlarge32 gb (fun d hd => by
    obtain ⟨dv, lt, _⟩ := ld d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨dv, lt⟩) (fun x hx => (ld x (List.mem_toFinset.mp hx)).2.2) ?_ gr, le, bk⟩
  intro z hz ok
  have h0 := List.all_eq_true.mp cov z (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
  exact possible32_sound nod (h0.resolve_left ok)

def Reserve32 (gaps : List ℕ) (B p : ℕ) : Prop :=
  ∀ z : ℕ, 2 * B < 3 * z →
    ∃ v : ℕ, v ≤ z / p ∧ (z / p - v) ∉ gaps ∧
      ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ x ∈ T, x = z % p + v * p

private theorem lift32 {gaps : List ℕ} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled32 gaps A) (hp : p.Prime) (reserve : Reserve32 gaps B p) : Scaled32 gaps (A * p) := by
  obtain ⟨n, le, hc⟩ := sc
  have pp := hp.pos
  refine ⟨n * p, by rw [← mul_assoc 2, ← mul_assoc 3]; exact Nat.mul_le_mul_right _ le, ?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A * p).properDivisors := by
    intro d hd
    obtain ⟨a, b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..), b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T, hT, eT⟩ := hc z hz ok
    exact ⟨T, hT.trans sub, eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v, vb, out, T, hT, rsv, eT⟩ := reserve z (by omega)
  have yu : z / p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z / p - v
  obtain ⟨U, hU, eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p), union_subset ?_ ?_, ?_⟩
  · intro d hd
    obtain ⟨dd, dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv, dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dve, lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p, Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul, eU, add_assoc, ← add_mul, show v + y = z / p by unfold y; omega, mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers32 {gaps : List ℕ} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled32 gaps A) (hp : p.Prime) (reserve : Reserve32 gaps B p) (e : ℕ) : Scaled32 gaps (A * p ^ e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact lift32 (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

private theorem small_reserve_gen {gaps : List ℕ} {B p g : ℕ} {BL : List ℕ}
    (gb : ∀ z ∈ gaps, z ≤ g) (hp : p.Prime) (bk : bankOK32 BL B p)
    (safe : 3 * ((g + 9) * p) ≤ 2 * B) : Reserve32 gaps B p := by
  intro z hz
  obtain ⟨nod, bd, cb⟩ := bk
  obtain ⟨j, jb, ok⟩ := cb (z % p) (List.mem_range.mpr (Nat.mod_lt z hp.pos))
  have jl := List.mem_range.mp jb
  obtain ⟨T, sub, sum⟩ := possible32_sound nod ok
  have hdiv : g + 9 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hng : z / p - j ∉ gaps := fun hg => by have := gb _ hg; omega
  refine ⟨j, by omega, hng, T, fun d hd => ?_, fun d hd => (bd d (List.mem_toFinset.mp (sub hd))).2.2, sum⟩
  obtain ⟨dv, lt, _⟩ := bd d (List.mem_toFinset.mp (sub hd))
  exact Nat.mem_properDivisors.mpr ⟨dv, lt⟩

private def seed2925_pl : PLift (seedCheck32 gaps2925 2925 11 50 2696 25 [1, 3, 5, 9, 13, 15, 25] [39, 45, 65, 75, 117, 195, 225, 325, 585, 975] [5, 13]) := ⟨by decide +kernel⟩
private def seed7605_pl : PLift (seedCheck32 gaps585 7605 35 152 6626 65 [1, 3, 5, 9, 13, 15, 39, 45, 65] [117, 169, 195, 507, 585, 845, 1521, 2535] [13]) := ⟨by decide +kernel⟩
private def seed585_pl : PLift (seedCheck32 gaps585 585 35 152 464 65 [1, 3, 5, 9, 13, 15, 39, 45, 65] [117, 195] []) := ⟨by decide +kernel⟩

private theorem large_reserve_2925 {p B : ℕ} (sc : Scaled32 gaps2925 B)
    (hp : p.Prime) (pl : 17 ≤ p) (size : 5 * p ≤ B) (nd : ¬ p ∣ B) : Reserve32 gaps2925 B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hn3 : 3 * p ≤ n := by omega
  have hz3 : 3 * p < z := by omega
  have hy0 : 3 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  by_cases hy1 : z / p - 1 ∈ gaps2925
  · have hy2_ng : z / p - 2 ∉ gaps2925 := by simp only [gaps2925, List.mem_cons, List.not_mem_nil, or_false] at hy1 ⊢; omega
    have hs_ng : z % p + 2 * p ∉ gaps2925 := by simp only [gaps2925, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 2 * p) (by omega) hs_ng
    exact ⟨2, by omega, hy2_ng, T, hT, hnd T hT, eT⟩
  · have hs_ng : z % p + 1 * p ∉ gaps2925 := by simp only [gaps2925, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 1 * p) (by omega) hs_ng
    exact ⟨1, by omega, hy1, T, hT, hnd T hT, eT⟩

private theorem large_reserve_585 {p B : ℕ} (sc : Scaled32 gaps585 B)
    (hp : p.Prime) (pl : 17 ≤ p) (size : 8 * p ≤ B) (nd : ¬ p ∣ B) : Reserve32 gaps585 B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hn5 : 5 * p ≤ n := by omega
  have hz5 : 5 * p < z := by omega
  have hy0 : 5 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  by_cases hy3 : z / p - 3 ∈ gaps585
  · have hy4_ng : z / p - 4 ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false] at hy3 ⊢; omega
    have hs_ng : z % p + 4 * p ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 4 * p) (by omega) hs_ng
    exact ⟨4, by omega, hy4_ng, T, hT, hnd T hT, eT⟩
  · have hs_ng : z % p + 3 * p ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 3 * p) (by omega) hs_ng
    exact ⟨3, by omega, hy3, T, hT, hnd T hT, eT⟩

private theorem reserve_585_t {t : ℕ} (ht : t.Prime) (tlo : 17 ≤ t) (thi : t ≤ 127)
    (cov : Covers32 gaps585 (585 : ℕ).properDivisors 464) : Reserve32 gaps585 585 t := by
  intro z hz
  have h585_nd : ¬ t ∣ 585 := fun h => by
    have hdiv : t ∣ 9 ∨ t ∣ 5 ∨ t ∣ 13 := by
      rcases ht.dvd_mul.mp (show t ∣ 9 * (5 * 13) from h) with h1 | h2
      · exact Or.inl h1
      · rcases ht.dvd_mul.mp h2 with h3 | h4
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
    rcases hdiv with h1 | h2 | h3
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  have hnd : ∀ T ⊆ (585 : ℕ).properDivisors, ∀ d ∈ T, ¬ t ∣ d := fun T hT d hd htd =>
    h585_nd (htd.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  have hrm : z % t < t := Nat.mod_lt z ht.pos
  by_cases hbig : 37 ≤ t
  · have hy0 : 3 ≤ z / t := (Nat.le_div_iff_mul_le ht.pos).mpr (by omega)
    by_cases hy1 : z / t - 1 ∈ gaps585
    · have hy2_ng : z / t - 2 ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false] at hy1 ⊢; omega
      have hs_ng : z % t + 2 * t ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 2 * t) (by omega) hs_ng
      exact ⟨2, by omega, hy2_ng, T, hT, hnd T hT, eT⟩
    · have hs_ng : z % t + 1 * t ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 1 * t) (by omega) hs_ng
      exact ⟨1, by omega, hy1, T, hT, hnd T hT, eT⟩
  · have hy0 : 10 ≤ z / t := (Nat.le_div_iff_mul_le ht.pos).mpr (by omega)
    by_cases hy3 : z / t - 3 ∈ gaps585
    · have hy4_ng : z / t - 4 ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false] at hy3 ⊢; omega
      have hs_ng : z % t + 4 * t ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 4 * t) (by omega) hs_ng
      exact ⟨4, by omega, hy4_ng, T, hT, hnd T hT, eT⟩
    · have hs_ng : z % t + 3 * t ∉ gaps585 := by simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨T, hT, eT⟩ := cov (z % t + 3 * t) (by omega) hs_ng
      exact ⟨3, by omega, hy3, T, hT, hnd T hT, eT⟩

theorem boot2925_bound {b m s i : ℕ} (ok : boot2925 i b m s = true) (df : s < 2 * m) (h : m < 71000000000) :
    2925 ≤ m ∧ (s + 120 ≤ 2 * m ∨ 5 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot2925] at ok
  | succ i =>
    simp only [boot2925, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot2925_extend {b m s i t e : ℕ} (ok : boot2925 i b m s = true) (df : s < 2 * m)
    (h : m < 71000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 71000000000) :
    boot2925 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot2925] at ok
  | succ i =>
    simp only [boot2925, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 71000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width2925 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 71000000000 → boot2925 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 2925 ≤ m ∧ 5 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 2925 ≤ m := by
    by_cases h : m < 71000000000
    · exact (boot2925_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 71000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 5 t1))
    nlinarith only [big, x, nlt]
  rcases (boot2925_bound (ok h) df h).2 with bound | hceil
  · have d : 120 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 5 * t ≤ 5 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 5 cup.le
    omega

theorem scale_tail_2925 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps2925 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 17 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 71000000000 ≤ m * 9 ^ i) (ok : m < 71000000000 → boot2925 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps2925 (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have tlow := bl.trans bt
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width2925 ok df fit len nlt ab
    have bank := large_reserve_2925 sc tp tlow w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 71000000000 ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 71000000000 → boot2925 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot2925_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

theorem boot7605_bound {b m s i : ℕ} (ok : boot7605 i b m s = true) (df : s < 2 * m) (h : m < 90000000000) :
    7605 ≤ m ∧ (s + 192 ≤ 2 * m ∨ 8 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot7605] at ok
  | succ i =>
    simp only [boot7605, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot7605_extend {b m s i t e : ℕ} (ok : boot7605 i b m s = true) (df : s < 2 * m)
    (h : m < 90000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 90000000000) :
    boot7605 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot7605] at ok
  | succ i =>
    simp only [boot7605, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 90000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width7605 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 90000000000 → boot7605 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 7605 ≤ m ∧ 8 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 7605 ≤ m := by
    by_cases h : m < 90000000000
    · exact (boot7605_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 90000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 8 t1))
    nlinarith only [big, x, nlt]
  rcases (boot7605_bound (ok h) df h).2 with bound | hceil
  · have d : 192 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 8 * t ≤ 8 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 8 cup.le
    omega

theorem scale_tail_7605 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps585 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 17 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 90000000000 ≤ m * 9 ^ i) (ok : m < 90000000000 → boot7605 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps585 (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have tlow := bl.trans bt
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width7605 ok df fit len nlt ab
    have bank := large_reserve_585 sc tp tlow w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 90000000000 ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 90000000000 → boot7605 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot7605_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

theorem boot585_bound {b m s i : ℕ} (ok : boot585 i b m s = true) (df : s < 2 * m) (h : m < 90000000000) :
    585 ≤ m ∧ (s + 192 ≤ 2 * m ∨ 8 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot585] at ok
  | succ i =>
    simp only [boot585, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot585_extend {b m s i t e : ℕ} (ok : boot585 i b m s = true) (df : s < 2 * m)
    (h : m < 90000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 90000000000) :
    boot585 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot585] at ok
  | succ i =>
    simp only [boot585, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 90000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width585 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 90000000000 → boot585 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 585 ≤ m ∧ 8 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 585 ≤ m := by
    by_cases h : m < 90000000000
    · exact (boot585_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 90000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 8 t1))
    nlinarith only [big, x, nlt]
  rcases (boot585_bound (ok h) df h).2 with bound | hceil
  · have d : 192 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 8 * t ≤ 8 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 8 cup.le
    omega

theorem scale_tail_585 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps585 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 17 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 90000000000 ≤ m * 9 ^ i) (ok : m < 90000000000 → boot585 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps585 (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have tlow := bl.trans bt
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width585 ok df fit len nlt ab
    have bank := large_reserve_585 sc tp tlow w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 90000000000 ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 90000000000 → boot585 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot585_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_1_pl : PLift (testOdd (bootStep2925 7 2925 5642) 6 17 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_1 : testOdd (bootStep2925 7 2925 5642) 6 17 = true := c2925_sub_5_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_6_pl : PLift (testOdd (bootStep2925 6 84825 169260) 230 31 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_6 : testOdd (bootStep2925 6 84825 169260) 230 31 = true := c2925_sub_5_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_7_pl : PLift (testOdd (bootStep2925 6 84825 169260) 51 491 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_7 : testOdd (bootStep2925 6 84825 169260) 51 491 = true := c2925_sub_5_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_8_pl : PLift (testOdd (bootStep2925 6 84825 169260) 75 593 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_8 : testOdd (bootStep2925 6 84825 169260) 75 593 = true := c2925_sub_5_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_9_pl : PLift (testOdd (bootStep2925 6 84825 169260) 501 743 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_9 : testOdd (bootStep2925 6 84825 169260) 501 743 = true := c2925_sub_5_bo_9_pl.down
theorem c2925_sub_5_bc_10 : testOdd (bootStep2925 6 84825 169260) 281 31 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_6 c2925_sub_5_bo_7
theorem c2925_sub_5_bc_11 : testOdd (bootStep2925 6 84825 169260) 356 31 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_10 c2925_sub_5_bo_8
theorem c2925_sub_5_bc_12 : testOdd (bootStep2925 6 84825 169260) 857 31 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_11 c2925_sub_5_bo_9
theorem c2925_sub_5_eb_5 : boot2925 7 31 84825 169260 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_12
theorem c2925_sub_5_bh1_4 : (Nat.ble 71000000000 84825 || (boot2925 7 (29+2)) 84825 169260) = true := or_right_true c2925_sub_5_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_13_pl : PLift (powLoop 29 71000000000 (boot2925 7 (29+2)) 29 84825 169260 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_13 : powLoop 29 71000000000 (boot2925 7 (29+2)) 29 84825 169260 5642 = true := c2925_sub_5_bh2_13_pl.down
theorem c2925_sub_5_bp29_3 : powLoop 29 71000000000 (boot2925 7 (29+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_4 c2925_sub_5_bh2_13
theorem c2925_sub_5_bo_2 : testOdd (bootStep2925 7 2925 5642) 1 29 = true := testOdd_one (or_right_true c2925_sub_5_bp29_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_18_pl : PLift (testOdd (bootStep2925 6 90675 180544) 104 33 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_18 : testOdd (bootStep2925 6 90675 180544) 104 33 = true := c2925_sub_5_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_19_pl : PLift (testOdd (bootStep2925 6 90675 180544) 15 241 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_19 : testOdd (bootStep2925 6 90675 180544) 15 241 = true := c2925_sub_5_bo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_20_pl : PLift (testOdd (bootStep2925 6 90675 180544) 20 271 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_20 : testOdd (bootStep2925 6 90675 180544) 20 271 = true := c2925_sub_5_bo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_21_pl : PLift (testOdd (bootStep2925 6 90675 180544) 21 311 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_21 : testOdd (bootStep2925 6 90675 180544) 21 311 = true := c2925_sub_5_bo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_22_pl : PLift (testOdd (bootStep2925 6 90675 180544) 28 353 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_22 : testOdd (bootStep2925 6 90675 180544) 28 353 = true := c2925_sub_5_bo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_23_pl : PLift (testOdd (bootStep2925 6 90675 180544) 29 409 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_23 : testOdd (bootStep2925 6 90675 180544) 29 409 = true := c2925_sub_5_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_24_pl : PLift (testOdd (bootStep2925 6 90675 180544) 55 467 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_24 : testOdd (bootStep2925 6 90675 180544) 55 467 = true := c2925_sub_5_bo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_25_pl : PLift (testOdd (bootStep2925 6 90675 180544) 83 577 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_25 : testOdd (bootStep2925 6 90675 180544) 83 577 = true := c2925_sub_5_bo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_26_pl : PLift (testOdd (bootStep2925 6 90675 180544) 194 743 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_26 : testOdd (bootStep2925 6 90675 180544) 194 743 = true := c2925_sub_5_bo_26_pl.down
theorem c2925_sub_5_bc_27 : testOdd (bootStep2925 6 90675 180544) 119 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_18 c2925_sub_5_bo_19
theorem c2925_sub_5_bc_28 : testOdd (bootStep2925 6 90675 180544) 139 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_27 c2925_sub_5_bo_20
theorem c2925_sub_5_bc_29 : testOdd (bootStep2925 6 90675 180544) 160 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_28 c2925_sub_5_bo_21
theorem c2925_sub_5_bc_30 : testOdd (bootStep2925 6 90675 180544) 188 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_29 c2925_sub_5_bo_22
theorem c2925_sub_5_bc_31 : testOdd (bootStep2925 6 90675 180544) 217 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_30 c2925_sub_5_bo_23
theorem c2925_sub_5_bc_32 : testOdd (bootStep2925 6 90675 180544) 272 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_31 c2925_sub_5_bo_24
theorem c2925_sub_5_bc_33 : testOdd (bootStep2925 6 90675 180544) 355 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_32 c2925_sub_5_bo_25
theorem c2925_sub_5_bc_34 : testOdd (bootStep2925 6 90675 180544) 549 33 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_33 c2925_sub_5_bo_26
theorem c2925_sub_5_eb_17 : boot2925 7 33 90675 180544 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_34
theorem c2925_sub_5_bh1_16 : (Nat.ble 71000000000 90675 || (boot2925 7 (31+2)) 90675 180544) = true := or_right_true c2925_sub_5_eb_17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_35_pl : PLift (powLoop 31 71000000000 (boot2925 7 (31+2)) 29 90675 180544 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_35 : powLoop 31 71000000000 (boot2925 7 (31+2)) 29 90675 180544 5642 = true := c2925_sub_5_bh2_35_pl.down
theorem c2925_sub_5_bp31_15 : powLoop 31 71000000000 (boot2925 7 (31+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_16 c2925_sub_5_bh2_35
theorem c2925_sub_5_bo_14 : testOdd (bootStep2925 7 2925 5642) 1 31 = true := testOdd_one (or_right_true c2925_sub_5_bp31_15)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_36_pl : PLift (testOdd (bootStep2925 7 2925 5642) 2 33 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_36 : testOdd (bootStep2925 7 2925 5642) 2 33 = true := c2925_sub_5_bo_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_41_pl : PLift (testOdd (bootStep2925 6 108225 214396) 44 39 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_41 : testOdd (bootStep2925 6 108225 214396) 44 39 = true := c2925_sub_5_bo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_42_pl : PLift (testOdd (bootStep2925 6 108225 214396) 26 127 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_42 : testOdd (bootStep2925 6 108225 214396) 26 127 = true := c2925_sub_5_bo_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_43_pl : PLift (testOdd (bootStep2925 6 108225 214396) 76 179 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_43 : testOdd (bootStep2925 6 108225 214396) 76 179 = true := c2925_sub_5_bo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_44_pl : PLift (testOdd (bootStep2925 6 108225 214396) 100 331 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_44 : testOdd (bootStep2925 6 108225 214396) 100 331 = true := c2925_sub_5_bo_44_pl.down
theorem c2925_sub_5_bc_45 : testOdd (bootStep2925 6 108225 214396) 70 39 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_41 c2925_sub_5_bo_42
theorem c2925_sub_5_bc_46 : testOdd (bootStep2925 6 108225 214396) 146 39 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_45 c2925_sub_5_bo_43
theorem c2925_sub_5_bc_47 : testOdd (bootStep2925 6 108225 214396) 246 39 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_46 c2925_sub_5_bo_44
theorem c2925_sub_5_eb_40 : boot2925 7 39 108225 214396 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_47
theorem c2925_sub_5_bh1_39 : (Nat.ble 71000000000 108225 || (boot2925 7 (37+2)) 108225 214396) = true := or_right_true c2925_sub_5_eb_40
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_48_pl : PLift (powLoop 37 71000000000 (boot2925 7 (37+2)) 29 108225 214396 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_48 : powLoop 37 71000000000 (boot2925 7 (37+2)) 29 108225 214396 5642 = true := c2925_sub_5_bh2_48_pl.down
theorem c2925_sub_5_bp37_38 : powLoop 37 71000000000 (boot2925 7 (37+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_39 c2925_sub_5_bh2_48
theorem c2925_sub_5_bo_37 : testOdd (bootStep2925 7 2925 5642) 1 37 = true := testOdd_one (or_right_true c2925_sub_5_bp37_38)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_49_pl : PLift (testOdd (bootStep2925 7 2925 5642) 1 39 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_49 : testOdd (bootStep2925 7 2925 5642) 1 39 = true := c2925_sub_5_bo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_54_pl : PLift (testOdd (bootStep2925 6 119925 236964) 29 43 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_54 : testOdd (bootStep2925 6 119925 236964) 29 43 = true := c2925_sub_5_bo_54_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_55_pl : PLift (testOdd (bootStep2925 6 119925 236964) 40 101 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_55 : testOdd (bootStep2925 6 119925 236964) 40 101 = true := c2925_sub_5_bo_55_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_56_pl : PLift (testOdd (bootStep2925 6 119925 236964) 162 181 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_56 : testOdd (bootStep2925 6 119925 236964) 162 181 = true := c2925_sub_5_bo_56_pl.down
theorem c2925_sub_5_bc_57 : testOdd (bootStep2925 6 119925 236964) 69 43 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_54 c2925_sub_5_bo_55
theorem c2925_sub_5_bc_58 : testOdd (bootStep2925 6 119925 236964) 231 43 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_57 c2925_sub_5_bo_56
theorem c2925_sub_5_eb_53 : boot2925 7 43 119925 236964 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_58
theorem c2925_sub_5_bh1_52 : (Nat.ble 71000000000 119925 || (boot2925 7 (41+2)) 119925 236964) = true := or_right_true c2925_sub_5_eb_53
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_59_pl : PLift (powLoop 41 71000000000 (boot2925 7 (41+2)) 29 119925 236964 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_59 : powLoop 41 71000000000 (boot2925 7 (41+2)) 29 119925 236964 5642 = true := c2925_sub_5_bh2_59_pl.down
theorem c2925_sub_5_bp41_51 : powLoop 41 71000000000 (boot2925 7 (41+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_52 c2925_sub_5_bh2_59
theorem c2925_sub_5_bo_50 : testOdd (bootStep2925 7 2925 5642) 1 41 = true := testOdd_one (or_right_true c2925_sub_5_bp41_51)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_64_pl : PLift (testOdd (bootStep2925 6 125775 248248) 22 45 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_64 : testOdd (bootStep2925 6 125775 248248) 22 45 = true := c2925_sub_5_bo_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_65_pl : PLift (testOdd (bootStep2925 6 125775 248248) 39 89 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_65 : testOdd (bootStep2925 6 125775 248248) 39 89 = true := c2925_sub_5_bo_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_66_pl : PLift (testOdd (bootStep2925 6 125775 248248) 148 167 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_66 : testOdd (bootStep2925 6 125775 248248) 148 167 = true := c2925_sub_5_bo_66_pl.down
theorem c2925_sub_5_bc_67 : testOdd (bootStep2925 6 125775 248248) 61 45 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_64 c2925_sub_5_bo_65
theorem c2925_sub_5_bc_68 : testOdd (bootStep2925 6 125775 248248) 209 45 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_67 c2925_sub_5_bo_66
theorem c2925_sub_5_eb_63 : boot2925 7 45 125775 248248 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_68
theorem c2925_sub_5_bh1_62 : (Nat.ble 71000000000 125775 || (boot2925 7 (43+2)) 125775 248248) = true := or_right_true c2925_sub_5_eb_63
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_69_pl : PLift (powLoop 43 71000000000 (boot2925 7 (43+2)) 29 125775 248248 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_69 : powLoop 43 71000000000 (boot2925 7 (43+2)) 29 125775 248248 5642 = true := c2925_sub_5_bh2_69_pl.down
theorem c2925_sub_5_bp43_61 : powLoop 43 71000000000 (boot2925 7 (43+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_62 c2925_sub_5_bh2_69
theorem c2925_sub_5_bo_60 : testOdd (bootStep2925 7 2925 5642) 1 43 = true := testOdd_one (or_right_true c2925_sub_5_bp43_61)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_70_pl : PLift (testOdd (bootStep2925 7 2925 5642) 1 45 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_70 : testOdd (bootStep2925 7 2925 5642) 1 45 = true := c2925_sub_5_bo_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_75_pl : PLift (testOdd (bootStep2925 6 137475 270816) 15 49 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_75 : testOdd (bootStep2925 6 137475 270816) 15 49 = true := c2925_sub_5_bo_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_76_pl : PLift (testOdd (bootStep2925 6 137475 270816) 51 79 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_76 : testOdd (bootStep2925 6 137475 270816) 51 79 = true := c2925_sub_5_bo_76_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_77_pl : PLift (testOdd (bootStep2925 6 137475 270816) 111 181 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_77 : testOdd (bootStep2925 6 137475 270816) 111 181 = true := c2925_sub_5_bo_77_pl.down
theorem c2925_sub_5_bc_78 : testOdd (bootStep2925 6 137475 270816) 66 49 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_75 c2925_sub_5_bo_76
theorem c2925_sub_5_bc_79 : testOdd (bootStep2925 6 137475 270816) 177 49 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_78 c2925_sub_5_bo_77
theorem c2925_sub_5_eb_74 : boot2925 7 49 137475 270816 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_79
theorem c2925_sub_5_bh1_73 : (Nat.ble 71000000000 137475 || (boot2925 7 (47+2)) 137475 270816) = true := or_right_true c2925_sub_5_eb_74
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_80_pl : PLift (powLoop 47 71000000000 (boot2925 7 (47+2)) 29 137475 270816 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_80 : powLoop 47 71000000000 (boot2925 7 (47+2)) 29 137475 270816 5642 = true := c2925_sub_5_bh2_80_pl.down
theorem c2925_sub_5_bp47_72 : powLoop 47 71000000000 (boot2925 7 (47+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_73 c2925_sub_5_bh2_80
theorem c2925_sub_5_bo_71 : testOdd (bootStep2925 7 2925 5642) 1 47 = true := testOdd_one (or_right_true c2925_sub_5_bp47_72)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_85_pl : PLift (testOdd (bootStep2925 6 143325 282100) 29 51 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_85 : testOdd (bootStep2925 6 143325 282100) 29 51 = true := c2925_sub_5_bo_85_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_86_pl : PLift (testOdd (bootStep2925 6 143325 282100) 138 109 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_86 : testOdd (bootStep2925 6 143325 282100) 138 109 = true := c2925_sub_5_bo_86_pl.down
theorem c2925_sub_5_bc_87 : testOdd (bootStep2925 6 143325 282100) 167 51 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_85 c2925_sub_5_bo_86
theorem c2925_sub_5_eb_84 : boot2925 7 51 143325 282100 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_87
theorem c2925_sub_5_bh1_83 : (Nat.ble 71000000000 143325 || (boot2925 7 (49+2)) 143325 282100) = true := or_right_true c2925_sub_5_eb_84
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_88_pl : PLift (powLoop 49 71000000000 (boot2925 7 (49+2)) 29 143325 282100 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_88 : powLoop 49 71000000000 (boot2925 7 (49+2)) 29 143325 282100 5642 = true := c2925_sub_5_bh2_88_pl.down
theorem c2925_sub_5_bp49_82 : powLoop 49 71000000000 (boot2925 7 (49+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_83 c2925_sub_5_bh2_88
theorem c2925_sub_5_bo_81 : testOdd (bootStep2925 7 2925 5642) 1 49 = true := testOdd_one (or_right_true c2925_sub_5_bp49_82)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_89_pl : PLift (testOdd (bootStep2925 7 2925 5642) 1 51 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_89 : testOdd (bootStep2925 7 2925 5642) 1 51 = true := c2925_sub_5_bo_89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_94_pl : PLift (testOdd (bootStep2925 6 155025 304668) 21 55 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_94 : testOdd (bootStep2925 6 155025 304668) 21 55 = true := c2925_sub_5_bo_94_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_95_pl : PLift (testOdd (bootStep2925 6 155025 304668) 126 97 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_95 : testOdd (bootStep2925 6 155025 304668) 126 97 = true := c2925_sub_5_bo_95_pl.down
theorem c2925_sub_5_bc_96 : testOdd (bootStep2925 6 155025 304668) 147 55 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_94 c2925_sub_5_bo_95
theorem c2925_sub_5_eb_93 : boot2925 7 55 155025 304668 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_96
theorem c2925_sub_5_bh1_92 : (Nat.ble 71000000000 155025 || (boot2925 7 (53+2)) 155025 304668) = true := or_right_true c2925_sub_5_eb_93
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_97_pl : PLift (powLoop 53 71000000000 (boot2925 7 (53+2)) 29 155025 304668 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_97 : powLoop 53 71000000000 (boot2925 7 (53+2)) 29 155025 304668 5642 = true := c2925_sub_5_bh2_97_pl.down
theorem c2925_sub_5_bp53_91 : powLoop 53 71000000000 (boot2925 7 (53+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_92 c2925_sub_5_bh2_97
theorem c2925_sub_5_bo_90 : testOdd (bootStep2925 7 2925 5642) 1 53 = true := testOdd_one (or_right_true c2925_sub_5_bp53_91)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_98_pl : PLift (testOdd (bootStep2925 7 2925 5642) 2 55 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_98 : testOdd (bootStep2925 7 2925 5642) 2 55 = true := c2925_sub_5_bo_98_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_103_pl : PLift (testOdd (bootStep2925 6 172575 338520) 81 61 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_103 : testOdd (bootStep2925 6 172575 338520) 81 61 = true := c2925_sub_5_bo_103_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_104_pl : PLift (testOdd (bootStep2925 6 172575 338520) 48 223 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_104 : testOdd (bootStep2925 6 172575 338520) 48 223 = true := c2925_sub_5_bo_104_pl.down
theorem c2925_sub_5_bc_105 : testOdd (bootStep2925 6 172575 338520) 129 61 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_103 c2925_sub_5_bo_104
theorem c2925_sub_5_eb_102 : boot2925 7 61 172575 338520 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_105
theorem c2925_sub_5_bh1_101 : (Nat.ble 71000000000 172575 || (boot2925 7 (59+2)) 172575 338520) = true := or_right_true c2925_sub_5_eb_102
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bh2_106_pl : PLift (powLoop 59 71000000000 (boot2925 7 (59+2)) 29 172575 338520 5642 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bh2_106 : powLoop 59 71000000000 (boot2925 7 (59+2)) 29 172575 338520 5642 = true := c2925_sub_5_bh2_106_pl.down
theorem c2925_sub_5_bp59_100 : powLoop 59 71000000000 (boot2925 7 (59+2)) 30 2925 5642 5642 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_5_bh1_101 c2925_sub_5_bh2_106
theorem c2925_sub_5_bo_99 : testOdd (bootStep2925 7 2925 5642) 1 59 = true := testOdd_one (or_right_true c2925_sub_5_bp59_100)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_107_pl : PLift (testOdd (bootStep2925 7 2925 5642) 3 61 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_107 : testOdd (bootStep2925 7 2925 5642) 3 61 = true := c2925_sub_5_bo_107_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_108_pl : PLift (testOdd (bootStep2925 7 2925 5642) 2 67 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_108 : testOdd (bootStep2925 7 2925 5642) 2 67 = true := c2925_sub_5_bo_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_109_pl : PLift (testOdd (bootStep2925 7 2925 5642) 1 71 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_109 : testOdd (bootStep2925 7 2925 5642) 1 71 = true := c2925_sub_5_bo_109_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_110_pl : PLift (testOdd (bootStep2925 7 2925 5642) 2 73 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_110 : testOdd (bootStep2925 7 2925 5642) 2 73 = true := c2925_sub_5_bo_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_111_pl : PLift (testOdd (bootStep2925 7 2925 5642) 3 77 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_111 : testOdd (bootStep2925 7 2925 5642) 3 77 = true := c2925_sub_5_bo_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_112_pl : PLift (testOdd (bootStep2925 7 2925 5642) 7 83 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_112 : testOdd (bootStep2925 7 2925 5642) 7 83 = true := c2925_sub_5_bo_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_113_pl : PLift (testOdd (bootStep2925 7 2925 5642) 8 97 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_113 : testOdd (bootStep2925 7 2925 5642) 8 97 = true := c2925_sub_5_bo_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_5_bo_114_pl : PLift (testOdd (bootStep2925 7 2925 5642) 45 113 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_5_bo_114 : testOdd (bootStep2925 7 2925 5642) 45 113 = true := c2925_sub_5_bo_114_pl.down
theorem c2925_sub_5_bc_115 : testOdd (bootStep2925 7 2925 5642) 7 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bo_1 c2925_sub_5_bo_2
theorem c2925_sub_5_bc_116 : testOdd (bootStep2925 7 2925 5642) 8 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_115 c2925_sub_5_bo_14
theorem c2925_sub_5_bc_117 : testOdd (bootStep2925 7 2925 5642) 10 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_116 c2925_sub_5_bo_36
theorem c2925_sub_5_bc_118 : testOdd (bootStep2925 7 2925 5642) 11 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_117 c2925_sub_5_bo_37
theorem c2925_sub_5_bc_119 : testOdd (bootStep2925 7 2925 5642) 12 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_118 c2925_sub_5_bo_49
theorem c2925_sub_5_bc_120 : testOdd (bootStep2925 7 2925 5642) 13 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_119 c2925_sub_5_bo_50
theorem c2925_sub_5_bc_121 : testOdd (bootStep2925 7 2925 5642) 14 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_120 c2925_sub_5_bo_60
theorem c2925_sub_5_bc_122 : testOdd (bootStep2925 7 2925 5642) 15 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_121 c2925_sub_5_bo_70
theorem c2925_sub_5_bc_123 : testOdd (bootStep2925 7 2925 5642) 16 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_122 c2925_sub_5_bo_71
theorem c2925_sub_5_bc_124 : testOdd (bootStep2925 7 2925 5642) 17 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_123 c2925_sub_5_bo_81
theorem c2925_sub_5_bc_125 : testOdd (bootStep2925 7 2925 5642) 18 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_124 c2925_sub_5_bo_89
theorem c2925_sub_5_bc_126 : testOdd (bootStep2925 7 2925 5642) 19 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_125 c2925_sub_5_bo_90
theorem c2925_sub_5_bc_127 : testOdd (bootStep2925 7 2925 5642) 21 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_126 c2925_sub_5_bo_98
theorem c2925_sub_5_bc_128 : testOdd (bootStep2925 7 2925 5642) 22 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_127 c2925_sub_5_bo_99
theorem c2925_sub_5_bc_129 : testOdd (bootStep2925 7 2925 5642) 25 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_128 c2925_sub_5_bo_107
theorem c2925_sub_5_bc_130 : testOdd (bootStep2925 7 2925 5642) 27 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_129 c2925_sub_5_bo_108
theorem c2925_sub_5_bc_131 : testOdd (bootStep2925 7 2925 5642) 28 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_130 c2925_sub_5_bo_109
theorem c2925_sub_5_bc_132 : testOdd (bootStep2925 7 2925 5642) 30 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_131 c2925_sub_5_bo_110
theorem c2925_sub_5_bc_133 : testOdd (bootStep2925 7 2925 5642) 33 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_132 c2925_sub_5_bo_111
theorem c2925_sub_5_bc_134 : testOdd (bootStep2925 7 2925 5642) 40 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_133 c2925_sub_5_bo_112
theorem c2925_sub_5_bc_135 : testOdd (bootStep2925 7 2925 5642) 48 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_134 c2925_sub_5_bo_113
theorem c2925_sub_5_bc_136 : testOdd (bootStep2925 7 2925 5642) 93 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_5_bc_135 c2925_sub_5_bo_114
theorem c2925_eb_4 : boot2925 8 17 2925 5642 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_5_bc_136
theorem c2925_h1_3 : (Nat.ble 71000000000 2925 || (boot2925 8 17) 2925 5642) = true := or_right_true c2925_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_9_bo_1_pl : PLift (testOdd (bootStep2925 7 38025 73749) 16 17 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_9_bo_1 : testOdd (bootStep2925 7 38025 73749) 16 17 = true := c2925_sub_9_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_9_bo_2_pl : PLift (testOdd (bootStep2925 7 38025 73749) 5 49 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_9_bo_2 : testOdd (bootStep2925 7 38025 73749) 5 49 = true := c2925_sub_9_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_9_bo_3_pl : PLift (testOdd (bootStep2925 7 38025 73749) 4 59 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_9_bo_3 : testOdd (bootStep2925 7 38025 73749) 4 59 = true := c2925_sub_9_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_9_bo_4_pl : PLift (testOdd (bootStep2925 7 38025 73749) 5 67 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_9_bo_4 : testOdd (bootStep2925 7 38025 73749) 5 67 = true := c2925_sub_9_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_9_bo_5_pl : PLift (testOdd (bootStep2925 7 38025 73749) 51 77 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_9_bo_5 : testOdd (bootStep2925 7 38025 73749) 51 77 = true := c2925_sub_9_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_9_bo_6_pl : PLift (testOdd (bootStep2925 7 38025 73749) 30 179 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_9_bo_6 : testOdd (bootStep2925 7 38025 73749) 30 179 = true := c2925_sub_9_bo_6_pl.down
theorem c2925_sub_9_bc_7 : testOdd (bootStep2925 7 38025 73749) 21 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_9_bo_1 c2925_sub_9_bo_2
theorem c2925_sub_9_bc_8 : testOdd (bootStep2925 7 38025 73749) 25 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_9_bc_7 c2925_sub_9_bo_3
theorem c2925_sub_9_bc_9 : testOdd (bootStep2925 7 38025 73749) 30 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_9_bc_8 c2925_sub_9_bo_4
theorem c2925_sub_9_bc_10 : testOdd (bootStep2925 7 38025 73749) 81 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_9_bc_9 c2925_sub_9_bo_5
theorem c2925_sub_9_bc_11 : testOdd (bootStep2925 7 38025 73749) 111 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_9_bc_10 c2925_sub_9_bo_6
theorem c2925_eb_8 : boot2925 8 17 38025 73749 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_9_bc_11
theorem c2925_h1_7 : (Nat.ble 71000000000 38025 || (boot2925 8 17) 38025 73749) = true := or_right_true c2925_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_h2_10_pl : PLift (powLoop 13 71000000000 (boot2925 8 17) 28 38025 73749 403 = true) := ⟨by decide +kernel⟩
theorem c2925_h2_10 : powLoop 13 71000000000 (boot2925 8 17) 28 38025 73749 403 = true := c2925_h2_10_pl.down
theorem c2925_h2_6 : powLoop 13 71000000000 (boot2925 8 17) 29 2925 5642 403 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_7 c2925_h2_10
theorem c2925_p13_2 : powLoop 13 71000000000 (boot2925 8 17) 30 225 403 403 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_3 c2925_h2_6
theorem c2925_p5h1_1 : (Nat.ble 71000000000 225 || scanBoot2925_13 225 403) = true := or_right_true c2925_p13_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_1_pl : PLift (testOdd (bootStep2925 7 14625 28392) 13 17 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_1 : testOdd (bootStep2925 7 14625 28392) 13 17 = true := c2925_sub_16_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_2_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 43 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_2 : testOdd (bootStep2925 7 14625 28392) 2 43 = true := c2925_sub_16_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_3_pl : PLift (testOdd (bootStep2925 7 14625 28392) 1 47 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_3 : testOdd (bootStep2925 7 14625 28392) 1 47 = true := c2925_sub_16_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_4_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 49 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_4 : testOdd (bootStep2925 7 14625 28392) 2 49 = true := c2925_sub_16_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_9_pl : PLift (testOdd (bootStep2925 6 775125 1533168) 89 55 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_9 : testOdd (bootStep2925 6 775125 1533168) 89 55 = true := c2925_sub_16_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_10_pl : PLift (testOdd (bootStep2925 6 775125 1533168) 111 233 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_10 : testOdd (bootStep2925 6 775125 1533168) 111 233 = true := c2925_sub_16_bo_10_pl.down
theorem c2925_sub_16_bc_11 : testOdd (bootStep2925 6 775125 1533168) 200 55 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bo_9 c2925_sub_16_bo_10
theorem c2925_sub_16_eb_8 : boot2925 7 55 775125 1533168 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_16_bc_11
theorem c2925_sub_16_bh1_7 : (Nat.ble 71000000000 775125 || (boot2925 7 (53+2)) 775125 1533168) = true := or_right_true c2925_sub_16_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bh2_12_pl : PLift (powLoop 53 71000000000 (boot2925 7 (53+2)) 29 775125 1533168 28392 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bh2_12 : powLoop 53 71000000000 (boot2925 7 (53+2)) 29 775125 1533168 28392 = true := c2925_sub_16_bh2_12_pl.down
theorem c2925_sub_16_bp53_6 : powLoop 53 71000000000 (boot2925 7 (53+2)) 30 14625 28392 28392 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_16_bh1_7 c2925_sub_16_bh2_12
theorem c2925_sub_16_bo_5 : testOdd (bootStep2925 7 14625 28392) 1 53 = true := testOdd_one (or_right_true c2925_sub_16_bp53_6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_13_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 55 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_13 : testOdd (bootStep2925 7 14625 28392) 2 55 = true := c2925_sub_16_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_18_pl : PLift (testOdd (bootStep2925 6 862875 1703520) 60 61 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_18 : testOdd (bootStep2925 6 862875 1703520) 60 61 = true := c2925_sub_16_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_19_pl : PLift (testOdd (bootStep2925 6 862875 1703520) 105 181 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_19 : testOdd (bootStep2925 6 862875 1703520) 105 181 = true := c2925_sub_16_bo_19_pl.down
theorem c2925_sub_16_bc_20 : testOdd (bootStep2925 6 862875 1703520) 165 61 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bo_18 c2925_sub_16_bo_19
theorem c2925_sub_16_eb_17 : boot2925 7 61 862875 1703520 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_16_bc_20
theorem c2925_sub_16_bh1_16 : (Nat.ble 71000000000 862875 || (boot2925 7 (59+2)) 862875 1703520) = true := or_right_true c2925_sub_16_eb_17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bh2_21_pl : PLift (powLoop 59 71000000000 (boot2925 7 (59+2)) 29 862875 1703520 28392 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bh2_21 : powLoop 59 71000000000 (boot2925 7 (59+2)) 29 862875 1703520 28392 = true := c2925_sub_16_bh2_21_pl.down
theorem c2925_sub_16_bp59_15 : powLoop 59 71000000000 (boot2925 7 (59+2)) 30 14625 28392 28392 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_16_bh1_16 c2925_sub_16_bh2_21
theorem c2925_sub_16_bo_14 : testOdd (bootStep2925 7 14625 28392) 1 59 = true := testOdd_one (or_right_true c2925_sub_16_bp59_15)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_26_pl : PLift (testOdd (bootStep2925 6 892125 1760304) 65 63 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_26 : testOdd (bootStep2925 6 892125 1760304) 65 63 = true := c2925_sub_16_bo_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_27_pl : PLift (testOdd (bootStep2925 6 892125 1760304) 91 193 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_27 : testOdd (bootStep2925 6 892125 1760304) 91 193 = true := c2925_sub_16_bo_27_pl.down
theorem c2925_sub_16_bc_28 : testOdd (bootStep2925 6 892125 1760304) 156 63 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bo_26 c2925_sub_16_bo_27
theorem c2925_sub_16_eb_25 : boot2925 7 63 892125 1760304 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_16_bc_28
theorem c2925_sub_16_bh1_24 : (Nat.ble 71000000000 892125 || (boot2925 7 (61+2)) 892125 1760304) = true := or_right_true c2925_sub_16_eb_25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bh2_29_pl : PLift (powLoop 61 71000000000 (boot2925 7 (61+2)) 29 892125 1760304 28392 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bh2_29 : powLoop 61 71000000000 (boot2925 7 (61+2)) 29 892125 1760304 28392 = true := c2925_sub_16_bh2_29_pl.down
theorem c2925_sub_16_bp61_23 : powLoop 61 71000000000 (boot2925 7 (61+2)) 30 14625 28392 28392 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_16_bh1_24 c2925_sub_16_bh2_29
theorem c2925_sub_16_bo_22 : testOdd (bootStep2925 7 14625 28392) 1 61 = true := testOdd_one (or_right_true c2925_sub_16_bp61_23)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_30_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 63 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_30 : testOdd (bootStep2925 7 14625 28392) 2 63 = true := c2925_sub_16_bo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_35_pl : PLift (testOdd (bootStep2925 6 979875 1930656) 55 69 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_35 : testOdd (bootStep2925 6 979875 1930656) 55 69 = true := c2925_sub_16_bo_35_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_36_pl : PLift (testOdd (bootStep2925 6 979875 1930656) 81 179 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_36 : testOdd (bootStep2925 6 979875 1930656) 81 179 = true := c2925_sub_16_bo_36_pl.down
theorem c2925_sub_16_bc_37 : testOdd (bootStep2925 6 979875 1930656) 136 69 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bo_35 c2925_sub_16_bo_36
theorem c2925_sub_16_eb_34 : boot2925 7 69 979875 1930656 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_16_bc_37
theorem c2925_sub_16_bh1_33 : (Nat.ble 71000000000 979875 || (boot2925 7 (67+2)) 979875 1930656) = true := or_right_true c2925_sub_16_eb_34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bh2_38_pl : PLift (powLoop 67 71000000000 (boot2925 7 (67+2)) 29 979875 1930656 28392 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bh2_38 : powLoop 67 71000000000 (boot2925 7 (67+2)) 29 979875 1930656 28392 = true := c2925_sub_16_bh2_38_pl.down
theorem c2925_sub_16_bp67_32 : powLoop 67 71000000000 (boot2925 7 (67+2)) 30 14625 28392 28392 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_sub_16_bh1_33 c2925_sub_16_bh2_38
theorem c2925_sub_16_bo_31 : testOdd (bootStep2925 7 14625 28392) 1 67 = true := testOdd_one (or_right_true c2925_sub_16_bp67_32)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_39_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 69 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_39 : testOdd (bootStep2925 7 14625 28392) 2 69 = true := c2925_sub_16_bo_39_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_40_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 73 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_40 : testOdd (bootStep2925 7 14625 28392) 2 73 = true := c2925_sub_16_bo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_41_pl : PLift (testOdd (bootStep2925 7 14625 28392) 1 77 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_41 : testOdd (bootStep2925 7 14625 28392) 1 77 = true := c2925_sub_16_bo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_42_pl : PLift (testOdd (bootStep2925 7 14625 28392) 2 79 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_42 : testOdd (bootStep2925 7 14625 28392) 2 79 = true := c2925_sub_16_bo_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_43_pl : PLift (testOdd (bootStep2925 7 14625 28392) 3 83 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_43 : testOdd (bootStep2925 7 14625 28392) 3 83 = true := c2925_sub_16_bo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_44_pl : PLift (testOdd (bootStep2925 7 14625 28392) 4 89 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_44 : testOdd (bootStep2925 7 14625 28392) 4 89 = true := c2925_sub_16_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_45_pl : PLift (testOdd (bootStep2925 7 14625 28392) 5 97 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_45 : testOdd (bootStep2925 7 14625 28392) 5 97 = true := c2925_sub_16_bo_45_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_46_pl : PLift (testOdd (bootStep2925 7 14625 28392) 28 107 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_46 : testOdd (bootStep2925 7 14625 28392) 28 107 = true := c2925_sub_16_bo_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_16_bo_47_pl : PLift (testOdd (bootStep2925 7 14625 28392) 41 163 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_16_bo_47 : testOdd (bootStep2925 7 14625 28392) 41 163 = true := c2925_sub_16_bo_47_pl.down
theorem c2925_sub_16_bc_48 : testOdd (bootStep2925 7 14625 28392) 15 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bo_1 c2925_sub_16_bo_2
theorem c2925_sub_16_bc_49 : testOdd (bootStep2925 7 14625 28392) 16 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_48 c2925_sub_16_bo_3
theorem c2925_sub_16_bc_50 : testOdd (bootStep2925 7 14625 28392) 18 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_49 c2925_sub_16_bo_4
theorem c2925_sub_16_bc_51 : testOdd (bootStep2925 7 14625 28392) 19 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_50 c2925_sub_16_bo_5
theorem c2925_sub_16_bc_52 : testOdd (bootStep2925 7 14625 28392) 21 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_51 c2925_sub_16_bo_13
theorem c2925_sub_16_bc_53 : testOdd (bootStep2925 7 14625 28392) 22 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_52 c2925_sub_16_bo_14
theorem c2925_sub_16_bc_54 : testOdd (bootStep2925 7 14625 28392) 23 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_53 c2925_sub_16_bo_22
theorem c2925_sub_16_bc_55 : testOdd (bootStep2925 7 14625 28392) 25 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_54 c2925_sub_16_bo_30
theorem c2925_sub_16_bc_56 : testOdd (bootStep2925 7 14625 28392) 26 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_55 c2925_sub_16_bo_31
theorem c2925_sub_16_bc_57 : testOdd (bootStep2925 7 14625 28392) 28 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_56 c2925_sub_16_bo_39
theorem c2925_sub_16_bc_58 : testOdd (bootStep2925 7 14625 28392) 30 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_57 c2925_sub_16_bo_40
theorem c2925_sub_16_bc_59 : testOdd (bootStep2925 7 14625 28392) 31 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_58 c2925_sub_16_bo_41
theorem c2925_sub_16_bc_60 : testOdd (bootStep2925 7 14625 28392) 33 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_59 c2925_sub_16_bo_42
theorem c2925_sub_16_bc_61 : testOdd (bootStep2925 7 14625 28392) 36 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_60 c2925_sub_16_bo_43
theorem c2925_sub_16_bc_62 : testOdd (bootStep2925 7 14625 28392) 40 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_61 c2925_sub_16_bo_44
theorem c2925_sub_16_bc_63 : testOdd (bootStep2925 7 14625 28392) 45 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_62 c2925_sub_16_bo_45
theorem c2925_sub_16_bc_64 : testOdd (bootStep2925 7 14625 28392) 73 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_63 c2925_sub_16_bo_46
theorem c2925_sub_16_bc_65 : testOdd (bootStep2925 7 14625 28392) 114 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_16_bc_64 c2925_sub_16_bo_47
theorem c2925_eb_15 : boot2925 8 17 14625 28392 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_16_bc_65
theorem c2925_h1_14 : (Nat.ble 71000000000 14625 || (boot2925 8 17) 14625 28392) = true := or_right_true c2925_eb_15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_20_bo_1_pl : PLift (testOdd (bootStep2925 7 190125 371124) 18 17 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_20_bo_1 : testOdd (bootStep2925 7 190125 371124) 18 17 = true := c2925_sub_20_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_20_bo_2_pl : PLift (testOdd (bootStep2925 7 190125 371124) 100 53 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_20_bo_2 : testOdd (bootStep2925 7 190125 371124) 100 53 = true := c2925_sub_20_bo_2_pl.down
theorem c2925_sub_20_bc_3 : testOdd (bootStep2925 7 190125 371124) 118 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_20_bo_1 c2925_sub_20_bo_2
theorem c2925_eb_19 : boot2925 8 17 190125 371124 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_20_bc_3
theorem c2925_h1_18 : (Nat.ble 71000000000 190125 || (boot2925 8 17) 190125 371124) = true := or_right_true c2925_eb_19
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_h2_21_pl : PLift (powLoop 13 71000000000 (boot2925 8 17) 28 190125 371124 2028 = true) := ⟨by decide +kernel⟩
theorem c2925_h2_21 : powLoop 13 71000000000 (boot2925 8 17) 28 190125 371124 2028 = true := c2925_h2_21_pl.down
theorem c2925_h2_17 : powLoop 13 71000000000 (boot2925 8 17) 29 14625 28392 2028 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_18 c2925_h2_21
theorem c2925_p13_13 : powLoop 13 71000000000 (boot2925 8 17) 30 1125 2028 2028 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_14 c2925_h2_17
theorem c2925_p5h1_12 : (Nat.ble 71000000000 1125 || scanBoot2925_13 1125 2028) = true := or_right_true c2925_p13_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_27_bo_1_pl : PLift (testOdd (bootStep2925 7 73125 142142) 25 17 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_27_bo_1 : testOdd (bootStep2925 7 73125 142142) 25 17 = true := c2925_sub_27_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_27_bo_2_pl : PLift (testOdd (bootStep2925 7 73125 142142) 75 67 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_27_bo_2 : testOdd (bootStep2925 7 73125 142142) 75 67 = true := c2925_sub_27_bo_2_pl.down
theorem c2925_sub_27_bc_3 : testOdd (bootStep2925 7 73125 142142) 100 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_27_bo_1 c2925_sub_27_bo_2
theorem c2925_eb_26 : boot2925 8 17 73125 142142 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_27_bc_3
theorem c2925_h1_25 : (Nat.ble 71000000000 73125 || (boot2925 8 17) 73125 142142) = true := or_right_true c2925_eb_26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_31_bo_1_pl : PLift (testOdd (bootStep2925 7 950625 1857999) 70 17 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_31_bo_1 : testOdd (bootStep2925 7 950625 1857999) 70 17 = true := c2925_sub_31_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_sub_31_bo_2_pl : PLift (testOdd (bootStep2925 7 950625 1857999) 54 157 = true) := ⟨by decide +kernel⟩
theorem c2925_sub_31_bo_2 : testOdd (bootStep2925 7 950625 1857999) 54 157 = true := c2925_sub_31_bo_2_pl.down
theorem c2925_sub_31_bc_3 : testOdd (bootStep2925 7 950625 1857999) 124 17 = true := testOdd_split_eq (by decide) (by decide) c2925_sub_31_bo_1 c2925_sub_31_bo_2
theorem c2925_eb_30 : boot2925 8 17 950625 1857999 = true := boot2925_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c2925_sub_31_bc_3
theorem c2925_h1_29 : (Nat.ble 71000000000 950625 || (boot2925 8 17) 950625 1857999) = true := or_right_true c2925_eb_30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_h2_32_pl : PLift (powLoop 13 71000000000 (boot2925 8 17) 28 950625 1857999 10153 = true) := ⟨by decide +kernel⟩
theorem c2925_h2_32 : powLoop 13 71000000000 (boot2925 8 17) 28 950625 1857999 10153 = true := c2925_h2_32_pl.down
theorem c2925_h2_28 : powLoop 13 71000000000 (boot2925 8 17) 29 73125 142142 10153 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_29 c2925_h2_32
theorem c2925_p13_24 : powLoop 13 71000000000 (boot2925 8 17) 30 5625 10153 10153 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_25 c2925_h2_28
theorem c2925_p5h1_23 : (Nat.ble 71000000000 5625 || scanBoot2925_13 5625 10153) = true := or_right_true c2925_p13_24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_h1_36_pl : PLift ((Nat.ble 71000000000 365625 || (boot2925 8 17) 365625 710892) = true) := ⟨by decide +kernel⟩
theorem c2925_h1_36 : (Nat.ble 71000000000 365625 || (boot2925 8 17) 365625 710892) = true := c2925_h1_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_h2_37_pl : PLift (powLoop 13 71000000000 (boot2925 8 17) 29 365625 710892 50778 = true) := ⟨by decide +kernel⟩
theorem c2925_h2_37 : powLoop 13 71000000000 (boot2925 8 17) 29 365625 710892 50778 = true := c2925_h2_37_pl.down
theorem c2925_p13_35 : powLoop 13 71000000000 (boot2925 8 17) 30 28125 50778 50778 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_h1_36 c2925_h2_37
theorem c2925_p5h1_34 : (Nat.ble 71000000000 28125 || scanBoot2925_13 28125 50778) = true := or_right_true c2925_p13_35
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_p5h1_39_pl : PLift ((Nat.ble 71000000000 140625 || scanBoot2925_13 140625 253903) = true) := ⟨by decide +kernel⟩
theorem c2925_p5h1_39 : (Nat.ble 71000000000 140625 || scanBoot2925_13 140625 253903) = true := c2925_p5h1_39_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c2925_p5h2_40_pl : PLift (powLoop 5 71000000000 scanBoot2925_13 9 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem c2925_p5h2_40 : powLoop 5 71000000000 scanBoot2925_13 9 140625 253903 13 = true := c2925_p5h2_40_pl.down
theorem c2925_p5h2_38 : powLoop 5 71000000000 scanBoot2925_13 10 28125 50778 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_p5h1_39 c2925_p5h2_40
theorem c2925_p5h2_33 : powLoop 5 71000000000 scanBoot2925_13 11 5625 10153 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_p5h1_34 c2925_p5h2_38
theorem c2925_p5h2_22 : powLoop 5 71000000000 scanBoot2925_13 12 1125 2028 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_p5h1_23 c2925_p5h2_33
theorem c2925_p5h2_11 : powLoop 5 71000000000 scanBoot2925_13 13 225 403 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_p5h1_12 c2925_p5h2_22
theorem cert_boot2925 : powLoop 5 71000000000 scanBoot2925_13 14 45 78 13 = true := powLoop_split_eq (by decide) (by decide) (by decide) c2925_p5h1_1 c2925_p5h2_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_5_pl : PLift (testOdd (bootStep7605 6 129285 256932) 77 19 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_5 : testOdd (bootStep7605 6 129285 256932) 77 19 = true := c7605_sub_3_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_6_pl : PLift (testOdd (bootStep7605 6 129285 256932) 12 173 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_6 : testOdd (bootStep7605 6 129285 256932) 12 173 = true := c7605_sub_3_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_7_pl : PLift (testOdd (bootStep7605 6 129285 256932) 21 197 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_7 : testOdd (bootStep7605 6 129285 256932) 21 197 = true := c7605_sub_3_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_8_pl : PLift (testOdd (bootStep7605 6 129285 256932) 34 239 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_8 : testOdd (bootStep7605 6 129285 256932) 34 239 = true := c7605_sub_3_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_9_pl : PLift (testOdd (bootStep7605 6 129285 256932) 56 307 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_9 : testOdd (bootStep7605 6 129285 256932) 56 307 = true := c7605_sub_3_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_10_pl : PLift (testOdd (bootStep7605 6 129285 256932) 112 419 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_10 : testOdd (bootStep7605 6 129285 256932) 112 419 = true := c7605_sub_3_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_11_pl : PLift (testOdd (bootStep7605 6 129285 256932) 74 643 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_11 : testOdd (bootStep7605 6 129285 256932) 74 643 = true := c7605_sub_3_bo_11_pl.down
theorem c7605_sub_3_bc_12 : testOdd (bootStep7605 6 129285 256932) 89 19 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bo_5 c7605_sub_3_bo_6
theorem c7605_sub_3_bc_13 : testOdd (bootStep7605 6 129285 256932) 110 19 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_12 c7605_sub_3_bo_7
theorem c7605_sub_3_bc_14 : testOdd (bootStep7605 6 129285 256932) 144 19 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_13 c7605_sub_3_bo_8
theorem c7605_sub_3_bc_15 : testOdd (bootStep7605 6 129285 256932) 200 19 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_14 c7605_sub_3_bo_9
theorem c7605_sub_3_bc_16 : testOdd (bootStep7605 6 129285 256932) 312 19 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_15 c7605_sub_3_bo_10
theorem c7605_sub_3_bc_17 : testOdd (bootStep7605 6 129285 256932) 386 19 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_16 c7605_sub_3_bo_11
theorem c7605_sub_3_eb_4 : boot7605 7 19 129285 256932 = true := boot7605_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c7605_sub_3_bc_17
theorem c7605_sub_3_bh1_3 : (Nat.ble 90000000000 129285 || (boot7605 7 (17+2)) 129285 256932) = true := or_right_true c7605_sub_3_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bh2_18_pl : PLift (powLoop 17 90000000000 (boot7605 7 (17+2)) 29 129285 256932 14274 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bh2_18 : powLoop 17 90000000000 (boot7605 7 (17+2)) 29 129285 256932 14274 = true := c7605_sub_3_bh2_18_pl.down
theorem c7605_sub_3_bp17_2 : powLoop 17 90000000000 (boot7605 7 (17+2)) 30 7605 14274 14274 = true := powLoop_split_eq (by decide) (by decide) (by decide) c7605_sub_3_bh1_3 c7605_sub_3_bh2_18
theorem c7605_sub_3_bo_1 : testOdd (bootStep7605 7 7605 14274) 1 17 = true := testOdd_one (or_right_true c7605_sub_3_bp17_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_23_pl : PLift (testOdd (bootStep7605 6 144495 285480) 38 21 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_23 : testOdd (bootStep7605 6 144495 285480) 38 21 = true := c7605_sub_3_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_24_pl : PLift (testOdd (bootStep7605 6 144495 285480) 35 97 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_24 : testOdd (bootStep7605 6 144495 285480) 35 97 = true := c7605_sub_3_bo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_25_pl : PLift (testOdd (bootStep7605 6 144495 285480) 166 167 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_25 : testOdd (bootStep7605 6 144495 285480) 166 167 = true := c7605_sub_3_bo_25_pl.down
theorem c7605_sub_3_bc_26 : testOdd (bootStep7605 6 144495 285480) 73 21 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bo_23 c7605_sub_3_bo_24
theorem c7605_sub_3_bc_27 : testOdd (bootStep7605 6 144495 285480) 239 21 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_26 c7605_sub_3_bo_25
theorem c7605_sub_3_eb_22 : boot7605 7 21 144495 285480 = true := boot7605_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c7605_sub_3_bc_27
theorem c7605_sub_3_bh1_21 : (Nat.ble 90000000000 144495 || (boot7605 7 (19+2)) 144495 285480) = true := or_right_true c7605_sub_3_eb_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bh2_28_pl : PLift (powLoop 19 90000000000 (boot7605 7 (19+2)) 29 144495 285480 14274 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bh2_28 : powLoop 19 90000000000 (boot7605 7 (19+2)) 29 144495 285480 14274 = true := c7605_sub_3_bh2_28_pl.down
theorem c7605_sub_3_bp19_20 : powLoop 19 90000000000 (boot7605 7 (19+2)) 30 7605 14274 14274 = true := powLoop_split_eq (by decide) (by decide) (by decide) c7605_sub_3_bh1_21 c7605_sub_3_bh2_28
theorem c7605_sub_3_bo_19 : testOdd (bootStep7605 7 7605 14274) 1 19 = true := testOdd_one (or_right_true c7605_sub_3_bp19_20)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_29_pl : PLift (testOdd (bootStep7605 7 7605 14274) 1 21 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_29 : testOdd (bootStep7605 7 7605 14274) 1 21 = true := c7605_sub_3_bo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_34_pl : PLift (testOdd (bootStep7605 6 174915 342576) 39 25 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_34 : testOdd (bootStep7605 6 174915 342576) 39 25 = true := c7605_sub_3_bo_34_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_35_pl : PLift (testOdd (bootStep7605 6 174915 342576) 96 103 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_35 : testOdd (bootStep7605 6 174915 342576) 96 103 = true := c7605_sub_3_bo_35_pl.down
theorem c7605_sub_3_bc_36 : testOdd (bootStep7605 6 174915 342576) 135 25 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bo_34 c7605_sub_3_bo_35
theorem c7605_sub_3_eb_33 : boot7605 7 25 174915 342576 = true := boot7605_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c7605_sub_3_bc_36
theorem c7605_sub_3_bh1_32 : (Nat.ble 90000000000 174915 || (boot7605 7 (23+2)) 174915 342576) = true := or_right_true c7605_sub_3_eb_33
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bh2_37_pl : PLift (powLoop 23 90000000000 (boot7605 7 (23+2)) 29 174915 342576 14274 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bh2_37 : powLoop 23 90000000000 (boot7605 7 (23+2)) 29 174915 342576 14274 = true := c7605_sub_3_bh2_37_pl.down
theorem c7605_sub_3_bp23_31 : powLoop 23 90000000000 (boot7605 7 (23+2)) 30 7605 14274 14274 = true := powLoop_split_eq (by decide) (by decide) (by decide) c7605_sub_3_bh1_32 c7605_sub_3_bh2_37
theorem c7605_sub_3_bo_30 : testOdd (bootStep7605 7 7605 14274) 1 23 = true := testOdd_one (or_right_true c7605_sub_3_bp23_31)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_38_pl : PLift (testOdd (bootStep7605 7 7605 14274) 2 25 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_38 : testOdd (bootStep7605 7 7605 14274) 2 25 = true := c7605_sub_3_bo_38_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bh1_41_pl : PLift ((Nat.ble 90000000000 220545 || (boot7605 7 (29+2)) 220545 428220) = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bh1_41 : (Nat.ble 90000000000 220545 || (boot7605 7 (29+2)) 220545 428220) = true := c7605_sub_3_bh1_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bh2_42_pl : PLift (powLoop 29 90000000000 (boot7605 7 (29+2)) 29 220545 428220 14274 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bh2_42 : powLoop 29 90000000000 (boot7605 7 (29+2)) 29 220545 428220 14274 = true := c7605_sub_3_bh2_42_pl.down
theorem c7605_sub_3_bp29_40 : powLoop 29 90000000000 (boot7605 7 (29+2)) 30 7605 14274 14274 = true := powLoop_split_eq (by decide) (by decide) (by decide) c7605_sub_3_bh1_41 c7605_sub_3_bh2_42
theorem c7605_sub_3_bo_39 : testOdd (bootStep7605 7 7605 14274) 1 29 = true := testOdd_one (or_right_true c7605_sub_3_bp29_40)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_43_pl : PLift (testOdd (bootStep7605 7 7605 14274) 3 31 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_43 : testOdd (bootStep7605 7 7605 14274) 3 31 = true := c7605_sub_3_bo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_44_pl : PLift (testOdd (bootStep7605 7 7605 14274) 2 37 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_44 : testOdd (bootStep7605 7 7605 14274) 2 37 = true := c7605_sub_3_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_45_pl : PLift (testOdd (bootStep7605 7 7605 14274) 3 41 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_45 : testOdd (bootStep7605 7 7605 14274) 3 41 = true := c7605_sub_3_bo_45_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_46_pl : PLift (testOdd (bootStep7605 7 7605 14274) 7 47 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_46 : testOdd (bootStep7605 7 7605 14274) 7 47 = true := c7605_sub_3_bo_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_3_bo_47_pl : PLift (testOdd (bootStep7605 7 7605 14274) 38 61 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_3_bo_47 : testOdd (bootStep7605 7 7605 14274) 38 61 = true := c7605_sub_3_bo_47_pl.down
theorem c7605_sub_3_bc_48 : testOdd (bootStep7605 7 7605 14274) 2 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bo_1 c7605_sub_3_bo_19
theorem c7605_sub_3_bc_49 : testOdd (bootStep7605 7 7605 14274) 3 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_48 c7605_sub_3_bo_29
theorem c7605_sub_3_bc_50 : testOdd (bootStep7605 7 7605 14274) 4 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_49 c7605_sub_3_bo_30
theorem c7605_sub_3_bc_51 : testOdd (bootStep7605 7 7605 14274) 6 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_50 c7605_sub_3_bo_38
theorem c7605_sub_3_bc_52 : testOdd (bootStep7605 7 7605 14274) 7 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_51 c7605_sub_3_bo_39
theorem c7605_sub_3_bc_53 : testOdd (bootStep7605 7 7605 14274) 10 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_52 c7605_sub_3_bo_43
theorem c7605_sub_3_bc_54 : testOdd (bootStep7605 7 7605 14274) 12 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_53 c7605_sub_3_bo_44
theorem c7605_sub_3_bc_55 : testOdd (bootStep7605 7 7605 14274) 15 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_54 c7605_sub_3_bo_45
theorem c7605_sub_3_bc_56 : testOdd (bootStep7605 7 7605 14274) 22 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_55 c7605_sub_3_bo_46
theorem c7605_sub_3_bc_57 : testOdd (bootStep7605 7 7605 14274) 60 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_3_bc_56 c7605_sub_3_bo_47
theorem c7605_eb_2 : boot7605 8 17 7605 14274 = true := boot7605_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c7605_sub_3_bc_57
theorem c7605_h1_1 : (Nat.ble 90000000000 7605 || (boot7605 8 17) 7605 14274) = true := or_right_true c7605_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_7_bo_1_pl : PLift (testOdd (bootStep7605 7 98865 185640) 3 17 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_7_bo_1 : testOdd (bootStep7605 7 98865 185640) 3 17 = true := c7605_sub_7_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_7_bo_2_pl : PLift (testOdd (bootStep7605 7 98865 185640) 3 23 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_7_bo_2 : testOdd (bootStep7605 7 98865 185640) 3 23 = true := c7605_sub_7_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_7_bo_3_pl : PLift (testOdd (bootStep7605 7 98865 185640) 1 29 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_7_bo_3 : testOdd (bootStep7605 7 98865 185640) 1 29 = true := c7605_sub_7_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_7_bo_4_pl : PLift (testOdd (bootStep7605 7 98865 185640) 5 31 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_7_bo_4 : testOdd (bootStep7605 7 98865 185640) 5 31 = true := c7605_sub_7_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_7_bo_5_pl : PLift (testOdd (bootStep7605 7 98865 185640) 6 41 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_7_bo_5 : testOdd (bootStep7605 7 98865 185640) 6 41 = true := c7605_sub_7_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_sub_7_bo_6_pl : PLift (testOdd (bootStep7605 7 98865 185640) 33 53 = true) := ⟨by decide +kernel⟩
theorem c7605_sub_7_bo_6 : testOdd (bootStep7605 7 98865 185640) 33 53 = true := c7605_sub_7_bo_6_pl.down
theorem c7605_sub_7_bc_7 : testOdd (bootStep7605 7 98865 185640) 6 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_7_bo_1 c7605_sub_7_bo_2
theorem c7605_sub_7_bc_8 : testOdd (bootStep7605 7 98865 185640) 7 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_7_bc_7 c7605_sub_7_bo_3
theorem c7605_sub_7_bc_9 : testOdd (bootStep7605 7 98865 185640) 12 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_7_bc_8 c7605_sub_7_bo_4
theorem c7605_sub_7_bc_10 : testOdd (bootStep7605 7 98865 185640) 18 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_7_bc_9 c7605_sub_7_bo_5
theorem c7605_sub_7_bc_11 : testOdd (bootStep7605 7 98865 185640) 51 17 = true := testOdd_split_eq (by decide) (by decide) c7605_sub_7_bc_10 c7605_sub_7_bo_6
theorem c7605_eb_6 : boot7605 8 17 98865 185640 = true := boot7605_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c7605_sub_7_bc_11
theorem c7605_h1_5 : (Nat.ble 90000000000 98865 || (boot7605 8 17) 98865 185640) = true := or_right_true c7605_eb_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c7605_h2_8_pl : PLift (powLoop 13 90000000000 (boot7605 8 17) 8 98865 185640 78 = true) := ⟨by decide +kernel⟩
theorem c7605_h2_8 : powLoop 13 90000000000 (boot7605 8 17) 8 98865 185640 78 = true := c7605_h2_8_pl.down
theorem c7605_h2_4 : powLoop 13 90000000000 (boot7605 8 17) 9 7605 14274 78 = true := powLoop_split_eq (by decide) (by decide) (by decide) c7605_h1_5 c7605_h2_8
theorem cert_boot7605 : powLoop 13 90000000000 (boot7605 8 17) 10 585 1092 78 = true := powLoop_split_eq (by decide) (by decide) (by decide) c7605_h1_1 c7605_h2_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_5_bo_1_pl : PLift (testOdd (bootStep585 7 9945 19656) 39 19 = true) := ⟨by decide +kernel⟩
theorem c585_sub_5_bo_1 : testOdd (bootStep585 7 9945 19656) 39 19 = true := c585_sub_5_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_5_bo_2_pl : PLift (testOdd (bootStep585 7 9945 19656) 8 97 = true) := ⟨by decide +kernel⟩
theorem c585_sub_5_bo_2 : testOdd (bootStep585 7 9945 19656) 8 97 = true := c585_sub_5_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_5_bo_3_pl : PLift (testOdd (bootStep585 7 9945 19656) 22 113 = true) := ⟨by decide +kernel⟩
theorem c585_sub_5_bo_3 : testOdd (bootStep585 7 9945 19656) 22 113 = true := c585_sub_5_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_5_bo_4_pl : PLift (testOdd (bootStep585 7 9945 19656) 36 157 = true) := ⟨by decide +kernel⟩
theorem c585_sub_5_bo_4 : testOdd (bootStep585 7 9945 19656) 36 157 = true := c585_sub_5_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_5_bo_5_pl : PLift (testOdd (bootStep585 7 9945 19656) 144 229 = true) := ⟨by decide +kernel⟩
theorem c585_sub_5_bo_5 : testOdd (bootStep585 7 9945 19656) 144 229 = true := c585_sub_5_bo_5_pl.down
theorem c585_sub_5_bc_6 : testOdd (bootStep585 7 9945 19656) 47 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_5_bo_1 c585_sub_5_bo_2
theorem c585_sub_5_bc_7 : testOdd (bootStep585 7 9945 19656) 69 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_5_bc_6 c585_sub_5_bo_3
theorem c585_sub_5_bc_8 : testOdd (bootStep585 7 9945 19656) 105 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_5_bc_7 c585_sub_5_bo_4
theorem c585_sub_5_bc_9 : testOdd (bootStep585 7 9945 19656) 249 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_5_bc_8 c585_sub_5_bo_5
theorem c585_eb_4 : boot585 8 19 9945 19656 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_5_bc_9
theorem c585_h1_3 : (Nat.ble 90000000000 9945 || (boot585 8 (17+2)) 9945 19656) = true := or_right_true c585_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_9_bo_1_pl : PLift (testOdd (bootStep585 7 169065 335244) 66 19 = true) := ⟨by decide +kernel⟩
theorem c585_sub_9_bo_1 : testOdd (bootStep585 7 169065 335244) 66 19 = true := c585_sub_9_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_9_bo_2_pl : PLift (testOdd (bootStep585 7 169065 335244) 30 151 = true) := ⟨by decide +kernel⟩
theorem c585_sub_9_bo_2 : testOdd (bootStep585 7 169065 335244) 30 151 = true := c585_sub_9_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_9_bo_3_pl : PLift (testOdd (bootStep585 7 169065 335244) 74 211 = true) := ⟨by decide +kernel⟩
theorem c585_sub_9_bo_3 : testOdd (bootStep585 7 169065 335244) 74 211 = true := c585_sub_9_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_9_bo_4_pl : PLift (testOdd (bootStep585 7 169065 335244) 116 359 = true) := ⟨by decide +kernel⟩
theorem c585_sub_9_bo_4 : testOdd (bootStep585 7 169065 335244) 116 359 = true := c585_sub_9_bo_4_pl.down
theorem c585_sub_9_bc_5 : testOdd (bootStep585 7 169065 335244) 96 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_9_bo_1 c585_sub_9_bo_2
theorem c585_sub_9_bc_6 : testOdd (bootStep585 7 169065 335244) 170 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_9_bc_5 c585_sub_9_bo_3
theorem c585_sub_9_bc_7 : testOdd (bootStep585 7 169065 335244) 286 19 = true := testOdd_split_eq (by decide) (by decide) c585_sub_9_bc_6 c585_sub_9_bo_4
theorem c585_eb_8 : boot585 8 19 169065 335244 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_9_bc_7
theorem c585_h1_7 : (Nat.ble 90000000000 169065 || (boot585 8 (17+2)) 169065 335244) = true := or_right_true c585_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_10_pl : PLift (powLoop 17 90000000000 (boot585 8 (17+2)) 28 169065 335244 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_10 : powLoop 17 90000000000 (boot585 8 (17+2)) 28 169065 335244 1092 = true := c585_h2_10_pl.down
theorem c585_h2_6 : powLoop 17 90000000000 (boot585 8 (17+2)) 29 9945 19656 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_7 c585_h2_10
theorem c585_p17_2 : powLoop 17 90000000000 (boot585 8 (17+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_3 c585_h2_6
theorem c585_o_1 : testOdd scanStep585 1 17 = true := testOdd_one (or_right_true c585_p17_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_1_pl : PLift (testOdd (bootStep585 7 11115 21840) 23 21 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_1 : testOdd (bootStep585 7 11115 21840) 23 21 = true := c585_sub_15_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_2_pl : PLift (testOdd (bootStep585 7 11115 21840) 5 67 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_2 : testOdd (bootStep585 7 11115 21840) 5 67 = true := c585_sub_15_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_3_pl : PLift (testOdd (bootStep585 7 11115 21840) 3 77 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_3 : testOdd (bootStep585 7 11115 21840) 3 77 = true := c585_sub_15_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_4_pl : PLift (testOdd (bootStep585 7 11115 21840) 4 83 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_4 : testOdd (bootStep585 7 11115 21840) 4 83 = true := c585_sub_15_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_5_pl : PLift (testOdd (bootStep585 7 11115 21840) 3 91 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_5 : testOdd (bootStep585 7 11115 21840) 3 91 = true := c585_sub_15_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_6_pl : PLift (testOdd (bootStep585 7 11115 21840) 2 97 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_6 : testOdd (bootStep585 7 11115 21840) 2 97 = true := c585_sub_15_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_7_pl : PLift (testOdd (bootStep585 7 11115 21840) 1 101 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_7 : testOdd (bootStep585 7 11115 21840) 1 101 = true := c585_sub_15_bo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_8_pl : PLift (testOdd (bootStep585 7 11115 21840) 2 103 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_8 : testOdd (bootStep585 7 11115 21840) 2 103 = true := c585_sub_15_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_9_pl : PLift (testOdd (bootStep585 7 11115 21840) 1 107 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_9 : testOdd (bootStep585 7 11115 21840) 1 107 = true := c585_sub_15_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_10_pl : PLift (testOdd (bootStep585 7 11115 21840) 9 109 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_10 : testOdd (bootStep585 7 11115 21840) 9 109 = true := c585_sub_15_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_11_pl : PLift (testOdd (bootStep585 7 11115 21840) 6 127 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_11 : testOdd (bootStep585 7 11115 21840) 6 127 = true := c585_sub_15_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_12_pl : PLift (testOdd (bootStep585 7 11115 21840) 27 139 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_12 : testOdd (bootStep585 7 11115 21840) 27 139 = true := c585_sub_15_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_15_bo_13_pl : PLift (testOdd (bootStep585 7 11115 21840) 78 193 = true) := ⟨by decide +kernel⟩
theorem c585_sub_15_bo_13 : testOdd (bootStep585 7 11115 21840) 78 193 = true := c585_sub_15_bo_13_pl.down
theorem c585_sub_15_bc_14 : testOdd (bootStep585 7 11115 21840) 28 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bo_1 c585_sub_15_bo_2
theorem c585_sub_15_bc_15 : testOdd (bootStep585 7 11115 21840) 31 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_14 c585_sub_15_bo_3
theorem c585_sub_15_bc_16 : testOdd (bootStep585 7 11115 21840) 35 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_15 c585_sub_15_bo_4
theorem c585_sub_15_bc_17 : testOdd (bootStep585 7 11115 21840) 38 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_16 c585_sub_15_bo_5
theorem c585_sub_15_bc_18 : testOdd (bootStep585 7 11115 21840) 40 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_17 c585_sub_15_bo_6
theorem c585_sub_15_bc_19 : testOdd (bootStep585 7 11115 21840) 41 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_18 c585_sub_15_bo_7
theorem c585_sub_15_bc_20 : testOdd (bootStep585 7 11115 21840) 43 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_19 c585_sub_15_bo_8
theorem c585_sub_15_bc_21 : testOdd (bootStep585 7 11115 21840) 44 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_20 c585_sub_15_bo_9
theorem c585_sub_15_bc_22 : testOdd (bootStep585 7 11115 21840) 53 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_21 c585_sub_15_bo_10
theorem c585_sub_15_bc_23 : testOdd (bootStep585 7 11115 21840) 59 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_22 c585_sub_15_bo_11
theorem c585_sub_15_bc_24 : testOdd (bootStep585 7 11115 21840) 86 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_23 c585_sub_15_bo_12
theorem c585_sub_15_bc_25 : testOdd (bootStep585 7 11115 21840) 164 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_15_bc_24 c585_sub_15_bo_13
theorem c585_eb_14 : boot585 8 21 11115 21840 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_15_bc_25
theorem c585_h1_13 : (Nat.ble 90000000000 11115 || (boot585 8 (19+2)) 11115 21840) = true := or_right_true c585_eb_14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_19_bo_1_pl : PLift (testOdd (bootStep585 7 211185 416052) 29 21 = true) := ⟨by decide +kernel⟩
theorem c585_sub_19_bo_1 : testOdd (bootStep585 7 211185 416052) 29 21 = true := c585_sub_19_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_19_bo_2_pl : PLift (testOdd (bootStep585 7 211185 416052) 56 79 = true) := ⟨by decide +kernel⟩
theorem c585_sub_19_bo_2 : testOdd (bootStep585 7 211185 416052) 56 79 = true := c585_sub_19_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_19_bo_3_pl : PLift (testOdd (bootStep585 7 211185 416052) 106 191 = true) := ⟨by decide +kernel⟩
theorem c585_sub_19_bo_3 : testOdd (bootStep585 7 211185 416052) 106 191 = true := c585_sub_19_bo_3_pl.down
theorem c585_sub_19_bc_4 : testOdd (bootStep585 7 211185 416052) 85 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_19_bo_1 c585_sub_19_bo_2
theorem c585_sub_19_bc_5 : testOdd (bootStep585 7 211185 416052) 191 21 = true := testOdd_split_eq (by decide) (by decide) c585_sub_19_bc_4 c585_sub_19_bo_3
theorem c585_eb_18 : boot585 8 21 211185 416052 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_19_bc_5
theorem c585_h1_17 : (Nat.ble 90000000000 211185 || (boot585 8 (19+2)) 211185 416052) = true := or_right_true c585_eb_18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_20_pl : PLift (powLoop 19 90000000000 (boot585 8 (19+2)) 28 211185 416052 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_20 : powLoop 19 90000000000 (boot585 8 (19+2)) 28 211185 416052 1092 = true := c585_h2_20_pl.down
theorem c585_h2_16 : powLoop 19 90000000000 (boot585 8 (19+2)) 29 11115 21840 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_17 c585_h2_20
theorem c585_p19_12 : powLoop 19 90000000000 (boot585 8 (19+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_13 c585_h2_16
theorem c585_o_11 : testOdd scanStep585 1 19 = true := testOdd_one (or_right_true c585_p19_12)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_21_pl : PLift (testOdd scanStep585 1 21 = true) := ⟨by decide +kernel⟩
theorem c585_o_21 : testOdd scanStep585 1 21 = true := c585_o_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_1_pl : PLift (testOdd (bootStep585 7 13455 26208) 11 25 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_1 : testOdd (bootStep585 7 13455 26208) 11 25 = true := c585_sub_26_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_2_pl : PLift (testOdd (bootStep585 7 13455 26208) 1 47 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_2 : testOdd (bootStep585 7 13455 26208) 1 47 = true := c585_sub_26_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_3_pl : PLift (testOdd (bootStep585 7 13455 26208) 2 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_3 : testOdd (bootStep585 7 13455 26208) 2 49 = true := c585_sub_26_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_8_pl : PLift (testOdd (bootStep585 6 713115 1415232) 114 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_8 : testOdd (bootStep585 6 713115 1415232) 114 55 = true := c585_sub_26_bo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_9_pl : PLift (testOdd (bootStep585 6 713115 1415232) 184 283 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_9 : testOdd (bootStep585 6 713115 1415232) 184 283 = true := c585_sub_26_bo_9_pl.down
theorem c585_sub_26_bc_10 : testOdd (bootStep585 6 713115 1415232) 298 55 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_8 c585_sub_26_bo_9
theorem c585_sub_26_eb_7 : boot585 7 55 713115 1415232 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_10
theorem c585_sub_26_bh1_6 : (Nat.ble 90000000000 713115 || (boot585 7 (53+2)) 713115 1415232) = true := or_right_true c585_sub_26_eb_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_11_pl : PLift (powLoop 53 90000000000 (boot585 7 (53+2)) 29 713115 1415232 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_11 : powLoop 53 90000000000 (boot585 7 (53+2)) 29 713115 1415232 26208 = true := c585_sub_26_bh2_11_pl.down
theorem c585_sub_26_bp53_5 : powLoop 53 90000000000 (boot585 7 (53+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_6 c585_sub_26_bh2_11
theorem c585_sub_26_bo_4 : testOdd (bootStep585 7 13455 26208) 1 53 = true := testOdd_one (or_right_true c585_sub_26_bp53_5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_12_pl : PLift (testOdd (bootStep585 7 13455 26208) 2 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_12 : testOdd (bootStep585 7 13455 26208) 2 55 = true := c585_sub_26_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_17_pl : PLift (testOdd (bootStep585 6 793845 1572480) 89 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_17 : testOdd (bootStep585 6 793845 1572480) 89 61 = true := c585_sub_26_bo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_18_pl : PLift (testOdd (bootStep585 6 793845 1572480) 143 239 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_18 : testOdd (bootStep585 6 793845 1572480) 143 239 = true := c585_sub_26_bo_18_pl.down
theorem c585_sub_26_bc_19 : testOdd (bootStep585 6 793845 1572480) 232 61 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_17 c585_sub_26_bo_18
theorem c585_sub_26_eb_16 : boot585 7 61 793845 1572480 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_19
theorem c585_sub_26_bh1_15 : (Nat.ble 90000000000 793845 || (boot585 7 (59+2)) 793845 1572480) = true := or_right_true c585_sub_26_eb_16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_20_pl : PLift (powLoop 59 90000000000 (boot585 7 (59+2)) 29 793845 1572480 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_20 : powLoop 59 90000000000 (boot585 7 (59+2)) 29 793845 1572480 26208 = true := c585_sub_26_bh2_20_pl.down
theorem c585_sub_26_bp59_14 : powLoop 59 90000000000 (boot585 7 (59+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_15 c585_sub_26_bh2_20
theorem c585_sub_26_bo_13 : testOdd (bootStep585 7 13455 26208) 1 59 = true := testOdd_one (or_right_true c585_sub_26_bp59_14)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_25_pl : PLift (testOdd (bootStep585 6 820755 1624896) 74 63 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_25 : testOdd (bootStep585 6 820755 1624896) 74 63 = true := c585_sub_26_bo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_26_pl : PLift (testOdd (bootStep585 6 820755 1624896) 142 211 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_26 : testOdd (bootStep585 6 820755 1624896) 142 211 = true := c585_sub_26_bo_26_pl.down
theorem c585_sub_26_bc_27 : testOdd (bootStep585 6 820755 1624896) 216 63 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_25 c585_sub_26_bo_26
theorem c585_sub_26_eb_24 : boot585 7 63 820755 1624896 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_27
theorem c585_sub_26_bh1_23 : (Nat.ble 90000000000 820755 || (boot585 7 (61+2)) 820755 1624896) = true := or_right_true c585_sub_26_eb_24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_28_pl : PLift (powLoop 61 90000000000 (boot585 7 (61+2)) 29 820755 1624896 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_28 : powLoop 61 90000000000 (boot585 7 (61+2)) 29 820755 1624896 26208 = true := c585_sub_26_bh2_28_pl.down
theorem c585_sub_26_bp61_22 : powLoop 61 90000000000 (boot585 7 (61+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_23 c585_sub_26_bh2_28
theorem c585_sub_26_bo_21 : testOdd (bootStep585 7 13455 26208) 1 61 = true := testOdd_one (or_right_true c585_sub_26_bp61_22)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_29_pl : PLift (testOdd (bootStep585 7 13455 26208) 2 63 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_29 : testOdd (bootStep585 7 13455 26208) 2 63 = true := c585_sub_26_bo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_34_pl : PLift (testOdd (bootStep585 6 901485 1782144) 61 69 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_34 : testOdd (bootStep585 6 901485 1782144) 61 69 = true := c585_sub_26_bo_34_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_35_pl : PLift (testOdd (bootStep585 6 901485 1782144) 122 191 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_35 : testOdd (bootStep585 6 901485 1782144) 122 191 = true := c585_sub_26_bo_35_pl.down
theorem c585_sub_26_bc_36 : testOdd (bootStep585 6 901485 1782144) 183 69 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_34 c585_sub_26_bo_35
theorem c585_sub_26_eb_33 : boot585 7 69 901485 1782144 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_36
theorem c585_sub_26_bh1_32 : (Nat.ble 90000000000 901485 || (boot585 7 (67+2)) 901485 1782144) = true := or_right_true c585_sub_26_eb_33
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_37_pl : PLift (powLoop 67 90000000000 (boot585 7 (67+2)) 29 901485 1782144 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_37 : powLoop 67 90000000000 (boot585 7 (67+2)) 29 901485 1782144 26208 = true := c585_sub_26_bh2_37_pl.down
theorem c585_sub_26_bp67_31 : powLoop 67 90000000000 (boot585 7 (67+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_32 c585_sub_26_bh2_37
theorem c585_sub_26_bo_30 : testOdd (bootStep585 7 13455 26208) 1 67 = true := testOdd_one (or_right_true c585_sub_26_bp67_31)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_38_pl : PLift (testOdd (bootStep585 7 13455 26208) 1 69 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_38 : testOdd (bootStep585 7 13455 26208) 1 69 = true := c585_sub_26_bo_38_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_43_pl : PLift (testOdd (bootStep585 6 955305 1886976) 54 73 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_43 : testOdd (bootStep585 6 955305 1886976) 54 73 = true := c585_sub_26_bo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_44_pl : PLift (testOdd (bootStep585 6 955305 1886976) 112 181 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_44 : testOdd (bootStep585 6 955305 1886976) 112 181 = true := c585_sub_26_bo_44_pl.down
theorem c585_sub_26_bc_45 : testOdd (bootStep585 6 955305 1886976) 166 73 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_43 c585_sub_26_bo_44
theorem c585_sub_26_eb_42 : boot585 7 73 955305 1886976 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_45
theorem c585_sub_26_bh1_41 : (Nat.ble 90000000000 955305 || (boot585 7 (71+2)) 955305 1886976) = true := or_right_true c585_sub_26_eb_42
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_46_pl : PLift (powLoop 71 90000000000 (boot585 7 (71+2)) 29 955305 1886976 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_46 : powLoop 71 90000000000 (boot585 7 (71+2)) 29 955305 1886976 26208 = true := c585_sub_26_bh2_46_pl.down
theorem c585_sub_26_bp71_40 : powLoop 71 90000000000 (boot585 7 (71+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_41 c585_sub_26_bh2_46
theorem c585_sub_26_bo_39 : testOdd (bootStep585 7 13455 26208) 1 71 = true := testOdd_one (or_right_true c585_sub_26_bp71_40)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_51_pl : PLift (testOdd (bootStep585 6 982215 1939392) 49 75 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_51 : testOdd (bootStep585 6 982215 1939392) 49 75 = true := c585_sub_26_bo_51_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_52_pl : PLift (testOdd (bootStep585 6 982215 1939392) 111 173 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_52 : testOdd (bootStep585 6 982215 1939392) 111 173 = true := c585_sub_26_bo_52_pl.down
theorem c585_sub_26_bc_53 : testOdd (bootStep585 6 982215 1939392) 160 75 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_51 c585_sub_26_bo_52
theorem c585_sub_26_eb_50 : boot585 7 75 982215 1939392 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_53
theorem c585_sub_26_bh1_49 : (Nat.ble 90000000000 982215 || (boot585 7 (73+2)) 982215 1939392) = true := or_right_true c585_sub_26_eb_50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_54_pl : PLift (powLoop 73 90000000000 (boot585 7 (73+2)) 29 982215 1939392 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_54 : powLoop 73 90000000000 (boot585 7 (73+2)) 29 982215 1939392 26208 = true := c585_sub_26_bh2_54_pl.down
theorem c585_sub_26_bp73_48 : powLoop 73 90000000000 (boot585 7 (73+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_49 c585_sub_26_bh2_54
theorem c585_sub_26_bo_47 : testOdd (bootStep585 7 13455 26208) 1 73 = true := testOdd_one (or_right_true c585_sub_26_bp73_48)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_55_pl : PLift (testOdd (bootStep585 7 13455 26208) 1 75 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_55 : testOdd (bootStep585 7 13455 26208) 1 75 = true := c585_sub_26_bo_55_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_60_pl : PLift (testOdd (bootStep585 6 1036035 2044224) 56 79 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_60 : testOdd (bootStep585 6 1036035 2044224) 56 79 = true := c585_sub_26_bo_60_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_61_pl : PLift (testOdd (bootStep585 6 1036035 2044224) 92 191 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_61 : testOdd (bootStep585 6 1036035 2044224) 92 191 = true := c585_sub_26_bo_61_pl.down
theorem c585_sub_26_bc_62 : testOdd (bootStep585 6 1036035 2044224) 148 79 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_60 c585_sub_26_bo_61
theorem c585_sub_26_eb_59 : boot585 7 79 1036035 2044224 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_62
theorem c585_sub_26_bh1_58 : (Nat.ble 90000000000 1036035 || (boot585 7 (77+2)) 1036035 2044224) = true := or_right_true c585_sub_26_eb_59
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_63_pl : PLift (powLoop 77 90000000000 (boot585 7 (77+2)) 29 1036035 2044224 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_63 : powLoop 77 90000000000 (boot585 7 (77+2)) 29 1036035 2044224 26208 = true := c585_sub_26_bh2_63_pl.down
theorem c585_sub_26_bp77_57 : powLoop 77 90000000000 (boot585 7 (77+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_58 c585_sub_26_bh2_63
theorem c585_sub_26_bo_56 : testOdd (bootStep585 7 13455 26208) 1 77 = true := testOdd_one (or_right_true c585_sub_26_bp77_57)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_68_pl : PLift (testOdd (bootStep585 6 1062945 2096640) 71 81 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_68 : testOdd (bootStep585 6 1062945 2096640) 71 81 = true := c585_sub_26_bo_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_69_pl : PLift (testOdd (bootStep585 6 1062945 2096640) 71 223 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_69 : testOdd (bootStep585 6 1062945 2096640) 71 223 = true := c585_sub_26_bo_69_pl.down
theorem c585_sub_26_bc_70 : testOdd (bootStep585 6 1062945 2096640) 142 81 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_68 c585_sub_26_bo_69
theorem c585_sub_26_eb_67 : boot585 7 81 1062945 2096640 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_70
theorem c585_sub_26_bh1_66 : (Nat.ble 90000000000 1062945 || (boot585 7 (79+2)) 1062945 2096640) = true := or_right_true c585_sub_26_eb_67
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bh2_71_pl : PLift (powLoop 79 90000000000 (boot585 7 (79+2)) 29 1062945 2096640 26208 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bh2_71 : powLoop 79 90000000000 (boot585 7 (79+2)) 29 1062945 2096640 26208 = true := c585_sub_26_bh2_71_pl.down
theorem c585_sub_26_bp79_65 : powLoop 79 90000000000 (boot585 7 (79+2)) 30 13455 26208 26208 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_26_bh1_66 c585_sub_26_bh2_71
theorem c585_sub_26_bo_64 : testOdd (bootStep585 7 13455 26208) 1 79 = true := testOdd_one (or_right_true c585_sub_26_bp79_65)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_72_pl : PLift (testOdd (bootStep585 7 13455 26208) 4 81 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_72 : testOdd (bootStep585 7 13455 26208) 4 81 = true := c585_sub_26_bo_72_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_73_pl : PLift (testOdd (bootStep585 7 13455 26208) 1 89 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_73 : testOdd (bootStep585 7 13455 26208) 1 89 = true := c585_sub_26_bo_73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_74_pl : PLift (testOdd (bootStep585 7 13455 26208) 3 91 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_74 : testOdd (bootStep585 7 13455 26208) 3 91 = true := c585_sub_26_bo_74_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_75_pl : PLift (testOdd (bootStep585 7 13455 26208) 2 97 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_75 : testOdd (bootStep585 7 13455 26208) 2 97 = true := c585_sub_26_bo_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_76_pl : PLift (testOdd (bootStep585 7 13455 26208) 3 101 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_76 : testOdd (bootStep585 7 13455 26208) 3 101 = true := c585_sub_26_bo_76_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_77_pl : PLift (testOdd (bootStep585 7 13455 26208) 3 107 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_77 : testOdd (bootStep585 7 13455 26208) 3 107 = true := c585_sub_26_bo_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_78_pl : PLift (testOdd (bootStep585 7 13455 26208) 18 113 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_78 : testOdd (bootStep585 7 13455 26208) 18 113 = true := c585_sub_26_bo_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_26_bo_79_pl : PLift (testOdd (bootStep585 7 13455 26208) 62 149 = true) := ⟨by decide +kernel⟩
theorem c585_sub_26_bo_79 : testOdd (bootStep585 7 13455 26208) 62 149 = true := c585_sub_26_bo_79_pl.down
theorem c585_sub_26_bc_80 : testOdd (bootStep585 7 13455 26208) 12 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bo_1 c585_sub_26_bo_2
theorem c585_sub_26_bc_81 : testOdd (bootStep585 7 13455 26208) 14 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_80 c585_sub_26_bo_3
theorem c585_sub_26_bc_82 : testOdd (bootStep585 7 13455 26208) 15 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_81 c585_sub_26_bo_4
theorem c585_sub_26_bc_83 : testOdd (bootStep585 7 13455 26208) 17 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_82 c585_sub_26_bo_12
theorem c585_sub_26_bc_84 : testOdd (bootStep585 7 13455 26208) 18 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_83 c585_sub_26_bo_13
theorem c585_sub_26_bc_85 : testOdd (bootStep585 7 13455 26208) 19 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_84 c585_sub_26_bo_21
theorem c585_sub_26_bc_86 : testOdd (bootStep585 7 13455 26208) 21 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_85 c585_sub_26_bo_29
theorem c585_sub_26_bc_87 : testOdd (bootStep585 7 13455 26208) 22 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_86 c585_sub_26_bo_30
theorem c585_sub_26_bc_88 : testOdd (bootStep585 7 13455 26208) 23 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_87 c585_sub_26_bo_38
theorem c585_sub_26_bc_89 : testOdd (bootStep585 7 13455 26208) 24 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_88 c585_sub_26_bo_39
theorem c585_sub_26_bc_90 : testOdd (bootStep585 7 13455 26208) 25 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_89 c585_sub_26_bo_47
theorem c585_sub_26_bc_91 : testOdd (bootStep585 7 13455 26208) 26 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_90 c585_sub_26_bo_55
theorem c585_sub_26_bc_92 : testOdd (bootStep585 7 13455 26208) 27 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_91 c585_sub_26_bo_56
theorem c585_sub_26_bc_93 : testOdd (bootStep585 7 13455 26208) 28 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_92 c585_sub_26_bo_64
theorem c585_sub_26_bc_94 : testOdd (bootStep585 7 13455 26208) 32 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_93 c585_sub_26_bo_72
theorem c585_sub_26_bc_95 : testOdd (bootStep585 7 13455 26208) 33 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_94 c585_sub_26_bo_73
theorem c585_sub_26_bc_96 : testOdd (bootStep585 7 13455 26208) 36 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_95 c585_sub_26_bo_74
theorem c585_sub_26_bc_97 : testOdd (bootStep585 7 13455 26208) 38 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_96 c585_sub_26_bo_75
theorem c585_sub_26_bc_98 : testOdd (bootStep585 7 13455 26208) 41 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_97 c585_sub_26_bo_76
theorem c585_sub_26_bc_99 : testOdd (bootStep585 7 13455 26208) 44 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_98 c585_sub_26_bo_77
theorem c585_sub_26_bc_100 : testOdd (bootStep585 7 13455 26208) 62 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_99 c585_sub_26_bo_78
theorem c585_sub_26_bc_101 : testOdd (bootStep585 7 13455 26208) 124 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_26_bc_100 c585_sub_26_bo_79
theorem c585_eb_25 : boot585 8 25 13455 26208 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_26_bc_101
theorem c585_h1_24 : (Nat.ble 90000000000 13455 || (boot585 8 (23+2)) 13455 26208) = true := or_right_true c585_eb_25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_30_bo_1_pl : PLift (testOdd (bootStep585 7 309465 603876) 27 25 = true) := ⟨by decide +kernel⟩
theorem c585_sub_30_bo_1 : testOdd (bootStep585 7 309465 603876) 27 25 = true := c585_sub_30_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_30_bo_2_pl : PLift (testOdd (bootStep585 7 309465 603876) 87 79 = true) := ⟨by decide +kernel⟩
theorem c585_sub_30_bo_2 : testOdd (bootStep585 7 309465 603876) 87 79 = true := c585_sub_30_bo_2_pl.down
theorem c585_sub_30_bc_3 : testOdd (bootStep585 7 309465 603876) 114 25 = true := testOdd_split_eq (by decide) (by decide) c585_sub_30_bo_1 c585_sub_30_bo_2
theorem c585_eb_29 : boot585 8 25 309465 603876 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_30_bc_3
theorem c585_h1_28 : (Nat.ble 90000000000 309465 || (boot585 8 (23+2)) 309465 603876) = true := or_right_true c585_eb_29
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_31_pl : PLift (powLoop 23 90000000000 (boot585 8 (23+2)) 28 309465 603876 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_31 : powLoop 23 90000000000 (boot585 8 (23+2)) 28 309465 603876 1092 = true := c585_h2_31_pl.down
theorem c585_h2_27 : powLoop 23 90000000000 (boot585 8 (23+2)) 29 13455 26208 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_28 c585_h2_31
theorem c585_p23_23 : powLoop 23 90000000000 (boot585 8 (23+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_24 c585_h2_27
theorem c585_o_22 : testOdd scanStep585 1 23 = true := testOdd_one (or_right_true c585_p23_23)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_32_pl : PLift (testOdd scanStep585 2 25 = true) := ⟨by decide +kernel⟩
theorem c585_o_32 : testOdd scanStep585 2 25 = true := c585_o_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_1_pl : PLift (testOdd (bootStep585 7 16965 32760) 3 31 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_1 : testOdd (bootStep585 7 16965 32760) 3 31 = true := c585_sub_37_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_6_pl : PLift (testOdd (bootStep585 6 627705 1244880) 95 39 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_6 : testOdd (bootStep585 6 627705 1244880) 95 39 = true := c585_sub_37_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_7_pl : PLift (testOdd (bootStep585 6 627705 1244880) 186 229 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_7 : testOdd (bootStep585 6 627705 1244880) 186 229 = true := c585_sub_37_bo_7_pl.down
theorem c585_sub_37_bc_8 : testOdd (bootStep585 6 627705 1244880) 281 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_6 c585_sub_37_bo_7
theorem c585_sub_37_eb_5 : boot585 7 39 627705 1244880 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_8
theorem c585_sub_37_bh1_4 : (Nat.ble 90000000000 627705 || (boot585 7 (37+2)) 627705 1244880) = true := or_right_true c585_sub_37_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_9_pl : PLift (powLoop 37 90000000000 (boot585 7 (37+2)) 29 627705 1244880 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_9 : powLoop 37 90000000000 (boot585 7 (37+2)) 29 627705 1244880 32760 = true := c585_sub_37_bh2_9_pl.down
theorem c585_sub_37_bp37_3 : powLoop 37 90000000000 (boot585 7 (37+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_4 c585_sub_37_bh2_9
theorem c585_sub_37_bo_2 : testOdd (bootStep585 7 16965 32760) 1 37 = true := testOdd_one (or_right_true c585_sub_37_bp37_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_10_pl : PLift (testOdd (bootStep585 7 16965 32760) 1 39 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_10 : testOdd (bootStep585 7 16965 32760) 1 39 = true := c585_sub_37_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_15_pl : PLift (testOdd (bootStep585 6 695565 1375920) 60 43 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_15 : testOdd (bootStep585 6 695565 1375920) 60 43 = true := c585_sub_37_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_16_pl : PLift (testOdd (bootStep585 6 695565 1375920) 149 163 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_16 : testOdd (bootStep585 6 695565 1375920) 149 163 = true := c585_sub_37_bo_16_pl.down
theorem c585_sub_37_bc_17 : testOdd (bootStep585 6 695565 1375920) 209 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_15 c585_sub_37_bo_16
theorem c585_sub_37_eb_14 : boot585 7 43 695565 1375920 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_17
theorem c585_sub_37_bh1_13 : (Nat.ble 90000000000 695565 || (boot585 7 (41+2)) 695565 1375920) = true := or_right_true c585_sub_37_eb_14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_18_pl : PLift (powLoop 41 90000000000 (boot585 7 (41+2)) 29 695565 1375920 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_18 : powLoop 41 90000000000 (boot585 7 (41+2)) 29 695565 1375920 32760 = true := c585_sub_37_bh2_18_pl.down
theorem c585_sub_37_bp41_12 : powLoop 41 90000000000 (boot585 7 (41+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_13 c585_sub_37_bh2_18
theorem c585_sub_37_bo_11 : testOdd (bootStep585 7 16965 32760) 1 41 = true := testOdd_one (or_right_true c585_sub_37_bp41_12)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_23_pl : PLift (testOdd (bootStep585 6 729495 1441440) 52 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_23 : testOdd (bootStep585 6 729495 1441440) 52 45 = true := c585_sub_37_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_24_pl : PLift (testOdd (bootStep585 6 729495 1441440) 136 149 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_24 : testOdd (bootStep585 6 729495 1441440) 136 149 = true := c585_sub_37_bo_24_pl.down
theorem c585_sub_37_bc_25 : testOdd (bootStep585 6 729495 1441440) 188 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_23 c585_sub_37_bo_24
theorem c585_sub_37_eb_22 : boot585 7 45 729495 1441440 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_25
theorem c585_sub_37_bh1_21 : (Nat.ble 90000000000 729495 || (boot585 7 (43+2)) 729495 1441440) = true := or_right_true c585_sub_37_eb_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_26_pl : PLift (powLoop 43 90000000000 (boot585 7 (43+2)) 29 729495 1441440 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_26 : powLoop 43 90000000000 (boot585 7 (43+2)) 29 729495 1441440 32760 = true := c585_sub_37_bh2_26_pl.down
theorem c585_sub_37_bp43_20 : powLoop 43 90000000000 (boot585 7 (43+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_21 c585_sub_37_bh2_26
theorem c585_sub_37_bo_19 : testOdd (bootStep585 7 16965 32760) 1 43 = true := testOdd_one (or_right_true c585_sub_37_bp43_20)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_27_pl : PLift (testOdd (bootStep585 7 16965 32760) 1 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_27 : testOdd (bootStep585 7 16965 32760) 1 45 = true := c585_sub_37_bo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_32_pl : PLift (testOdd (bootStep585 6 797355 1572480) 32 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_32 : testOdd (bootStep585 6 797355 1572480) 32 49 = true := c585_sub_37_bo_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_33_pl : PLift (testOdd (bootStep585 6 797355 1572480) 124 113 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_33 : testOdd (bootStep585 6 797355 1572480) 124 113 = true := c585_sub_37_bo_33_pl.down
theorem c585_sub_37_bc_34 : testOdd (bootStep585 6 797355 1572480) 156 49 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_32 c585_sub_37_bo_33
theorem c585_sub_37_eb_31 : boot585 7 49 797355 1572480 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_34
theorem c585_sub_37_bh1_30 : (Nat.ble 90000000000 797355 || (boot585 7 (47+2)) 797355 1572480) = true := or_right_true c585_sub_37_eb_31
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_35_pl : PLift (powLoop 47 90000000000 (boot585 7 (47+2)) 29 797355 1572480 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_35 : powLoop 47 90000000000 (boot585 7 (47+2)) 29 797355 1572480 32760 = true := c585_sub_37_bh2_35_pl.down
theorem c585_sub_37_bp47_29 : powLoop 47 90000000000 (boot585 7 (47+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_30 c585_sub_37_bh2_35
theorem c585_sub_37_bo_28 : testOdd (bootStep585 7 16965 32760) 1 47 = true := testOdd_one (or_right_true c585_sub_37_bp47_29)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_40_pl : PLift (testOdd (bootStep585 6 831285 1638000) 31 51 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_40 : testOdd (bootStep585 6 831285 1638000) 31 51 = true := c585_sub_37_bo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_41_pl : PLift (testOdd (bootStep585 6 831285 1638000) 114 113 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_41 : testOdd (bootStep585 6 831285 1638000) 114 113 = true := c585_sub_37_bo_41_pl.down
theorem c585_sub_37_bc_42 : testOdd (bootStep585 6 831285 1638000) 145 51 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_40 c585_sub_37_bo_41
theorem c585_sub_37_eb_39 : boot585 7 51 831285 1638000 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_42
theorem c585_sub_37_bh1_38 : (Nat.ble 90000000000 831285 || (boot585 7 (49+2)) 831285 1638000) = true := or_right_true c585_sub_37_eb_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_43_pl : PLift (powLoop 49 90000000000 (boot585 7 (49+2)) 29 831285 1638000 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_43 : powLoop 49 90000000000 (boot585 7 (49+2)) 29 831285 1638000 32760 = true := c585_sub_37_bh2_43_pl.down
theorem c585_sub_37_bp49_37 : powLoop 49 90000000000 (boot585 7 (49+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_38 c585_sub_37_bh2_43
theorem c585_sub_37_bo_36 : testOdd (bootStep585 7 16965 32760) 1 49 = true := testOdd_one (or_right_true c585_sub_37_bp49_37)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_44_pl : PLift (testOdd (bootStep585 7 16965 32760) 1 51 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_44 : testOdd (bootStep585 7 16965 32760) 1 51 = true := c585_sub_37_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_49_pl : PLift (testOdd (bootStep585 6 899145 1769040) 41 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_49 : testOdd (bootStep585 6 899145 1769040) 41 55 = true := c585_sub_37_bo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_50_pl : PLift (testOdd (bootStep585 6 899145 1769040) 118 137 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_50 : testOdd (bootStep585 6 899145 1769040) 118 137 = true := c585_sub_37_bo_50_pl.down
theorem c585_sub_37_bc_51 : testOdd (bootStep585 6 899145 1769040) 159 55 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_49 c585_sub_37_bo_50
theorem c585_sub_37_eb_48 : boot585 7 55 899145 1769040 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_51
theorem c585_sub_37_bh1_47 : (Nat.ble 90000000000 899145 || (boot585 7 (53+2)) 899145 1769040) = true := or_right_true c585_sub_37_eb_48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_52_pl : PLift (powLoop 53 90000000000 (boot585 7 (53+2)) 29 899145 1769040 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_52 : powLoop 53 90000000000 (boot585 7 (53+2)) 29 899145 1769040 32760 = true := c585_sub_37_bh2_52_pl.down
theorem c585_sub_37_bp53_46 : powLoop 53 90000000000 (boot585 7 (53+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_47 c585_sub_37_bh2_52
theorem c585_sub_37_bo_45 : testOdd (bootStep585 7 16965 32760) 1 53 = true := testOdd_one (or_right_true c585_sub_37_bp53_46)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_53_pl : PLift (testOdd (bootStep585 7 16965 32760) 2 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_53 : testOdd (bootStep585 7 16965 32760) 2 55 = true := c585_sub_37_bo_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_58_pl : PLift (testOdd (bootStep585 6 1000935 1965600) 68 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_58 : testOdd (bootStep585 6 1000935 1965600) 68 61 = true := c585_sub_37_bo_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_59_pl : PLift (testOdd (bootStep585 6 1000935 1965600) 70 197 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_59 : testOdd (bootStep585 6 1000935 1965600) 70 197 = true := c585_sub_37_bo_59_pl.down
theorem c585_sub_37_bc_60 : testOdd (bootStep585 6 1000935 1965600) 138 61 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_58 c585_sub_37_bo_59
theorem c585_sub_37_eb_57 : boot585 7 61 1000935 1965600 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_60
theorem c585_sub_37_bh1_56 : (Nat.ble 90000000000 1000935 || (boot585 7 (59+2)) 1000935 1965600) = true := or_right_true c585_sub_37_eb_57
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bh2_61_pl : PLift (powLoop 59 90000000000 (boot585 7 (59+2)) 29 1000935 1965600 32760 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bh2_61 : powLoop 59 90000000000 (boot585 7 (59+2)) 29 1000935 1965600 32760 = true := c585_sub_37_bh2_61_pl.down
theorem c585_sub_37_bp59_55 : powLoop 59 90000000000 (boot585 7 (59+2)) 30 16965 32760 32760 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_37_bh1_56 c585_sub_37_bh2_61
theorem c585_sub_37_bo_54 : testOdd (bootStep585 7 16965 32760) 1 59 = true := testOdd_one (or_right_true c585_sub_37_bp59_55)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_62_pl : PLift (testOdd (bootStep585 7 16965 32760) 3 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_62 : testOdd (bootStep585 7 16965 32760) 3 61 = true := c585_sub_37_bo_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_63_pl : PLift (testOdd (bootStep585 7 16965 32760) 2 67 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_63 : testOdd (bootStep585 7 16965 32760) 2 67 = true := c585_sub_37_bo_63_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_64_pl : PLift (testOdd (bootStep585 7 16965 32760) 1 71 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_64 : testOdd (bootStep585 7 16965 32760) 1 71 = true := c585_sub_37_bo_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_65_pl : PLift (testOdd (bootStep585 7 16965 32760) 2 73 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_65 : testOdd (bootStep585 7 16965 32760) 2 73 = true := c585_sub_37_bo_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_66_pl : PLift (testOdd (bootStep585 7 16965 32760) 1 77 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_66 : testOdd (bootStep585 7 16965 32760) 1 77 = true := c585_sub_37_bo_66_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_67_pl : PLift (testOdd (bootStep585 7 16965 32760) 5 79 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_67 : testOdd (bootStep585 7 16965 32760) 5 79 = true := c585_sub_37_bo_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_68_pl : PLift (testOdd (bootStep585 7 16965 32760) 6 89 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_68 : testOdd (bootStep585 7 16965 32760) 6 89 = true := c585_sub_37_bo_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_69_pl : PLift (testOdd (bootStep585 7 16965 32760) 13 101 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_69 : testOdd (bootStep585 7 16965 32760) 13 101 = true := c585_sub_37_bo_69_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_37_bo_70_pl : PLift (testOdd (bootStep585 7 16965 32760) 42 127 = true) := ⟨by decide +kernel⟩
theorem c585_sub_37_bo_70 : testOdd (bootStep585 7 16965 32760) 42 127 = true := c585_sub_37_bo_70_pl.down
theorem c585_sub_37_bc_71 : testOdd (bootStep585 7 16965 32760) 4 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bo_1 c585_sub_37_bo_2
theorem c585_sub_37_bc_72 : testOdd (bootStep585 7 16965 32760) 5 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_71 c585_sub_37_bo_10
theorem c585_sub_37_bc_73 : testOdd (bootStep585 7 16965 32760) 6 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_72 c585_sub_37_bo_11
theorem c585_sub_37_bc_74 : testOdd (bootStep585 7 16965 32760) 7 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_73 c585_sub_37_bo_19
theorem c585_sub_37_bc_75 : testOdd (bootStep585 7 16965 32760) 8 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_74 c585_sub_37_bo_27
theorem c585_sub_37_bc_76 : testOdd (bootStep585 7 16965 32760) 9 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_75 c585_sub_37_bo_28
theorem c585_sub_37_bc_77 : testOdd (bootStep585 7 16965 32760) 10 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_76 c585_sub_37_bo_36
theorem c585_sub_37_bc_78 : testOdd (bootStep585 7 16965 32760) 11 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_77 c585_sub_37_bo_44
theorem c585_sub_37_bc_79 : testOdd (bootStep585 7 16965 32760) 12 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_78 c585_sub_37_bo_45
theorem c585_sub_37_bc_80 : testOdd (bootStep585 7 16965 32760) 14 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_79 c585_sub_37_bo_53
theorem c585_sub_37_bc_81 : testOdd (bootStep585 7 16965 32760) 15 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_80 c585_sub_37_bo_54
theorem c585_sub_37_bc_82 : testOdd (bootStep585 7 16965 32760) 18 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_81 c585_sub_37_bo_62
theorem c585_sub_37_bc_83 : testOdd (bootStep585 7 16965 32760) 20 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_82 c585_sub_37_bo_63
theorem c585_sub_37_bc_84 : testOdd (bootStep585 7 16965 32760) 21 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_83 c585_sub_37_bo_64
theorem c585_sub_37_bc_85 : testOdd (bootStep585 7 16965 32760) 23 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_84 c585_sub_37_bo_65
theorem c585_sub_37_bc_86 : testOdd (bootStep585 7 16965 32760) 24 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_85 c585_sub_37_bo_66
theorem c585_sub_37_bc_87 : testOdd (bootStep585 7 16965 32760) 29 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_86 c585_sub_37_bo_67
theorem c585_sub_37_bc_88 : testOdd (bootStep585 7 16965 32760) 35 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_87 c585_sub_37_bo_68
theorem c585_sub_37_bc_89 : testOdd (bootStep585 7 16965 32760) 48 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_88 c585_sub_37_bo_69
theorem c585_sub_37_bc_90 : testOdd (bootStep585 7 16965 32760) 90 31 = true := testOdd_split_eq (by decide) (by decide) c585_sub_37_bc_89 c585_sub_37_bo_70
theorem c585_eb_36 : boot585 8 31 16965 32760 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_37_bc_90
theorem c585_h1_35 : (Nat.ble 90000000000 16965 || (boot585 8 (29+2)) 16965 32760) = true := or_right_true c585_eb_36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_38_pl : PLift (powLoop 29 90000000000 (boot585 8 (29+2)) 29 16965 32760 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_38 : powLoop 29 90000000000 (boot585 8 (29+2)) 29 16965 32760 1092 = true := c585_h2_38_pl.down
theorem c585_p29_34 : powLoop 29 90000000000 (boot585 8 (29+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_35 c585_h2_38
theorem c585_o_33 : testOdd scanStep585 1 29 = true := testOdd_one (or_right_true c585_p29_34)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_1_pl : PLift (testOdd (bootStep585 7 18135 34944) 2 33 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_1 : testOdd (bootStep585 7 18135 34944) 2 33 = true := c585_sub_43_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_6_pl : PLift (testOdd (bootStep585 6 670995 1327872) 64 39 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_6 : testOdd (bootStep585 6 670995 1327872) 64 39 = true := c585_sub_43_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_7_pl : PLift (testOdd (bootStep585 6 670995 1327872) 157 167 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_7 : testOdd (bootStep585 6 670995 1327872) 157 167 = true := c585_sub_43_bo_7_pl.down
theorem c585_sub_43_bc_8 : testOdd (bootStep585 6 670995 1327872) 221 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_6 c585_sub_43_bo_7
theorem c585_sub_43_eb_5 : boot585 7 39 670995 1327872 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_8
theorem c585_sub_43_bh1_4 : (Nat.ble 90000000000 670995 || (boot585 7 (37+2)) 670995 1327872) = true := or_right_true c585_sub_43_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bh2_9_pl : PLift (powLoop 37 90000000000 (boot585 7 (37+2)) 29 670995 1327872 34944 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bh2_9 : powLoop 37 90000000000 (boot585 7 (37+2)) 29 670995 1327872 34944 = true := c585_sub_43_bh2_9_pl.down
theorem c585_sub_43_bp37_3 : powLoop 37 90000000000 (boot585 7 (37+2)) 30 18135 34944 34944 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_43_bh1_4 c585_sub_43_bh2_9
theorem c585_sub_43_bo_2 : testOdd (bootStep585 7 18135 34944) 1 37 = true := testOdd_one (or_right_true c585_sub_43_bp37_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_10_pl : PLift (testOdd (bootStep585 7 18135 34944) 1 39 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_10 : testOdd (bootStep585 7 18135 34944) 1 39 = true := c585_sub_43_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_15_pl : PLift (testOdd (bootStep585 6 743535 1467648) 44 43 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_15 : testOdd (bootStep585 6 743535 1467648) 44 43 = true := c585_sub_43_bo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_16_pl : PLift (testOdd (bootStep585 6 743535 1467648) 127 131 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_16 : testOdd (bootStep585 6 743535 1467648) 127 131 = true := c585_sub_43_bo_16_pl.down
theorem c585_sub_43_bc_17 : testOdd (bootStep585 6 743535 1467648) 171 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_15 c585_sub_43_bo_16
theorem c585_sub_43_eb_14 : boot585 7 43 743535 1467648 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_17
theorem c585_sub_43_bh1_13 : (Nat.ble 90000000000 743535 || (boot585 7 (41+2)) 743535 1467648) = true := or_right_true c585_sub_43_eb_14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bh2_18_pl : PLift (powLoop 41 90000000000 (boot585 7 (41+2)) 29 743535 1467648 34944 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bh2_18 : powLoop 41 90000000000 (boot585 7 (41+2)) 29 743535 1467648 34944 = true := c585_sub_43_bh2_18_pl.down
theorem c585_sub_43_bp41_12 : powLoop 41 90000000000 (boot585 7 (41+2)) 30 18135 34944 34944 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_43_bh1_13 c585_sub_43_bh2_18
theorem c585_sub_43_bo_11 : testOdd (bootStep585 7 18135 34944) 1 41 = true := testOdd_one (or_right_true c585_sub_43_bp41_12)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_23_pl : PLift (testOdd (bootStep585 6 779805 1537536) 34 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_23 : testOdd (bootStep585 6 779805 1537536) 34 45 = true := c585_sub_43_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_24_pl : PLift (testOdd (bootStep585 6 779805 1537536) 121 113 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_24 : testOdd (bootStep585 6 779805 1537536) 121 113 = true := c585_sub_43_bo_24_pl.down
theorem c585_sub_43_bc_25 : testOdd (bootStep585 6 779805 1537536) 155 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_23 c585_sub_43_bo_24
theorem c585_sub_43_eb_22 : boot585 7 45 779805 1537536 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_25
theorem c585_sub_43_bh1_21 : (Nat.ble 90000000000 779805 || (boot585 7 (43+2)) 779805 1537536) = true := or_right_true c585_sub_43_eb_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bh2_26_pl : PLift (powLoop 43 90000000000 (boot585 7 (43+2)) 29 779805 1537536 34944 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bh2_26 : powLoop 43 90000000000 (boot585 7 (43+2)) 29 779805 1537536 34944 = true := c585_sub_43_bh2_26_pl.down
theorem c585_sub_43_bp43_20 : powLoop 43 90000000000 (boot585 7 (43+2)) 30 18135 34944 34944 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_43_bh1_21 c585_sub_43_bh2_26
theorem c585_sub_43_bo_19 : testOdd (bootStep585 7 18135 34944) 1 43 = true := testOdd_one (or_right_true c585_sub_43_bp43_20)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_27_pl : PLift (testOdd (bootStep585 7 18135 34944) 1 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_27 : testOdd (bootStep585 7 18135 34944) 1 45 = true := c585_sub_43_bo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_32_pl : PLift (testOdd (bootStep585 6 852345 1677312) 50 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_32 : testOdd (bootStep585 6 852345 1677312) 50 49 = true := c585_sub_43_bo_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_33_pl : PLift (testOdd (bootStep585 6 852345 1677312) 115 149 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_33 : testOdd (bootStep585 6 852345 1677312) 115 149 = true := c585_sub_43_bo_33_pl.down
theorem c585_sub_43_bc_34 : testOdd (bootStep585 6 852345 1677312) 165 49 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_32 c585_sub_43_bo_33
theorem c585_sub_43_eb_31 : boot585 7 49 852345 1677312 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_34
theorem c585_sub_43_bh1_30 : (Nat.ble 90000000000 852345 || (boot585 7 (47+2)) 852345 1677312) = true := or_right_true c585_sub_43_eb_31
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bh2_35_pl : PLift (powLoop 47 90000000000 (boot585 7 (47+2)) 29 852345 1677312 34944 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bh2_35 : powLoop 47 90000000000 (boot585 7 (47+2)) 29 852345 1677312 34944 = true := c585_sub_43_bh2_35_pl.down
theorem c585_sub_43_bp47_29 : powLoop 47 90000000000 (boot585 7 (47+2)) 30 18135 34944 34944 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_43_bh1_30 c585_sub_43_bh2_35
theorem c585_sub_43_bo_28 : testOdd (bootStep585 7 18135 34944) 1 47 = true := testOdd_one (or_right_true c585_sub_43_bp47_29)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_40_pl : PLift (testOdd (bootStep585 6 888615 1747200) 38 51 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_40 : testOdd (bootStep585 6 888615 1747200) 38 51 = true := c585_sub_43_bo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_41_pl : PLift (testOdd (bootStep585 6 888615 1747200) 117 127 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_41 : testOdd (bootStep585 6 888615 1747200) 117 127 = true := c585_sub_43_bo_41_pl.down
theorem c585_sub_43_bc_42 : testOdd (bootStep585 6 888615 1747200) 155 51 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_40 c585_sub_43_bo_41
theorem c585_sub_43_eb_39 : boot585 7 51 888615 1747200 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_42
theorem c585_sub_43_bh1_38 : (Nat.ble 90000000000 888615 || (boot585 7 (49+2)) 888615 1747200) = true := or_right_true c585_sub_43_eb_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bh2_43_pl : PLift (powLoop 49 90000000000 (boot585 7 (49+2)) 29 888615 1747200 34944 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bh2_43 : powLoop 49 90000000000 (boot585 7 (49+2)) 29 888615 1747200 34944 = true := c585_sub_43_bh2_43_pl.down
theorem c585_sub_43_bp49_37 : powLoop 49 90000000000 (boot585 7 (49+2)) 30 18135 34944 34944 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_43_bh1_38 c585_sub_43_bh2_43
theorem c585_sub_43_bo_36 : testOdd (bootStep585 7 18135 34944) 1 49 = true := testOdd_one (or_right_true c585_sub_43_bp49_37)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_44_pl : PLift (testOdd (bootStep585 7 18135 34944) 1 51 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_44 : testOdd (bootStep585 7 18135 34944) 1 51 = true := c585_sub_43_bo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_49_pl : PLift (testOdd (bootStep585 6 961155 1886976) 58 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_49 : testOdd (bootStep585 6 961155 1886976) 58 55 = true := c585_sub_43_bo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_50_pl : PLift (testOdd (bootStep585 6 961155 1886976) 80 171 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_50 : testOdd (bootStep585 6 961155 1886976) 80 171 = true := c585_sub_43_bo_50_pl.down
theorem c585_sub_43_bc_51 : testOdd (bootStep585 6 961155 1886976) 138 55 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_49 c585_sub_43_bo_50
theorem c585_sub_43_eb_48 : boot585 7 55 961155 1886976 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_51
theorem c585_sub_43_bh1_47 : (Nat.ble 90000000000 961155 || (boot585 7 (53+2)) 961155 1886976) = true := or_right_true c585_sub_43_eb_48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bh2_52_pl : PLift (powLoop 53 90000000000 (boot585 7 (53+2)) 29 961155 1886976 34944 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bh2_52 : powLoop 53 90000000000 (boot585 7 (53+2)) 29 961155 1886976 34944 = true := c585_sub_43_bh2_52_pl.down
theorem c585_sub_43_bp53_46 : powLoop 53 90000000000 (boot585 7 (53+2)) 30 18135 34944 34944 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_43_bh1_47 c585_sub_43_bh2_52
theorem c585_sub_43_bo_45 : testOdd (bootStep585 7 18135 34944) 1 53 = true := testOdd_one (or_right_true c585_sub_43_bp53_46)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_53_pl : PLift (testOdd (bootStep585 7 18135 34944) 3 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_53 : testOdd (bootStep585 7 18135 34944) 3 55 = true := c585_sub_43_bo_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_54_pl : PLift (testOdd (bootStep585 7 18135 34944) 3 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_54 : testOdd (bootStep585 7 18135 34944) 3 61 = true := c585_sub_43_bo_54_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_55_pl : PLift (testOdd (bootStep585 7 18135 34944) 2 67 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_55 : testOdd (bootStep585 7 18135 34944) 2 67 = true := c585_sub_43_bo_55_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_56_pl : PLift (testOdd (bootStep585 7 18135 34944) 1 71 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_56 : testOdd (bootStep585 7 18135 34944) 1 71 = true := c585_sub_43_bo_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_57_pl : PLift (testOdd (bootStep585 7 18135 34944) 3 73 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_57 : testOdd (bootStep585 7 18135 34944) 3 73 = true := c585_sub_43_bo_57_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_58_pl : PLift (testOdd (bootStep585 7 18135 34944) 6 79 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_58 : testOdd (bootStep585 7 18135 34944) 6 79 = true := c585_sub_43_bo_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_59_pl : PLift (testOdd (bootStep585 7 18135 34944) 9 91 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_59 : testOdd (bootStep585 7 18135 34944) 9 91 = true := c585_sub_43_bo_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_43_bo_60_pl : PLift (testOdd (bootStep585 7 18135 34944) 44 109 = true) := ⟨by decide +kernel⟩
theorem c585_sub_43_bo_60 : testOdd (bootStep585 7 18135 34944) 44 109 = true := c585_sub_43_bo_60_pl.down
theorem c585_sub_43_bc_61 : testOdd (bootStep585 7 18135 34944) 3 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bo_1 c585_sub_43_bo_2
theorem c585_sub_43_bc_62 : testOdd (bootStep585 7 18135 34944) 4 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_61 c585_sub_43_bo_10
theorem c585_sub_43_bc_63 : testOdd (bootStep585 7 18135 34944) 5 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_62 c585_sub_43_bo_11
theorem c585_sub_43_bc_64 : testOdd (bootStep585 7 18135 34944) 6 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_63 c585_sub_43_bo_19
theorem c585_sub_43_bc_65 : testOdd (bootStep585 7 18135 34944) 7 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_64 c585_sub_43_bo_27
theorem c585_sub_43_bc_66 : testOdd (bootStep585 7 18135 34944) 8 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_65 c585_sub_43_bo_28
theorem c585_sub_43_bc_67 : testOdd (bootStep585 7 18135 34944) 9 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_66 c585_sub_43_bo_36
theorem c585_sub_43_bc_68 : testOdd (bootStep585 7 18135 34944) 10 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_67 c585_sub_43_bo_44
theorem c585_sub_43_bc_69 : testOdd (bootStep585 7 18135 34944) 11 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_68 c585_sub_43_bo_45
theorem c585_sub_43_bc_70 : testOdd (bootStep585 7 18135 34944) 14 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_69 c585_sub_43_bo_53
theorem c585_sub_43_bc_71 : testOdd (bootStep585 7 18135 34944) 17 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_70 c585_sub_43_bo_54
theorem c585_sub_43_bc_72 : testOdd (bootStep585 7 18135 34944) 19 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_71 c585_sub_43_bo_55
theorem c585_sub_43_bc_73 : testOdd (bootStep585 7 18135 34944) 20 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_72 c585_sub_43_bo_56
theorem c585_sub_43_bc_74 : testOdd (bootStep585 7 18135 34944) 23 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_73 c585_sub_43_bo_57
theorem c585_sub_43_bc_75 : testOdd (bootStep585 7 18135 34944) 29 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_74 c585_sub_43_bo_58
theorem c585_sub_43_bc_76 : testOdd (bootStep585 7 18135 34944) 38 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_75 c585_sub_43_bo_59
theorem c585_sub_43_bc_77 : testOdd (bootStep585 7 18135 34944) 82 33 = true := testOdd_split_eq (by decide) (by decide) c585_sub_43_bc_76 c585_sub_43_bo_60
theorem c585_eb_42 : boot585 8 33 18135 34944 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_43_bc_77
theorem c585_h1_41 : (Nat.ble 90000000000 18135 || (boot585 8 (31+2)) 18135 34944) = true := or_right_true c585_eb_42
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_44_pl : PLift (powLoop 31 90000000000 (boot585 8 (31+2)) 29 18135 34944 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_44 : powLoop 31 90000000000 (boot585 8 (31+2)) 29 18135 34944 1092 = true := c585_h2_44_pl.down
theorem c585_p31_40 : powLoop 31 90000000000 (boot585 8 (31+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_41 c585_h2_44
theorem c585_o_39 : testOdd scanStep585 1 31 = true := testOdd_one (or_right_true c585_p31_40)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_45_pl : PLift (testOdd scanStep585 2 33 = true) := ⟨by decide +kernel⟩
theorem c585_o_45 : testOdd scanStep585 2 33 = true := c585_o_45_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_1_pl : PLift (testOdd (bootStep585 7 21645 41496) 1 39 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_1 : testOdd (bootStep585 7 21645 41496) 1 39 = true := c585_sub_50_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_6_pl : PLift (testOdd (bootStep585 6 887445 1742832) 57 43 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_6 : testOdd (bootStep585 6 887445 1742832) 57 43 = true := c585_sub_50_bo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_7_pl : PLift (testOdd (bootStep585 6 887445 1742832) 90 157 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_7 : testOdd (bootStep585 6 887445 1742832) 90 157 = true := c585_sub_50_bo_7_pl.down
theorem c585_sub_50_bc_8 : testOdd (bootStep585 6 887445 1742832) 147 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bo_6 c585_sub_50_bo_7
theorem c585_sub_50_eb_5 : boot585 7 43 887445 1742832 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_50_bc_8
theorem c585_sub_50_bh1_4 : (Nat.ble 90000000000 887445 || (boot585 7 (41+2)) 887445 1742832) = true := or_right_true c585_sub_50_eb_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bh2_9_pl : PLift (powLoop 41 90000000000 (boot585 7 (41+2)) 29 887445 1742832 41496 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bh2_9 : powLoop 41 90000000000 (boot585 7 (41+2)) 29 887445 1742832 41496 = true := c585_sub_50_bh2_9_pl.down
theorem c585_sub_50_bp41_3 : powLoop 41 90000000000 (boot585 7 (41+2)) 30 21645 41496 41496 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_50_bh1_4 c585_sub_50_bh2_9
theorem c585_sub_50_bo_2 : testOdd (bootStep585 7 21645 41496) 1 41 = true := testOdd_one (or_right_true c585_sub_50_bp41_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_14_pl : PLift (testOdd (bootStep585 6 930735 1825824) 56 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_14 : testOdd (bootStep585 6 930735 1825824) 56 45 = true := c585_sub_50_bo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_15_pl : PLift (testOdd (bootStep585 6 930735 1825824) 81 157 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_15 : testOdd (bootStep585 6 930735 1825824) 81 157 = true := c585_sub_50_bo_15_pl.down
theorem c585_sub_50_bc_16 : testOdd (bootStep585 6 930735 1825824) 137 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bo_14 c585_sub_50_bo_15
theorem c585_sub_50_eb_13 : boot585 7 45 930735 1825824 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_50_bc_16
theorem c585_sub_50_bh1_12 : (Nat.ble 90000000000 930735 || (boot585 7 (43+2)) 930735 1825824) = true := or_right_true c585_sub_50_eb_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bh2_17_pl : PLift (powLoop 43 90000000000 (boot585 7 (43+2)) 29 930735 1825824 41496 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bh2_17 : powLoop 43 90000000000 (boot585 7 (43+2)) 29 930735 1825824 41496 = true := c585_sub_50_bh2_17_pl.down
theorem c585_sub_50_bp43_11 : powLoop 43 90000000000 (boot585 7 (43+2)) 30 21645 41496 41496 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_50_bh1_12 c585_sub_50_bh2_17
theorem c585_sub_50_bo_10 : testOdd (bootStep585 7 21645 41496) 1 43 = true := testOdd_one (or_right_true c585_sub_50_bp43_11)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_18_pl : PLift (testOdd (bootStep585 7 21645 41496) 1 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_18 : testOdd (bootStep585 7 21645 41496) 1 45 = true := c585_sub_50_bo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_23_pl : PLift (testOdd (bootStep585 6 1017315 1991808) 71 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_23 : testOdd (bootStep585 6 1017315 1991808) 71 49 = true := c585_sub_50_bo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_24_pl : PLift (testOdd (bootStep585 6 1017315 1991808) 49 191 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_24 : testOdd (bootStep585 6 1017315 1991808) 49 191 = true := c585_sub_50_bo_24_pl.down
theorem c585_sub_50_bc_25 : testOdd (bootStep585 6 1017315 1991808) 120 49 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bo_23 c585_sub_50_bo_24
theorem c585_sub_50_eb_22 : boot585 7 49 1017315 1991808 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_50_bc_25
theorem c585_sub_50_bh1_21 : (Nat.ble 90000000000 1017315 || (boot585 7 (47+2)) 1017315 1991808) = true := or_right_true c585_sub_50_eb_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bh2_26_pl : PLift (powLoop 47 90000000000 (boot585 7 (47+2)) 29 1017315 1991808 41496 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bh2_26 : powLoop 47 90000000000 (boot585 7 (47+2)) 29 1017315 1991808 41496 = true := c585_sub_50_bh2_26_pl.down
theorem c585_sub_50_bp47_20 : powLoop 47 90000000000 (boot585 7 (47+2)) 30 21645 41496 41496 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_50_bh1_21 c585_sub_50_bh2_26
theorem c585_sub_50_bo_19 : testOdd (bootStep585 7 21645 41496) 1 47 = true := testOdd_one (or_right_true c585_sub_50_bp47_20)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_27_pl : PLift (testOdd (bootStep585 7 21645 41496) 2 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_27 : testOdd (bootStep585 7 21645 41496) 2 49 = true := c585_sub_50_bo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_28_pl : PLift (testOdd (bootStep585 7 21645 41496) 3 53 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_28 : testOdd (bootStep585 7 21645 41496) 3 53 = true := c585_sub_50_bo_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_29_pl : PLift (testOdd (bootStep585 7 21645 41496) 4 59 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_29 : testOdd (bootStep585 7 21645 41496) 4 59 = true := c585_sub_50_bo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_30_pl : PLift (testOdd (bootStep585 7 21645 41496) 5 67 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_30 : testOdd (bootStep585 7 21645 41496) 5 67 = true := c585_sub_50_bo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_31_pl : PLift (testOdd (bootStep585 7 21645 41496) 10 77 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_31 : testOdd (bootStep585 7 21645 41496) 10 77 = true := c585_sub_50_bo_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_50_bo_32_pl : PLift (testOdd (bootStep585 7 21645 41496) 39 97 = true) := ⟨by decide +kernel⟩
theorem c585_sub_50_bo_32 : testOdd (bootStep585 7 21645 41496) 39 97 = true := c585_sub_50_bo_32_pl.down
theorem c585_sub_50_bc_33 : testOdd (bootStep585 7 21645 41496) 2 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bo_1 c585_sub_50_bo_2
theorem c585_sub_50_bc_34 : testOdd (bootStep585 7 21645 41496) 3 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_33 c585_sub_50_bo_10
theorem c585_sub_50_bc_35 : testOdd (bootStep585 7 21645 41496) 4 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_34 c585_sub_50_bo_18
theorem c585_sub_50_bc_36 : testOdd (bootStep585 7 21645 41496) 5 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_35 c585_sub_50_bo_19
theorem c585_sub_50_bc_37 : testOdd (bootStep585 7 21645 41496) 7 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_36 c585_sub_50_bo_27
theorem c585_sub_50_bc_38 : testOdd (bootStep585 7 21645 41496) 10 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_37 c585_sub_50_bo_28
theorem c585_sub_50_bc_39 : testOdd (bootStep585 7 21645 41496) 14 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_38 c585_sub_50_bo_29
theorem c585_sub_50_bc_40 : testOdd (bootStep585 7 21645 41496) 19 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_39 c585_sub_50_bo_30
theorem c585_sub_50_bc_41 : testOdd (bootStep585 7 21645 41496) 29 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_40 c585_sub_50_bo_31
theorem c585_sub_50_bc_42 : testOdd (bootStep585 7 21645 41496) 68 39 = true := testOdd_split_eq (by decide) (by decide) c585_sub_50_bc_41 c585_sub_50_bo_32
theorem c585_eb_49 : boot585 8 39 21645 41496 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_50_bc_42
theorem c585_h1_48 : (Nat.ble 90000000000 21645 || (boot585 8 (37+2)) 21645 41496) = true := or_right_true c585_eb_49
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_51_pl : PLift (powLoop 37 90000000000 (boot585 8 (37+2)) 29 21645 41496 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_51 : powLoop 37 90000000000 (boot585 8 (37+2)) 29 21645 41496 1092 = true := c585_h2_51_pl.down
theorem c585_p37_47 : powLoop 37 90000000000 (boot585 8 (37+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_48 c585_h2_51
theorem c585_o_46 : testOdd scanStep585 1 37 = true := testOdd_one (or_right_true c585_p37_47)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_52_pl : PLift (testOdd scanStep585 1 39 = true) := ⟨by decide +kernel⟩
theorem c585_o_52 : testOdd scanStep585 1 39 = true := c585_o_52_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_5_pl : PLift (testOdd (bootStep585 6 1031355 2018016) 61 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_5 : testOdd (bootStep585 6 1031355 2018016) 61 45 = true := c585_sub_57_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_6_pl : PLift (testOdd (bootStep585 6 1031355 2018016) 58 167 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_6 : testOdd (bootStep585 6 1031355 2018016) 58 167 = true := c585_sub_57_bo_6_pl.down
theorem c585_sub_57_bc_7 : testOdd (bootStep585 6 1031355 2018016) 119 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bo_5 c585_sub_57_bo_6
theorem c585_sub_57_eb_4 : boot585 7 45 1031355 2018016 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_57_bc_7
theorem c585_sub_57_bh1_3 : (Nat.ble 90000000000 1031355 || (boot585 7 (43+2)) 1031355 2018016) = true := or_right_true c585_sub_57_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bh2_8_pl : PLift (powLoop 43 90000000000 (boot585 7 (43+2)) 29 1031355 2018016 45864 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bh2_8 : powLoop 43 90000000000 (boot585 7 (43+2)) 29 1031355 2018016 45864 = true := c585_sub_57_bh2_8_pl.down
theorem c585_sub_57_bp43_2 : powLoop 43 90000000000 (boot585 7 (43+2)) 30 23985 45864 45864 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_sub_57_bh1_3 c585_sub_57_bh2_8
theorem c585_sub_57_bo_1 : testOdd (bootStep585 7 23985 45864) 1 43 = true := testOdd_one (or_right_true c585_sub_57_bp43_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_9_pl : PLift (testOdd (bootStep585 7 23985 45864) 2 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_9 : testOdd (bootStep585 7 23985 45864) 2 45 = true := c585_sub_57_bo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_10_pl : PLift (testOdd (bootStep585 7 23985 45864) 2 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_10 : testOdd (bootStep585 7 23985 45864) 2 49 = true := c585_sub_57_bo_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_11_pl : PLift (testOdd (bootStep585 7 23985 45864) 4 53 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_11 : testOdd (bootStep585 7 23985 45864) 4 53 = true := c585_sub_57_bo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_12_pl : PLift (testOdd (bootStep585 7 23985 45864) 6 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_12 : testOdd (bootStep585 7 23985 45864) 6 61 = true := c585_sub_57_bo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_13_pl : PLift (testOdd (bootStep585 7 23985 45864) 12 73 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_13 : testOdd (bootStep585 7 23985 45864) 12 73 = true := c585_sub_57_bo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_57_bo_14_pl : PLift (testOdd (bootStep585 7 23985 45864) 32 97 = true) := ⟨by decide +kernel⟩
theorem c585_sub_57_bo_14 : testOdd (bootStep585 7 23985 45864) 32 97 = true := c585_sub_57_bo_14_pl.down
theorem c585_sub_57_bc_15 : testOdd (bootStep585 7 23985 45864) 3 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bo_1 c585_sub_57_bo_9
theorem c585_sub_57_bc_16 : testOdd (bootStep585 7 23985 45864) 5 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bc_15 c585_sub_57_bo_10
theorem c585_sub_57_bc_17 : testOdd (bootStep585 7 23985 45864) 9 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bc_16 c585_sub_57_bo_11
theorem c585_sub_57_bc_18 : testOdd (bootStep585 7 23985 45864) 15 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bc_17 c585_sub_57_bo_12
theorem c585_sub_57_bc_19 : testOdd (bootStep585 7 23985 45864) 27 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bc_18 c585_sub_57_bo_13
theorem c585_sub_57_bc_20 : testOdd (bootStep585 7 23985 45864) 59 43 = true := testOdd_split_eq (by decide) (by decide) c585_sub_57_bc_19 c585_sub_57_bo_14
theorem c585_eb_56 : boot585 8 43 23985 45864 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_57_bc_20
theorem c585_h1_55 : (Nat.ble 90000000000 23985 || (boot585 8 (41+2)) 23985 45864) = true := or_right_true c585_eb_56
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_58_pl : PLift (powLoop 41 90000000000 (boot585 8 (41+2)) 29 23985 45864 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_58 : powLoop 41 90000000000 (boot585 8 (41+2)) 29 23985 45864 1092 = true := c585_h2_58_pl.down
theorem c585_p41_54 : powLoop 41 90000000000 (boot585 8 (41+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_55 c585_h2_58
theorem c585_o_53 : testOdd scanStep585 1 41 = true := testOdd_one (or_right_true c585_p41_54)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_63_bo_1_pl : PLift (testOdd (bootStep585 7 25155 48048) 2 45 = true) := ⟨by decide +kernel⟩
theorem c585_sub_63_bo_1 : testOdd (bootStep585 7 25155 48048) 2 45 = true := c585_sub_63_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_63_bo_2_pl : PLift (testOdd (bootStep585 7 25155 48048) 2 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_63_bo_2 : testOdd (bootStep585 7 25155 48048) 2 49 = true := c585_sub_63_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_63_bo_3_pl : PLift (testOdd (bootStep585 7 25155 48048) 4 53 = true) := ⟨by decide +kernel⟩
theorem c585_sub_63_bo_3 : testOdd (bootStep585 7 25155 48048) 4 53 = true := c585_sub_63_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_63_bo_4_pl : PLift (testOdd (bootStep585 7 25155 48048) 6 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_63_bo_4 : testOdd (bootStep585 7 25155 48048) 6 61 = true := c585_sub_63_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_63_bo_5_pl : PLift (testOdd (bootStep585 7 25155 48048) 14 73 = true) := ⟨by decide +kernel⟩
theorem c585_sub_63_bo_5 : testOdd (bootStep585 7 25155 48048) 14 73 = true := c585_sub_63_bo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_63_bo_6_pl : PLift (testOdd (bootStep585 7 25155 48048) 30 101 = true) := ⟨by decide +kernel⟩
theorem c585_sub_63_bo_6 : testOdd (bootStep585 7 25155 48048) 30 101 = true := c585_sub_63_bo_6_pl.down
theorem c585_sub_63_bc_7 : testOdd (bootStep585 7 25155 48048) 4 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_63_bo_1 c585_sub_63_bo_2
theorem c585_sub_63_bc_8 : testOdd (bootStep585 7 25155 48048) 8 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_63_bc_7 c585_sub_63_bo_3
theorem c585_sub_63_bc_9 : testOdd (bootStep585 7 25155 48048) 14 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_63_bc_8 c585_sub_63_bo_4
theorem c585_sub_63_bc_10 : testOdd (bootStep585 7 25155 48048) 28 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_63_bc_9 c585_sub_63_bo_5
theorem c585_sub_63_bc_11 : testOdd (bootStep585 7 25155 48048) 58 45 = true := testOdd_split_eq (by decide) (by decide) c585_sub_63_bc_10 c585_sub_63_bo_6
theorem c585_eb_62 : boot585 8 45 25155 48048 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_63_bc_11
theorem c585_h1_61 : (Nat.ble 90000000000 25155 || (boot585 8 (43+2)) 25155 48048) = true := or_right_true c585_eb_62
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_64_pl : PLift (powLoop 43 90000000000 (boot585 8 (43+2)) 29 25155 48048 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_64 : powLoop 43 90000000000 (boot585 8 (43+2)) 29 25155 48048 1092 = true := c585_h2_64_pl.down
theorem c585_p43_60 : powLoop 43 90000000000 (boot585 8 (43+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_61 c585_h2_64
theorem c585_o_59 : testOdd scanStep585 1 43 = true := testOdd_one (or_right_true c585_p43_60)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_65_pl : PLift (testOdd scanStep585 1 45 = true) := ⟨by decide +kernel⟩
theorem c585_o_65 : testOdd scanStep585 1 45 = true := c585_o_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_70_bo_1_pl : PLift (testOdd (bootStep585 7 27495 52416) 5 49 = true) := ⟨by decide +kernel⟩
theorem c585_sub_70_bo_1 : testOdd (bootStep585 7 27495 52416) 5 49 = true := c585_sub_70_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_70_bo_2_pl : PLift (testOdd (bootStep585 7 27495 52416) 6 59 = true) := ⟨by decide +kernel⟩
theorem c585_sub_70_bo_2 : testOdd (bootStep585 7 27495 52416) 6 59 = true := c585_sub_70_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_70_bo_3_pl : PLift (testOdd (bootStep585 7 27495 52416) 15 71 = true) := ⟨by decide +kernel⟩
theorem c585_sub_70_bo_3 : testOdd (bootStep585 7 27495 52416) 15 71 = true := c585_sub_70_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_70_bo_4_pl : PLift (testOdd (bootStep585 7 27495 52416) 27 101 = true) := ⟨by decide +kernel⟩
theorem c585_sub_70_bo_4 : testOdd (bootStep585 7 27495 52416) 27 101 = true := c585_sub_70_bo_4_pl.down
theorem c585_sub_70_bc_5 : testOdd (bootStep585 7 27495 52416) 11 49 = true := testOdd_split_eq (by decide) (by decide) c585_sub_70_bo_1 c585_sub_70_bo_2
theorem c585_sub_70_bc_6 : testOdd (bootStep585 7 27495 52416) 26 49 = true := testOdd_split_eq (by decide) (by decide) c585_sub_70_bc_5 c585_sub_70_bo_3
theorem c585_sub_70_bc_7 : testOdd (bootStep585 7 27495 52416) 53 49 = true := testOdd_split_eq (by decide) (by decide) c585_sub_70_bc_6 c585_sub_70_bo_4
theorem c585_eb_69 : boot585 8 49 27495 52416 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_70_bc_7
theorem c585_h1_68 : (Nat.ble 90000000000 27495 || (boot585 8 (47+2)) 27495 52416) = true := or_right_true c585_eb_69
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_71_pl : PLift (powLoop 47 90000000000 (boot585 8 (47+2)) 29 27495 52416 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_71 : powLoop 47 90000000000 (boot585 8 (47+2)) 29 27495 52416 1092 = true := c585_h2_71_pl.down
theorem c585_p47_67 : powLoop 47 90000000000 (boot585 8 (47+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_68 c585_h2_71
theorem c585_o_66 : testOdd scanStep585 1 47 = true := testOdd_one (or_right_true c585_p47_67)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_76_bo_1_pl : PLift (testOdd (bootStep585 7 28665 54600) 8 51 = true) := ⟨by decide +kernel⟩
theorem c585_sub_76_bo_1 : testOdd (bootStep585 7 28665 54600) 8 51 = true := c585_sub_76_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_76_bo_2_pl : PLift (testOdd (bootStep585 7 28665 54600) 12 67 = true) := ⟨by decide +kernel⟩
theorem c585_sub_76_bo_2 : testOdd (bootStep585 7 28665 54600) 12 67 = true := c585_sub_76_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_76_bo_3_pl : PLift (testOdd (bootStep585 7 28665 54600) 32 91 = true) := ⟨by decide +kernel⟩
theorem c585_sub_76_bo_3 : testOdd (bootStep585 7 28665 54600) 32 91 = true := c585_sub_76_bo_3_pl.down
theorem c585_sub_76_bc_4 : testOdd (bootStep585 7 28665 54600) 20 51 = true := testOdd_split_eq (by decide) (by decide) c585_sub_76_bo_1 c585_sub_76_bo_2
theorem c585_sub_76_bc_5 : testOdd (bootStep585 7 28665 54600) 52 51 = true := testOdd_split_eq (by decide) (by decide) c585_sub_76_bc_4 c585_sub_76_bo_3
theorem c585_eb_75 : boot585 8 51 28665 54600 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_76_bc_5
theorem c585_h1_74 : (Nat.ble 90000000000 28665 || (boot585 8 (49+2)) 28665 54600) = true := or_right_true c585_eb_75
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_77_pl : PLift (powLoop 49 90000000000 (boot585 8 (49+2)) 29 28665 54600 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_77 : powLoop 49 90000000000 (boot585 8 (49+2)) 29 28665 54600 1092 = true := c585_h2_77_pl.down
theorem c585_p49_73 : powLoop 49 90000000000 (boot585 8 (49+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_74 c585_h2_77
theorem c585_o_72 : testOdd scanStep585 1 49 = true := testOdd_one (or_right_true c585_p49_73)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_78_pl : PLift (testOdd scanStep585 1 51 = true) := ⟨by decide +kernel⟩
theorem c585_o_78 : testOdd scanStep585 1 51 = true := c585_o_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_83_bo_1_pl : PLift (testOdd (bootStep585 7 31005 58968) 11 55 = true) := ⟨by decide +kernel⟩
theorem c585_sub_83_bo_1 : testOdd (bootStep585 7 31005 58968) 11 55 = true := c585_sub_83_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_83_bo_2_pl : PLift (testOdd (bootStep585 7 31005 58968) 35 77 = true) := ⟨by decide +kernel⟩
theorem c585_sub_83_bo_2 : testOdd (bootStep585 7 31005 58968) 35 77 = true := c585_sub_83_bo_2_pl.down
theorem c585_sub_83_bc_3 : testOdd (bootStep585 7 31005 58968) 46 55 = true := testOdd_split_eq (by decide) (by decide) c585_sub_83_bo_1 c585_sub_83_bo_2
theorem c585_eb_82 : boot585 8 55 31005 58968 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_83_bc_3
theorem c585_h1_81 : (Nat.ble 90000000000 31005 || (boot585 8 (53+2)) 31005 58968) = true := or_right_true c585_eb_82
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_84_pl : PLift (powLoop 53 90000000000 (boot585 8 (53+2)) 29 31005 58968 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_84 : powLoop 53 90000000000 (boot585 8 (53+2)) 29 31005 58968 1092 = true := c585_h2_84_pl.down
theorem c585_p53_80 : powLoop 53 90000000000 (boot585 8 (53+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_81 c585_h2_84
theorem c585_o_79 : testOdd scanStep585 1 53 = true := testOdd_one (or_right_true c585_p53_80)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_85_pl : PLift (testOdd scanStep585 2 55 = true) := ⟨by decide +kernel⟩
theorem c585_o_85 : testOdd scanStep585 2 55 = true := c585_o_85_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_90_bo_1_pl : PLift (testOdd (bootStep585 7 34515 65520) 18 61 = true) := ⟨by decide +kernel⟩
theorem c585_sub_90_bo_1 : testOdd (bootStep585 7 34515 65520) 18 61 = true := c585_sub_90_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_sub_90_bo_2_pl : PLift (testOdd (bootStep585 7 34515 65520) 22 97 = true) := ⟨by decide +kernel⟩
theorem c585_sub_90_bo_2 : testOdd (bootStep585 7 34515 65520) 22 97 = true := c585_sub_90_bo_2_pl.down
theorem c585_sub_90_bc_3 : testOdd (bootStep585 7 34515 65520) 40 61 = true := testOdd_split_eq (by decide) (by decide) c585_sub_90_bo_1 c585_sub_90_bo_2
theorem c585_eb_89 : boot585 8 61 34515 65520 = true := boot585_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) c585_sub_90_bc_3
theorem c585_h1_88 : (Nat.ble 90000000000 34515 || (boot585 8 (59+2)) 34515 65520) = true := or_right_true c585_eb_89
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_h2_91_pl : PLift (powLoop 59 90000000000 (boot585 8 (59+2)) 29 34515 65520 1092 = true) := ⟨by decide +kernel⟩
theorem c585_h2_91 : powLoop 59 90000000000 (boot585 8 (59+2)) 29 34515 65520 1092 = true := c585_h2_91_pl.down
theorem c585_p59_87 : powLoop 59 90000000000 (boot585 8 (59+2)) 30 585 1092 1092 = true := powLoop_split_eq (by decide) (by decide) (by decide) c585_h1_88 c585_h2_91
theorem c585_o_86 : testOdd scanStep585 1 59 = true := testOdd_one (or_right_true c585_p59_87)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_92_pl : PLift (testOdd scanStep585 3 61 = true) := ⟨by decide +kernel⟩
theorem c585_o_92 : testOdd scanStep585 3 61 = true := c585_o_92_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_93_pl : PLift (testOdd scanStep585 2 67 = true) := ⟨by decide +kernel⟩
theorem c585_o_93 : testOdd scanStep585 2 67 = true := c585_o_93_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_94_pl : PLift (testOdd scanStep585 3 71 = true) := ⟨by decide +kernel⟩
theorem c585_o_94 : testOdd scanStep585 3 71 = true := c585_o_94_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_95_pl : PLift (testOdd scanStep585 12 77 = true) := ⟨by decide +kernel⟩
theorem c585_o_95 : testOdd scanStep585 12 77 = true := c585_o_95_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def c585_o_96_pl : PLift (testOdd scanStep585 14 101 = true) := ⟨by decide +kernel⟩
theorem c585_o_96 : testOdd scanStep585 14 101 = true := c585_o_96_pl.down
theorem c585_c_97 : testOdd scanStep585 2 17 = true := testOdd_split_eq (by decide) (by decide) c585_o_1 c585_o_11
theorem c585_c_98 : testOdd scanStep585 3 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_97 c585_o_21
theorem c585_c_99 : testOdd scanStep585 4 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_98 c585_o_22
theorem c585_c_100 : testOdd scanStep585 6 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_99 c585_o_32
theorem c585_c_101 : testOdd scanStep585 7 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_100 c585_o_33
theorem c585_c_102 : testOdd scanStep585 8 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_101 c585_o_39
theorem c585_c_103 : testOdd scanStep585 10 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_102 c585_o_45
theorem c585_c_104 : testOdd scanStep585 11 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_103 c585_o_46
theorem c585_c_105 : testOdd scanStep585 12 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_104 c585_o_52
theorem c585_c_106 : testOdd scanStep585 13 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_105 c585_o_53
theorem c585_c_107 : testOdd scanStep585 14 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_106 c585_o_59
theorem c585_c_108 : testOdd scanStep585 15 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_107 c585_o_65
theorem c585_c_109 : testOdd scanStep585 16 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_108 c585_o_66
theorem c585_c_110 : testOdd scanStep585 17 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_109 c585_o_72
theorem c585_c_111 : testOdd scanStep585 18 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_110 c585_o_78
theorem c585_c_112 : testOdd scanStep585 19 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_111 c585_o_79
theorem c585_c_113 : testOdd scanStep585 21 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_112 c585_o_85
theorem c585_c_114 : testOdd scanStep585 22 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_113 c585_o_86
theorem c585_c_115 : testOdd scanStep585 25 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_114 c585_o_92
theorem c585_c_116 : testOdd scanStep585 27 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_115 c585_o_93
theorem c585_c_117 : testOdd scanStep585 30 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_116 c585_o_94
theorem c585_c_118 : testOdd scanStep585 42 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_117 c585_o_95
theorem c585_c_119 : testOdd scanStep585 56 17 = true := testOdd_split_eq (by decide) (by decide) c585_c_118 c585_o_96
theorem cert_boot585 : testRange 17 128 scanStep585 = true := c585_c_119

theorem cofactor_facts_585 {n v5 v13 : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) (hv5 : 1 ≤ v5) (hv13 : 1 ≤ v13) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: (13, v13) :: xs) :
    n = 9 * 5^v5 * 13^v13 * number xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * powerSum 13 v13 * divisorSum xs ∧
    13 ∣ ((∑ d ∈ n.divisors, d) - 2 * n) ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: (13, v13) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have valid13 : PrimeCoordinates ((13, v13) :: xs) :=
    ⟨fun x hx => valid5.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid5.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, v5) :: (13, v13) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 9 * 5^v5 * 13^v13 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * (13 ^ v13 * number xs)) = 9 * 5 ^ v5 * 13 ^ v13 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * powerSum 13 v13 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 v5 * (powerSum 13 v13 * divisorSum xs)) =
      ∑ d ∈ (3^2 * (5^v5 * (13^v13 * number xs))).divisors, d at h
    have hn' : 3^2 * (5^v5 * (13^v13 * number xs)) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide] at h
    linarith [show 13 * (powerSum 5 v5 * (powerSum 13 v13 * divisorSum xs)) =
      13 * powerSum 5 v5 * powerSum 13 v13 * divisorSum xs by ring]
  have hdvd13 : 13 ∣ ((∑ d ∈ n.divisors, d) - 2 * n) := by
    have h1 : 13 ∣ ∑ d ∈ n.divisors, d := by
      rw [sigmaEq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 13 _) _) _
    have h2 : 13 ∣ 2 * n := by
      rw [nEq]
      have h13p : 13 ∣ 13^v13 := dvd_pow_self 13 (by omega)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h13p _) _) 2
    exact Nat.dvd_sub h1 h2
  let M := number ((5, v5) :: (13, v13) :: xs)
  let S := divisorSum ((5, v5) :: (13, v13) :: xs)
  have hM_eq : M = 5^v5 * 13^v13 * number xs := by dsimp [M, number_cons]; ring
  have hS_eq : S = powerSum 5 v5 * powerSum 13 v13 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons]; ring
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, v5) :: (13, v13) :: xs)
  have hd3_eq : n = 3 * d3 := by rw [nEq]; dsimp [d3, number_cons]; ring
  have prop3 : d3 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hd3_eq]
    exact ⟨dvd_mul_left d3 3, by have : 0 < d3 := number_pos validPrev3.1; omega⟩
  have def3 := (deficient_iff_divisorSum_lt validPrev3).mp (hprim d3 prop3)
  change powerSum 3 1 * S < 2 * (3^1 * M) at def3
  rw [show powerSum 3 1 = 4 by decide, pow_one] at def3
  have hM_n : n = 9 * M := by rw [nEq, hM_eq]; ring
  have prop0 : M ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hM_n]
    exact ⟨dvd_mul_left M 9, by omega⟩
  have def0 := (deficient_iff_divisorSum_lt valid5).mp (hprim M prop0)
  change S < 2 * M at def0
  have hsig_S : (∑ d ∈ n.divisors, d) = 13 * S := by rw [sigmaEq, hS_eq]; ring
  refine ⟨nEq, sigmaEq, hdvd13, ?_⟩
  rw [hsig_S, hM_n]; omega

set_option maxHeartbeats 1200000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (_h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (h13b : 13 ∣ b)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q) (hgt4 : ¬ (b * q).primeFactors.card ≤ 4) :
    ∃ s ⊆ (b * q).properDivisors, ∑ d ∈ s, d = (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) := by
  let n := b * q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
  have q13 : 13 < q := largest 13 (Nat.mem_primeFactors.mpr ⟨by decide, h13b, bp⟩)
  obtain ⟨xs, coords, five⟩ := primeCoordinates_three odd three_n
  have sorted : xs.Pairwise (fun a b => a.1 < b.1) := by
    have h := primeCoordinates_pairwise n; rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) five (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 5 ≤ xs.length := by
    have h := primeCoordinates_length n; rw [coords, List.length_cons] at h
    dsimp only [n] at h
    have hge6 : 5 + 1 ≤ xs.length + 1 := by omega
    exact Nat.le_of_add_le_add_right hge6
  have hn3 : n.factorization 3 = 2 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simpa [q3.ne, q3.ne'] using hv3
  obtain _ | ⟨⟨p5, v5⟩, xs1⟩ := xs
  · simp at len
  have hp5_eq : p5 = 5 := by
    have h5mem : (5, n.factorization 5) ∈ (p5, v5) :: xs1 := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p5 < 5 := (List.pairwise_cons.mp sorted).1 _ h
      have := tail.1; omega
  subst hp5_eq
  have hv5 : 1 ≤ v5 := tail.2.2.2.2.1
  have sorted1 : xs1.Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp sorted).2
  have tail1 : TailFits 7 xs1 := tail.2.2.2.2.2
  obtain _ | ⟨⟨p13, v13⟩, xs2⟩ := xs1
  · simp at len
  have hp13_eq : p13 = 13 := by
    have h13mem : (13, n.factorization 13) ∈ (p13, v13) :: xs2 := by
      have h : (13, n.factorization 13) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h13b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact h
    rcases List.mem_cons.mp h13mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p13 < 13 := (List.pairwise_cons.mp sorted1).1 _ h
      have hpmem : (p13, v13) ∈ primeCoordinates n := by
        rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpr : p13.Prime := tail1.2.2.1
      have hpdvd : p13 ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      have hpb : p13 ∣ b := by
        rcases hpr.dvd_mul.mp hpdvd with h | h
        · exact h
        · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h; omega
      have h7 : 7 ≤ p13 := tail1.1
      obtain ⟨kp, hkp⟩ := tail1.2.2.2.1
      have : p13 ≠ 7 := fun h => hn7b (h ▸ hpb)
      have : p13 ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
      have : p13 ≠ 11 := fun h => hn11b (h ▸ hpb)
      omega
  subst hp13_eq
  have hv13 : 1 ≤ v13 := tail1.2.2.2.2.1
  have tail2_15 : TailFits 15 xs2 := tail1.2.2.2.2.2
  have tail2 : TailFits 17 xs2 := by
    cases xs2 with
    | nil => trivial
    | cons x rest =>
      obtain ⟨bt, _, tp, hodd, ep, tl⟩ := tail2_15
      have : x.1 ≠ 15 := fun h => by rw [h] at tp; exact absurd tp (by decide)
      obtain ⟨k, hk⟩ := hodd
      exact ⟨by omega, by omega, tp, ⟨k, hk⟩, ep, tl⟩
  obtain ⟨ne, sig, hdvd13, half⟩ := cofactor_facts_585 bound odd abundant primitive hn3 hv5 hv13 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have lu : xs2.length ≤ 12 := by
    by_contra! bad
    have h0 : 585 * pMin 17 12 ≤ b * q := by
      rw [ne]
      have h5p : 5 ≤ 5^v5 := Nat.le_self_pow (by omega) 5
      have h13p : 13 ≤ 13^v13 := Nat.le_self_pow (by omega) 13
      have hm_ge : 585 ≤ 9 * 5^v5 * 13^v13 := by
        have h1 : 45 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 h5p
        calc 585 = 45 * 13 := by decide
          _ ≤ 9 * 5^v5 * 13^v13 := Nat.mul_le_mul h1 h13p
      have hpm : pMin 17 12 ≤ number xs2 := (pMin_mono_length (by decide : 1 ≤ 17) (by omega)).trans (pMin_le tail2)
      exact Nat.mul_le_mul hm_ge hpm
    exact (by decide +kernel : ¬ 585 * pMin 17 12 < 10^21) (h0.trans_lt bound)
  have hprefix : Prefix 15 (9 * 5^v5 * 13^v13) (13 * powerSum 5 v5 * powerSum 13 v13) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h13 := h5.extend (j := v13) (by decide : 5 + 2 ≤ 13) (by decide)
    simpa only [one_mul, show (3 ^ 2 : ℕ) = 9 by decide, show powerSum 3 2 = 13 by decide] using h13
  have hprefix17 : Prefix 17 (9 * 5^v5 * 13^v13) (13 * powerSum 5 v5 * powerSum 13 v13) :=
    ⟨hprefix.eq, fun t tp td => by have := hprefix.lt t tp td; omega⟩
  have hmp : 0 < 9 * 5^v5 * 13^v13 := by positivity
  have hnlt_m : 9 * 5^v5 * 13^v13 * number xs2 < 10^21 := by rwa [← ne]
  have hab_m : 2 * (9 * 5^v5 * 13^v13 * number xs2) < 13 * powerSum 5 v5 * powerSum 13 v13 * divisorSum xs2 := by
    rwa [← ne, ← sig]
  have hprim_m : ∀ d ∈ (9 * 5^v5 * 13^v13 * number xs2).properDivisors, d.Deficient := by rwa [← ne]
  by_cases hv5_2 : 2 ≤ v5
  · -- Branch 1: v5 >= 2 (base 2925, gaps [2, 7, 11], mult=5, CAP_B=71B)
    obtain ⟨hcov, hle, hbk⟩ := seed_to_cov seed2925_pl.down
    have hbase : Scaled32 gaps2925 2925 := ⟨2696, hle, hcov⟩
    have hgb : ∀ z ∈ gaps2925, z ≤ 11 := by decide
    have s5 := lift_powers32 (dvd_refl _) (by decide) hbase Nat.prime_five
      (small_reserve_gen hgb Nat.prime_five (hbk 5 (by decide)) (by decide)) (v5 - 2)
    have s13 := lift_powers32 (dvd_mul_right 2925 (5^(v5 - 2))) (Nat.mul_pos (by decide) (by positivity)) s5
      (by decide : Nat.Prime 13) (small_reserve_gen hgb (by decide) (hbk 13 (by decide)) (by decide)) (v13 - 1)
    have hsc0 : Scaled32 gaps2925 (9 * 5^v5 * 13^v13) := by
      have e5 : 5^v5 = 25 * 5^(v5 - 2) := by rw [show (25 : ℕ) = 5^2 by decide, ← pow_add, show 2 + (v5 - 2) = v5 by omega]
      have e13 : 13^v13 = 13 * 13^(v13 - 1) := by rw [← pow_succ', show v13 - 1 + 1 = v13 by omega]
      rw [e5, e13]
      convert s13 using 1; ring
    have hfuel : 71000000000 ≤ 9 * 5^v5 * 13^v13 * 9^8 := by
      have h5p : 25 ≤ 5^v5 := by rw [show (25 : ℕ) = 5^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv5_2
      have h13p : 13 ≤ 13^v13 := Nat.le_self_pow (by omega) 13
      have h1 : 2925 ≤ 9 * 5^v5 * 13^v13 := by
        calc 2925 = 9 * 25 * 13 := by decide
          _ ≤ 9 * 5^v5 * 13^v13 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5p) h13p
      nlinarith [show (2925 * 9^8 : ℕ) ≥ 71000000000 by decide]
    have hok : 9 * 5^v5 * 13^v13 < 71000000000 → boot2925 8 17 (9 * 5^v5 * 13^v13) (13 * powerSum 5 v5 * powerSum 13 v13) = true := by
      intro hlt
      have hv5_lt : 9 * 5^v5 < 71000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
      have hv5_le14 : v5 - 1 ≤ 14 := by
        by_contra! bad
        have hge : 9 * 5^15 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
        exact (by decide : ¬ 9 * 5^15 < 71000000000) (hge.trans_lt hv5_lt)
      have hb5 := powers2_sound (by decide : 5 ≤ 5) hv5_2 (by decide : 0 < 9) hv5_le14 hv5_lt
        (by decide) (by decide) cert_boot2925
      exact powers_sound (by decide : 5 ≤ 13) hv13 (by positivity) (by decide) hlt hb5
    obtain ⟨u, hu, hcov_n⟩ := scale_tail_2925 hsc0 hmp hprefix17 le_rfl tail2 lu hfuel hok hnlt_m hab_m hprim_m
    rw [← ne] at hu hcov_n
    have hng : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ∉ gaps2925 := by
      intro hg
      simp only [gaps2925, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hdvd13 with ⟨k, hk⟩
      omega
    exact hcov_n _ (by omega) hng
  · have hv5_eq : v5 = 1 := by omega
    subst hv5_eq
    by_cases hv13_2 : 2 ≤ v13
    · -- Branch 2a: v5 = 1, v13 >= 2 (base 7605, gaps [2, 7, 11, 35], mult=8, CAP_B=90B)
      obtain ⟨hcov, hle, hbk⟩ := seed_to_cov seed7605_pl.down
      have hbase : Scaled32 gaps585 7605 := ⟨6626, hle, hcov⟩
      have hgb : ∀ z ∈ gaps585, z ≤ 35 := by decide
      have s13 := lift_powers32 (dvd_refl _) (by decide) hbase (by decide : Nat.Prime 13)
        (small_reserve_gen hgb (by decide) (hbk 13 (by decide)) (by decide)) (v13 - 2)
      have hsc0 : Scaled32 gaps585 (9 * 5^1 * 13^v13) := by
        have e13 : 13^v13 = 169 * 13^(v13 - 2) := by
          rw [show (169 : ℕ) = 13^2 by decide, ← pow_add, show 2 + (v13 - 2) = v13 by omega]
        rw [e13]; convert s13 using 1; ring
      have hfuel : 90000000000 ≤ 9 * 5^1 * 13^v13 * 9^8 := by
        have h13p : 169 ≤ 13^v13 := by rw [show (169 : ℕ) = 13^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv13_2
        have h1 : 7605 ≤ 9 * 5^1 * 13^v13 := by
          calc 7605 = 9 * 5^1 * 169 := by decide
            _ ≤ 9 * 5^1 * 13^v13 := Nat.mul_le_mul_left _ h13p
        nlinarith [show (7605 * 9^8 : ℕ) ≥ 90000000000 by decide]
      have hok : 9 * 5^1 * 13^v13 < 90000000000 → boot7605 8 17 (9 * 5^1 * 13^v13) (13 * powerSum 5 1 * powerSum 13 v13) = true := by
        intro hlt
        have hv13_le10 : v13 - 1 ≤ 10 := by
          by_contra! bad
          have hge : 45 * 13^11 ≤ 9 * 5^1 * 13^v13 := by
            have := Nat.pow_le_pow_right (by decide : 0 < 13) (show 11 ≤ v13 by omega)
            linarith [show 9 * 5^1 * 13^v13 = 45 * 13^v13 by ring, Nat.mul_le_mul_left 45 this]
          exact (by decide : ¬ 45 * 13^11 < 90000000000) (hge.trans_lt hlt)
        have hres := powers2_sound (by decide : 5 ≤ 13) hv13_2 (by decide : 0 < 45) hv13_le10
          (by simpa only [show (9 * 5^1 : ℕ) = 45 by decide] using hlt)
          (by decide) (by decide) cert_boot7605
        simpa only [show (9 * 5^1 : ℕ) = 45 by decide, show 13 * powerSum 5 1 = 78 by decide] using hres
      obtain ⟨u, hu, hcov_n⟩ := scale_tail_7605 hsc0 hmp hprefix17 le_rfl tail2 lu hfuel hok hnlt_m hab_m hprim_m
      rw [← ne] at hu hcov_n
      have hng : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ∉ gaps585 := by
        intro hg
        simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hdvd13 with ⟨k, hk⟩
        omega
      exact hcov_n _ (by omega) hng
    · -- Branch 2b: v5 = 1, v13 = 1 (base 585, t in [17, 127], mult=8, CAP_B=90B)
      have hv13_eq : v13 = 1 := by omega
      subst hv13_eq
      obtain _ | ⟨⟨t, e⟩, ys⟩ := xs2
      · simp at len
      have ⟨t17, _, tp, todd, ep, tl⟩ := tail2
      have h585_eq : 9 * 5^1 * 13^1 = 585 := by decide
      have h1092_eq : 13 * powerSum 5 1 * powerSum 13 1 = 1092 := by decide
      rw [h585_eq] at hnlt_m hab_m hprim_m ne
      rw [h1092_eq] at hab_m sig
      have ht_lt : t < 128 := by
        have powLim := (Nat.mul_le_mul_left 585 (power_min tail2)).trans_lt hnlt_m
        have cup := ceiling_bound lu tp.pos powLim (single_upper tail2 hab_m (by decide) rfl).1
        have hceil : ceiling 585 (1092 / (2 * 585 - 1092) + 1 + 1) 12 = 128 := by decide +kernel
        rw [hceil] at cup; exact cup
      obtain ⟨hcov585, hle585, _⟩ := seed_to_cov seed585_pl.down
      have hbase585 : Scaled32 gaps585 585 := ⟨464, hle585, hcov585⟩
      have hsc_t : Scaled32 gaps585 (585 * t^e) :=
        lift_powers32 (dvd_refl _) (by decide) hbase585 tp (reserve_585_t tp t17 (by omega) hcov585) e
      have hmp_t : 0 < 585 * t^e := by positivity
      have hpref_t : Prefix (t + 2) (585 * t^e) (1092 * powerSum t e) := by
        have h0 : Prefix 17 585 1092 := by simpa only [h585_eq, h1092_eq] using hprefix17
        exact h0.extend t17 tp
      have hfuel_t : 90000000000 ≤ 585 * t^e * 9^8 := by
        have htp : 17 ≤ t^e := t17.trans (Nat.le_self_pow ep.ne' t)
        have h1 : 585 * 17 ≤ 585 * t^e := Nat.mul_le_mul_left 585 htp
        nlinarith [show (585 * 17 * 9^8 : ℕ) ≥ 90000000000 by decide]
      have hok_t : 585 * t^e < 90000000000 → boot585 8 (t + 2) (585 * t^e) (1092 * powerSum t e) = true := by
        intro hlt
        have hv := range_sound cert_boot585 todd t17 ht_lt
        simp only [scanStep585, Bool.or_eq_true] at hv
        have nt : ¬(!rough t) = true := by rw [rough_sound tp (by omega)]; decide
        exact powers_sound (by omega) ep (by decide) (by decide) hlt (hv.resolve_left nt)
      have hnlt_t : 585 * t^e * number ys < 10^21 := by
        rw [number_cons, ← mul_assoc] at hnlt_m; exact hnlt_m
      have hab_t : 2 * (585 * t^e * number ys) < 1092 * powerSum t e * divisorSum ys := by
        simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using hab_m
      have hprim_t : ∀ d ∈ (585 * t^e * number ys).properDivisors, d.Deficient := by
        rw [number_cons, ← mul_assoc] at hprim_m; exact hprim_m
      have hne_t : b * q = 585 * t^e * number ys := by
        rw [number_cons, ← mul_assoc] at ne; exact ne
      obtain ⟨u, hu, hcov_n⟩ := scale_tail_585 hsc_t hmp_t hpref_t (by omega) tl (by simp only [List.length_cons] at lu; omega)
        hfuel_t hok_t hnlt_t hab_t hprim_t
      rw [← hne_t] at hu hcov_n
      have hng : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ∉ gaps585 := by
        intro hg
        simp only [gaps585, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hdvd13 with ⟨k, hk⟩
        omega
      exact hcov_n _ (by omega) hng

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro b q hv3 h5b hne5 h6 hn7b hn11b h13b hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b hn11b h13b hb hq largest bound odd abundant primitive three_n hgt4
  have hE_nat : (E : ℤ) = (((∑ d ∈ (b * q).divisors, d) - 2 * (b * q) : ℕ) : ℤ) := by
    have hsig : (ArithmeticFunction.sigma 1 (b * q) : ℕ) = ∑ d ∈ (b * q).divisors, d := by
      simp [ArithmeticFunction.sigma_apply]
    have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
    dsimp only [E, n]
    rw [hsig]; omega
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    refine Finset.mem_filter.mpr ⟨hT hd, ?_⟩
    have hd_le : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    rw [hE_nat, ← eT]; exact_mod_cast hd_le
  · rw [hE_nat, ← eT]; simp
