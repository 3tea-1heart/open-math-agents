import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powLoop 5 cap (fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 13365 48 8 (C.q+2) m s) 13 75 124 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powLoop 5 cap (fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.q+2) m s) 13 75 124 4

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true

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

def bootBody2 (C : Case) (m s : ℕ) : Bool :=
  bootstrap 13365 48 8 (C.q+2) m s

def bootQ2 (C : Case) (m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (bootBody2 C)

def bootP2 (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (bootQ2 C)

def gapBody2 (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.q+2) m s

def gapQ2 (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (gapBody2 C z)

def gapP2 (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (gapQ2 C z)

def bootStepPred (minM mult i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2))

theorem boot_from_testOdd {minM mult i b m s count start : ℕ}
    (hpre : (Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred minM mult i m s) count start = true) :
    bootstrap minM mult (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold bootstrap
  rw [hpre, hr]
  simp

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k minRem m s) count start = true) :
    walk z (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk step
  dsimp only
  rw [hhead, hr]
  simp

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_false_iff,Nat.blt_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux)
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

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


theorem powers3_sound {p cap : ℕ} {f : ℕ → ℕ → Bool} {m s s₀ j : ℕ}
    (_pl : 5 ≤ p) (jp : 3 ≤ j) (_mp : 0 < m) (_hcap : cap ≤ 10^21)
    (lt : m * p ^ j < cap)
    (ok : powLoop p cap f 13 (m * p ^ 2) (s * powerSum p 2) s₀ = true)
    (hs₀ : s = s₀) (hj15 : j ≤ 15) :
    f (m * p ^ j) (s * powerSum p j) = true := by
  subst hs₀
  have h1 : ∀ t, 1 ≤ t → t ≤ 13 → m * p ^ (t + 2) < cap →
      powLoop p cap f 13 (m * p ^ 2) (s * powerSum p 2) s = true →
      f (m * p ^ (t + 2)) (s * powerSum p (t + 2)) = true := by
    intro t ht ht13 hlt hok
    have go : ∀ k u m0 s0, 1 ≤ u → u ≤ k → m0 * p ^ u < cap →
        powLoop p cap f k m0 s0 s = true →
        f (m0 * p ^ u) (s0 * p ^ u + s * powerSum p (u - 1)) = true := by
      intro k
      induction k with
      | zero => intro u _ _ hu hle; omega
      | succ k ih =>
        intro u m0 s0 hu hle hlt' hok'
        simp only [powLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok'
        have hstep : m0 * p < cap := by
          have hp1 : p ≤ p ^ u := Nat.le_self_pow (by omega) p
          exact lt_of_le_of_lt (Nat.mul_le_mul_left m0 hp1) hlt'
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
              | succ r =>
                simp only [Nat.add_sub_cancel]
                rw [powerSum, add_comm]
            rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]
            ring
          rw [hm_eq, hs_eq] at hres
          exact hres
    have hres := go 13 t (m * p ^ 2) (s * powerSum p 2) ht ht13
      (by rw [mul_assoc, ← pow_add, show 2 + t = t + 2 by omega]; exact hlt) hok
    have hm_eq : m * p ^ 2 * p ^ t = m * p ^ (t + 2) := by rw [mul_assoc, ← pow_add, add_comm]
    have hs_eq : s * powerSum p 2 * p ^ t + s * powerSum p (t - 1) = s * powerSum p (t + 2) := by
      have hkey : ∀ r, 1 ≤ r → powerSum p (r + 2) = powerSum p 2 * p ^ r + powerSum p (r - 1) := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ih =>
          rcases r with _ | r
          · simp [powerSum]; ring
          · rw [show r + 1 + 1 + 2 = (r + 1 + 2) + 1 by omega, powerSum_succ_mul, ih (by omega)]
            simp only [Nat.add_sub_cancel]
            rw [powerSum_succ_mul p r, pow_succ]
            ring
      rw [hkey t ht]; ring
    rw [hm_eq, hs_eq] at hres
    exact hres
  have ht1 : 1 ≤ j - 2 := by omega
  have ht13 : j - 2 ≤ 13 := by omega
  have hj_eq : j - 2 + 2 = j := by omega
  have res := h1 (j - 2) ht1 ht13 (by rwa [hj_eq]) ok
  rwa [hj_eq] at res

theorem hasSmallFactor_sound {lim y : ℕ} (h : hasSmallFactor lim y = true) :
    ¬ y.Coprime lim.factorial := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨q, hqm, hqle, hqmod⟩ := h
  have hqp : q.Prime := by
    revert hqm
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have hqd1 : q ∣ y := Nat.dvd_of_mod_eq_zero hqmod
  have hqd2 : q ∣ lim.factorial := hqp.dvd_factorial.mpr hqle
  intro hcop
  have h1 := Nat.dvd_gcd hqd1 hqd2
  rw [hcop.gcd_eq_one] at h1
  exact hqp.not_dvd_one h1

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

theorem walk_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k minRem b m s = true) (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      simp only [List.length_nil] at hmin
      rw [div] at ok
      omega
    | cons x xs =>
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s/(2*m-s)+1) * max b (s/(2*m-s)+1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s/(2*m-s)+1)) * (max b (s/(2*m-s)+1)) ≤ number ((t,e)::(p,j)::xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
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

theorem bootstrap_bound {minM mult b m s i : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<220000000000) : minM ≤ m ∧ (s+1152≤2*m ∨ mult * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {minM mult b m s i t e : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<220000000000) : bootstrap minM mult (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 375*C.p*C.q

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 17 ≤ C.p ∧ 19 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,5,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,5,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (17 ≤ C.p ∧ 19 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,5,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,5,C.p,C.q], bankOK ((L++D).take 14) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [3,5,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · calc 36 * 3 ≤ 375 * 17 * 19 := by decide
        _ ≤ 375 * C.p * C.q := by gcongr
    · calc 36 * 5 ≤ 375 * 17 * 19 := by decide
        _ ≤ 375 * C.p * C.q := by gcongr
    · calc 36 * C.p ≤ 375 * C.p * 19 := by omega
        _ ≤ 375 * C.p * C.q := by gcongr
    · calc 36 * C.q ≤ 375 * 17 * C.q := by omega
        _ ≤ 375 * C.p * C.q := by gcongr
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case17_19 : Case := ⟨17,19,[2, 7, 10, 11, 12, 13, 14]⟩
def case17_23 : Case := ⟨17,23,[2, 7, 10, 11, 12, 13, 14]⟩
def case17_29 : Case := ⟨17,29,[2, 7, 10, 11, 12, 13, 14, 27, 39]⟩
def case17_31 : Case := ⟨17,31,[2, 7, 10, 11, 12, 13, 14, 27]⟩
def case17_37 : Case := ⟨17,37,[2, 7, 10, 11, 12, 13, 14, 27, 39, 64]⟩
def case17_41 : Case := ⟨17,41,[2, 7, 10, 11, 12, 13, 14, 27, 39, 53]⟩
def case17_43 : Case := ⟨17,43,[2, 7, 10, 11, 12, 13, 14, 27, 39, 53]⟩
def case17_47 : Case := ⟨17,47,[2, 7, 10, 11, 12, 13, 14, 27, 39]⟩
def case17_53 : Case := ⟨17,53,[2, 7, 10, 11, 12, 13, 14, 27, 39, 64]⟩
def case17_59 : Case := ⟨17,59,[2, 7, 10, 11, 12, 13, 14, 27, 39, 53]⟩
def case19_23 : Case := ⟨19,23,[2, 7, 10, 11, 12, 13, 14, 17, 36, 55]⟩
def case19_29 : Case := ⟨19,29,[2, 7, 10, 11, 12, 13, 14, 17, 36]⟩
def case19_31 : Case := ⟨19,31,[2, 7, 10, 11, 12, 13, 14, 17]⟩
def case19_37 : Case := ⟨19,37,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 51, 54, 69]⟩
def case19_41 : Case := ⟨19,41,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 51, 54, 55]⟩
def case19_43 : Case := ⟨19,43,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 54, 55, 56]⟩
def case19_47 : Case := ⟨19,47,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 54]⟩
def case19_53 : Case := ⟨19,53,[2, 7, 10, 11, 12, 13, 14, 17, 32, 36, 51, 55, 70, 89]⟩
def case23_29 : Case := ⟨23,29,[2, 7, 10, 11, 12, 13, 14, 17, 22, 36, 65]⟩
def case23_31 : Case := ⟨23,31,[2, 7, 10, 11, 12, 13, 14, 17, 22, 86]⟩
def case23_37 : Case := ⟨23,37,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 50, 59]⟩
def case23_41 : Case := ⟨23,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 37, 55, 58]⟩
def case23_43 : Case := ⟨23,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 37, 50, 55, 60, 65]⟩
def case23_47 : Case := ⟨23,47,[2, 7, 10, 11, 12, 13, 14, 17, 22, 35, 36, 37, 58, 59, 60, 61, 82]⟩
def case29_31 : Case := ⟨29,31,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 42, 67, 82]⟩
def case29_37 : Case := ⟨29,37,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 51, 64]⟩
def case29_41 : Case := ⟨29,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 51, 68, 97]⟩
def case29_43 : Case := ⟨29,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 36, 39, 42, 56, 65, 82, 85, 114]⟩
def case31_37 : Case := ⟨31,37,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27]⟩
def case31_41 : Case := ⟨31,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 38, 53, 58, 63, 68]⟩
def case31_43 : Case := ⟨31,43,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 38, 42, 53, 70, 85]⟩
def case37_41 : Case := ⟨37,41,[2, 7, 10, 11, 12, 13, 14, 17, 22, 27, 32, 35, 36, 39, 51, 54, 73, 88, 92, 110]⟩
def casesList := [case17_19, case17_23, case17_29, case17_31, case17_37, case17_41, case17_43, case17_47, case17_53, case17_59, case19_23, case19_29, case19_31, case19_37, case19_41, case19_43, case19_47, case19_53, case23_29, case23_31, case23_37, case23_41, case23_43, case23_47, case29_31, case29_37, case29_41, case29_43, case31_37, case31_41, case31_43, case37_41]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap 13365 48 i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 48 * t ≤ 48 * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left 48 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap 13365 48 i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m*(9*9^j) = m*9^(j+1) := by rw [pow_succ']
        have h3 : m*(t^e*9^j) = m*t^e*9^j := by ring
        simp only [Nat.add_sub_cancel]
        omega
    have safe : m*t^e<220000000000 → bootstrap 13365 48 (i-1) (t+2) (m*t^e) (s*powerSum t e)=true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim

def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 1 ≤ r ∧
    a*b*pMin c r ≤ 2666666666666666666 ∧
    6*((a-1)*(b-1)*pDen c r) < 5*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 2666666666666666666)
    (hi : 6*number ((p,i)::(q,j)::xs) < 5*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (6:ℚ)/5 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 5]; exact hi : 6*number ys < divisorSum ys*5)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (6:ℚ)/5 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (5:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def candidates_pl : PLift (∀ p ∈ List.range 40, 17 ≤ p → p.Prime →
    ∀ q ∈ List.range 60, p+2 ≤ q → q.Prime →
    possiblePair p q (q+2) → ∃ C ∈ casesList, p = C.p ∧ q = C.q) := ⟨by decide +kernel⟩

theorem candidates : ∀ p ∈ List.range 40, 17 ≤ p → p.Prime →
    ∀ q ∈ List.range 60, p+2 ≤ q → q.Prime →
    possiblePair p q (q+2) → ∃ C ∈ casesList, p = C.p ∧ q = C.q := candidates_pl.down

theorem chooseCase {p q : ℕ} (pl : 17 ≤ p) (pp : p.Prime) (pq : p+2 ≤ q) (qp : q.Prime)
    (poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c) :
    ∃ C ∈ casesList, p = C.p ∧ q = C.q := by
  have pu : p < 40 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 40 42 44)
      (poss 40 42 44 (by decide) (by decide) (by decide) bad (by omega) (by omega))
  have qu : q < 60 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 17 60 62)
      (poss 17 60 62 (by decide) (by decide) (by decide) pl bad (by omega))
  exact candidates p (List.mem_range.mpr pu) pl pp q (List.mem_range.mpr qu) pq qp
    (poss p q _ (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl)

theorem powerSum_five (a : ℕ) : 4*powerSum 5 a+1=5^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => rw [powerSum_succ_mul,pow_succ]; omega

theorem cofactor_facts {n v5 : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (he3 : n.factorization 3 = 1) (he5 : 3 ≤ v5) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: xs) :
    n = 3 * 5^v5 * number xs ∧
    0 < number xs ∧ number xs ≤ 2666666666666666666 ∧ 6 * number xs < 5 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 5 v5 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid5.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid5.2).2⟩
  have validPrev5 : PrimeCoordinates ((3, 1) :: (5, v5 - 1) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.prime_five
        · exact validTail.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact (List.pairwise_cons.mp valid.2).1 y (List.mem_cons_of_mem _ hy),
        List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid5.2).1 y hy, validTail.2⟩⟩
  have validNo5 : PrimeCoordinates ((3, 1) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact validTail.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y (List.mem_cons_of_mem _ hy), validTail.2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 5^v5 * number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, pow_one] at h
    linarith [show 3 * (5^v5 * number xs) = 3 * 5^v5 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 5 v5 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 1 * (powerSum 5 v5 * divisorSum xs) = ∑ d ∈ (3^1 * (5^v5 * number xs)).divisors, d at h
    have hn' : 3^1 * (5^v5 * number xs) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 1 = 4 by decide] at h
    linarith [show 4 * (powerSum 5 v5 * divisorSum xs) = 4 * powerSum 5 v5 * divisorSum xs by ring]
  have abundant : 2 * (3 * 5^v5 * number xs) < 4 * powerSum 5 v5 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    rwa [sigmaEq, nEq] at h
  have g5 := powerSum_five v5
  rw [pow_succ] at g5
  have low : 6 * number xs < 5 * divisorSum xs := by
    by_contra! bad
    have h1 : 4 * powerSum 5 v5 < 5 * 5^v5 := by omega
    have h2 : 4 * powerSum 5 v5 * divisorSum xs ≤ 5 * 5^v5 * divisorSum xs :=
      Nat.mul_le_mul_right _ h1.le
    have h3 : 5 * 5^v5 * divisorSum xs ≤ 6 * 5^v5 * number xs := by
      have := Nat.mul_le_mul_left (5^v5) bad; linarith
    linarith [show 2 * (3 * 5^v5 * number xs) = 6 * 5^v5 * number xs by ring]
  have powCap : 125 ≤ 5^v5 := Nat.pow_le_pow_right (by decide : 0 < 5) he5
  have mBound : 375 * number xs ≤ n := by
    rw [nEq]
    have := Nat.mul_le_mul_right (number xs) (Nat.mul_le_mul_left 3 powCap)
    linarith [show 3 * 125 * number xs = 375 * number xs by ring]
  -- Prove 4 * z ≤ n via d5 = n / 5 (5^v5 vs 5^(v5-1)) and c' = 3 * number xs!
  have powRel : 5^v5 = 5 * 5^(v5 - 1) := by rw [← pow_succ']; congr 1; omega
  let d5 := number ((3, 1) :: (5, v5 - 1) :: xs)
  have nPrev5 : n = 5 * d5 := by
    rw [nEq, powRel]
    dsimp [d5, number_cons]; ring
  have prop5 : d5 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, nPrev5]
    exact ⟨dvd_mul_left d5 5, by have : 0 < d5 := number_pos validPrev5.1; omega⟩
  have def5 := (deficient_iff_divisorSum_lt validPrev5).mp (hprim d5 prop5)
  change powerSum 3 1 * (powerSum 5 (v5 - 1) * divisorSum xs) < 2 * (3^1 * (5^(v5 - 1) * number xs)) at def5
  rw [show powerSum 3 1 = 4 by decide, pow_one] at def5
  let c' := number ((3, 1) :: xs)
  have hc'_eq : c' = 3 * number xs := by dsimp [c', number_cons]
  have hnc' : n = 5^v5 * c' := by rw [nEq, hc'_eq]; ring
  have propc' : c' ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnc']
    exact ⟨dvd_mul_left c' (5^v5), by have : 0 < c' := number_pos validNo5.1; nlinarith⟩
  have defc' := (deficient_iff_divisorSum_lt validNo5).mp (hprim c' propc')
  change powerSum 3 1 * divisorSum xs < 2 * (3^1 * number xs) at defc'
  rw [show powerSum 3 1 = 4 by decide, pow_one] at defc'
  have e5_step : powerSum 5 v5 = 5 * powerSum 5 (v5 - 1) + 1 := by
    rw [← powerSum_succ_mul, show v5 - 1 + 1 = v5 by omega]
  have ex : 4 * powerSum 5 v5 * divisorSum xs < 2 * n + 4 * divisorSum xs := by
    rw [e5_step, nEq, powRel]
    nlinarith
  refine ⟨nEq, mp, by norm_num at hn; omega, low, sigmaEq, ?_⟩
  rw [sigmaEq]
  have h4s : 4 * divisorSum xs < 6 * number xs := by omega
  omega

theorem first_lift {C : Case} {v5 i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (hv5 : 3 ≤ v5) (ip : 0 < i) (jp : 0 < j) : Scaled C (3 * 5^v5 * C.p^i * C.q^j) := by
  have bp : 0 < C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have s5 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 5)
    (small_reserve hm (by decide) (by simp)) (v5 - 3)
  have sp := lift_powers (dvd_mul_right C.base (5^(v5 - 3))) (Nat.mul_pos bp (by positivity)) s5 pp
    (small_reserve hm pp (by simp)) (i - 1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (5^(v5 - 3))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j - 1)
  have e5 : 5^v5 = 125 * 5^(v5 - 3) := by
    rw [show (125 : ℕ) = 5^3 by decide, ← pow_add, show 3 + (v5 - 3) = v5 by omega]
  have ep : C.p^i = C.p * C.p^(i - 1) := by rw [← pow_succ', show i - 1 + 1 = i by omega]
  have eq : C.q^j = C.q * C.q^(j - 1) := by rw [← pow_succ', show j - 1 + 1 = j by omega]
  rw [e5, ep, eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {v5 i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (hv5_lo : 3 ≤ v5) (hv5_hi : v5 ≤ 15) (ip : 0 < i) (jp : 0 < j)
    (lt : 3 * 5^v5 * C.p^i * C.q^j * C.q < 10^21) :
    let m := 3 * 5^v5 * C.p^i * C.q^j
    let s := 4 * powerSum 5 v5 * powerSum C.p i * powerSum C.q j
    bootstrap 13365 48 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 1 (C.q+2) m s = true := by
  obtain ⟨pl, ql⟩ := hm.lower
  have cap : (10^21-1)/C.q+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.q; omega
  have small : 3 * 5^v5 * C.p^i * C.q^j < (10^21-1)/C.q+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.q)).mpr (by omega))
  have pp' : 0 < C.p^i := by positivity
  have pq' : 0 < C.q^j := by positivity
  have ok1' : powLoop 5 ((10^21-1)/C.q+1) (fun m s => powers C.p ((10^21-1)/C.q+1) m s fun m s =>
      powers C.q ((10^21-1)/C.q+1) m s fun m s => bootstrap 13365 48 8 (C.q+2) m s) 13 (3 * 5^2) (4 * powerSum 5 2) 4 = true := by
    have h0 := ok.1; unfold scanBoot at h0
    simpa only [show (3 * 5^2 : ℕ) = 75 by decide, show 4 * powerSum 5 2 = 124 by decide] using h0
  have b1 := powers3_sound (by decide : 5 ≤ 5) hv5_lo (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp' pq')).trans_lt (by rw [← Nat.mul_assoc]; exact small)) ok1' rfl hv5_hi
  have b2 := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq').trans_lt small) b1
  have b3 := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small b2
  refine ⟨b3, ?_⟩
  intro z hz mod4 dvd
  have ok2' : powLoop 5 ((10^21-1)/C.q+1) (fun m s => powers C.p ((10^21-1)/C.q+1) m s fun m s =>
      powers C.q ((10^21-1)/C.q+1) m s fun m s =>
        ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.q+2) m s)
      13 (3 * 5^2) (4 * powerSum 5 2) 4 = true := by
    have h0 := ok.2 z hz; unfold scanGap at h0
    simpa only [show (3 * 5^2 : ℕ) = 75 by decide, show 4 * powerSum 5 2 = 124 by decide] using h0
  have g1 := powers3_sound (by decide : 5 ≤ 5) hv5_lo (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp' pq')).trans_lt (by rw [← Nat.mul_assoc]; exact small)) ok2' rfl hv5_hi
  have g2 := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq').trans_lt small) g1
  have x := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small g2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h, u⟩ | v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {v5 i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p + 2 ≤ C.q) (hv5_lo : 3 ≤ v5) (hv5_hi : v5 ≤ 15) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q + 2) ((t, e) :: xs)) (rep : LastSingle ((t, e) :: xs))
    (lu : xs.length + 1 ≤ 12) (zp : 0 < z) (odd : Odd (3 * 5^v5 * C.p^i * C.q^j * number ((t, e) :: xs))) :
    let m := 3 * 5^v5 * C.p^i * C.q^j
    let s := 4 * powerSum 5 v5 * powerSum C.p i * powerSum C.q j
    let n := m * number ((t, e) :: xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s * divisorSum ((t, e) :: xs) = 2 * n + z →
    4 * z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl, ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.q + 2) m s := by
    have h : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h.extend (j := 1) le_rfl Nat.prime_three
    have h5 := h3.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have hp := h5.extend (j := i) (by omega : 5 + 2 ≤ C.p) pp
    have hq := hp.extend (j := j) pq qp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hq
  have cap : m * C.q < 10^21 := by
    have lb := fit.1
    have pc : C.q ≤ number ((t, e) :: xs) :=
      (by omega : C.q ≤ t).trans ((Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK hv5_lo hv5_hi ip jp cap
  have init := first_lift hm pp qp hv5_lo ip jp
  have enough : 220000000000 ≤ m * 9^8 := by
    have h : 121125 ≤ m := by
      dsimp only [m]
      have h5 : 125 ≤ 5^v5 := Nat.pow_le_pow_right (by decide : 0 < 5) hv5_lo
      have hp' := pl.trans (Nat.le_self_pow ip.ne' _)
      have hq' := ql.trans (Nat.le_self_pow jp.ne' _)
      calc 121125 = 3 * 125 * 17 * 19 := by decide
        _ ≤ 3 * 5^v5 * C.p^i * C.q^j := by gcongr
    omega
  have ab : 2 * n < s * divisorSum ((t, e) :: xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4 * u := uh; omega)
  intro gap
  have sz : z < s := by
    have p0 : 125 ≤ powerSum 5 v5 := (Nat.pow_le_pow_right (by decide : 0 < 5) hv5_lo).trans (pow_le_sum _ _)
    have p1 : 500 * 17 ≤ 4 * powerSum 5 v5 * powerSum C.p i := by
      have hp' := (pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _)
      have : 500 ≤ 4 * powerSum 5 v5 := by omega
      exact Nat.mul_le_mul this hp'
    have p2 := Nat.le_mul_of_pos_right (4 * powerSum 5 v5 * powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2 * m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2 * m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t, e) :: xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z % 4 = 2 := by
    intro h
    obtain ⟨v', hv'⟩ := dvd_mul_of_dvd_left h (divisorSum ((t, e) :: xs))
    obtain ⟨u', hu'⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) (by omega) (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n v5 p q t i j e : ℕ} {xs : Coordinates} (he3 : n.factorization 3 = 1)
    (hv5_lo : 3 ≤ v5) (hv5_hi : v5 ≤ 15)
    (hn : n < 10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: (p, i) :: (q, j) :: (t, e) :: xs)
    (fit : TailFits 7 ((p, i) :: (q, j) :: (t, e) :: xs)) (hp_ge : 17 ≤ p) (rep : LastSingle ((t, e) :: xs)) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n := by
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hn odd ha prim he3 hv5_lo coords
  have lu : xs.length + 1 < 12 := by
    by_contra! bad
    have fit13 : TailFits 13 ((p, i) :: (q, j) :: (t, e) :: xs) := ⟨by omega, fit.2⟩
    have ub := pMin_le fit13
    have ld : 13 ≤ ((p, i) :: (q, j) :: (t, e) :: xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 13 13 ≤ 2666666666666666666) h
  obtain ⟨pl, _, pp, _, ip, pq, _, qp, _, jp, tl⟩ := fit
  have poss : ∀ a b c : ℕ, 1 < a → 1 < b → 1 < c → a ≤ p → b ≤ q → c ≤ q + 2 → possiblePair a b c := by
    intro a b c ha' hb' hc' ap bq cq
    exact window (xs := (t, e) :: xs) pp qp ip jp (by simp) lu positive cap high ha' hb' hc' ap bq
      ⟨cq.trans tl.1, tl.2⟩
  obtain ⟨C, mem, rfl, rfl⟩ := chooseCase hp_ge pp pq qp poss
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2 * n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2 * n + z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3 * 5^v5 * C.p^i * C.q^j * number ((t, e) :: xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp qp pq hv5_lo hv5_hi ip jp tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (h3 : b.factorization 3 ≤ 1) (h5b : 5 ∣ b)
    (hv5_lo : 3 ≤ b.factorization 5) (hv5_hi : b.factorization 5 < 16) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q) (many : 4 < (b * q).primeFactors.card) :
    let n := b * q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n := by
  let n := b * q
  change 4 < n.primeFactors.card at many
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h3b : 3 ∣ b := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.three_dvd_b b q h5b hb hq largest three_n
  have hv3_eq : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
  have q5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  obtain ⟨xs, coords, hfive⟩ := primeCoordinates_three odd three_n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge, np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; linarith
    · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n; rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single_all := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n; rw [coords, List.length_cons] at h; omega
  have hn3 : n.factorization 3 = 1 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simpa [q3.ne, q3.ne'] using hv3_eq
  have hn5 : n.factorization 5 = b.factorization 5 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simp [q5.ne]
  obtain _ | ⟨⟨p5, v5⟩, xs1⟩ := xs
  · simp at len
  have hp5_eq : p5 = 5 ∧ v5 = b.factorization 5 := by
    have h5mem : (5, b.factorization 5) ∈ (p5, v5) :: xs1 := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
      rw [coords, hn5] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact ⟨h1.symm, h2.symm⟩
    · have hlt : p5 < 5 := (List.pairwise_cons.mp sorted).1 _ h
      have := tail.1; omega
  rcases hp5_eq with ⟨rfl, rfl⟩
  have hv5_lo_n : 3 ≤ b.factorization 5 := hv5_lo
  have hv5_hi_n : b.factorization 5 ≤ 15 := by omega
  have sorted1 : xs1.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted).2
  have tail1 : TailFits 7 xs1 := tail.2.2.2.2.2
  obtain _ | ⟨⟨p, i⟩, xs2⟩ := xs1
  · simp at len
  obtain _ | ⟨⟨v, l⟩, xs3⟩ := xs2
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs3
  · simp at len
  have single : LastSingle ((t, e) :: ys) := single_all
  have hp_ge : 17 ≤ p := by
    have hppr : p.Prime := tail1.2.2.1
    have hpt : p < t := (List.pairwise_cons.mp sorted1).1 (t, e) (by simp)
    have htq : t ≤ q := xmax (t, e) (by simp)
    have hpb : p ∣ b := by
      have hpmem : (p, i) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpn : p ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      rcases hppr.dvd_mul.mp hpn with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hppr hq).mp h; linarith
    have hp7 : 7 ≤ p := tail1.1
    have hpodd : Odd p := tail1.2.2.2.1
    obtain ⟨kp, hkp⟩ := hpodd
    have : p ≠ 7 := fun h => hn7b (h ▸ hpb)
    have : p ≠ 9 := fun h => by subst h; exact absurd hppr (by decide)
    have : p ≠ 11 := fun h => hn11b (h ▸ hpb)
    have : p ≠ 13 := fun h => hn13b (h ▸ hpb)
    have : p ≠ 15 := fun h => by subst h; exact absurd hppr (by decide)
    omega
  exact select_case certificate hn3 hv5_lo_n hv5_hi_n bound odd abundant primitive coords tail1 hp_ge single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_19_pl : PLift (Seeded case17_19) := ⟨
  start (g:=14) (k:=70) (n:=30825) (last:=25)
    (L:=[1, 3, 5, 15, 17, 19, 25]) (D:=[51, 57, 75, 85, 95, 125, 255, 285, 323, 375, 425, 475, 969, 1275, 1425, 1615, 2125, 2375, 4845, 6375, 7125]) (by decide +kernel)⟩
theorem seed17_19 : Seeded case17_19 := seed17_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 121125 224640) 4 21 = true) := ⟨by decide +kernel⟩
theorem boot17_19_bo_8 : testOdd (bootStepPred 13365 48 7 121125 224640) 4 21 = true := boot17_19_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 121125 224640) 7 29 = true) := ⟨by decide +kernel⟩
theorem boot17_19_bo_9 : testOdd (bootStepPred 13365 48 7 121125 224640) 7 29 = true := boot17_19_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_bo_10_pl : PLift (testOdd (bootStepPred 13365 48 7 121125 224640) 28 43 = true) := ⟨by decide +kernel⟩
theorem boot17_19_bo_10 : testOdd (bootStepPred 13365 48 7 121125 224640) 28 43 = true := boot17_19_bo_10_pl.down

theorem boot17_19_bc_11 : testOdd (bootStepPred 13365 48 7 121125 224640) 11 21 = true := testOdd_split_eq (by decide) (by decide) boot17_19_bo_8 boot17_19_bo_9

theorem boot17_19_bc_12 : testOdd (bootStepPred 13365 48 7 121125 224640) 39 21 = true := testOdd_split_eq (by decide) (by decide) boot17_19_bc_11 boot17_19_bo_10

theorem boot17_19_b8_7 : bootstrap 13365 48 8 (case17_19.q+2) 121125 224640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot17_19_bc_12

theorem boot17_19_BL2h1_6 : (Nat.ble ((10^21-1)/case17_19.q+1) 121125 || (bootBody2 case17_19) 121125 224640) = true := or_right_true boot17_19_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_BL2h2_13_pl : PLift (powLoop case17_19.q ((10^21-1)/case17_19.q+1) (bootBody2 case17_19) 29 121125 224640 11232 = true) := ⟨by decide +kernel⟩
theorem boot17_19_BL2h2_13 : powLoop case17_19.q ((10^21-1)/case17_19.q+1) (bootBody2 case17_19) 29 121125 224640 11232 = true := boot17_19_BL2h2_13_pl.down

theorem boot17_19_BL2_5 : powLoop case17_19.q ((10^21-1)/case17_19.q+1) (bootBody2 case17_19) 30 6375 11232 11232 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_19_BL2h1_6 boot17_19_BL2h2_13

theorem boot17_19_BL1h1_4 : (Nat.ble ((10^21-1)/case17_19.q+1) 6375 || (bootQ2 case17_19) 6375 11232) = true := or_right_true boot17_19_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_BL1h2_14_pl : PLift (powLoop case17_19.p ((10^21-1)/case17_19.q+1) (bootQ2 case17_19) 29 6375 11232 624 = true) := ⟨by decide +kernel⟩
theorem boot17_19_BL1h2_14 : powLoop case17_19.p ((10^21-1)/case17_19.q+1) (bootQ2 case17_19) 29 6375 11232 624 = true := boot17_19_BL1h2_14_pl.down

theorem boot17_19_BL1_3 : powLoop case17_19.p ((10^21-1)/case17_19.q+1) (bootQ2 case17_19) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_19_BL1h1_4 boot17_19_BL1h2_14

theorem boot17_19_BL0h1_2 : (Nat.ble ((10^21-1)/case17_19.q+1) 375 || (bootP2 case17_19) 375 624) = true := or_right_true boot17_19_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_bo_22_pl : PLift (testOdd (bootStepPred 13365 48 7 605625 1124640) 8 21 = true) := ⟨by decide +kernel⟩
theorem boot17_19_bo_22 : testOdd (bootStepPred 13365 48 7 605625 1124640) 8 21 = true := boot17_19_bo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_bo_23_pl : PLift (testOdd (bootStepPred 13365 48 7 605625 1124640) 31 37 = true) := ⟨by decide +kernel⟩
theorem boot17_19_bo_23 : testOdd (bootStepPred 13365 48 7 605625 1124640) 31 37 = true := boot17_19_bo_23_pl.down

theorem boot17_19_bc_24 : testOdd (bootStepPred 13365 48 7 605625 1124640) 39 21 = true := testOdd_split_eq (by decide) (by decide) boot17_19_bo_22 boot17_19_bo_23

theorem boot17_19_b8_21 : bootstrap 13365 48 8 (case17_19.q+2) 605625 1124640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot17_19_bc_24

theorem boot17_19_BL2h1_20 : (Nat.ble ((10^21-1)/case17_19.q+1) 605625 || (bootBody2 case17_19) 605625 1124640) = true := or_right_true boot17_19_b8_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_BL2h2_25_pl : PLift (powLoop case17_19.q ((10^21-1)/case17_19.q+1) (bootBody2 case17_19) 29 605625 1124640 56232 = true) := ⟨by decide +kernel⟩
theorem boot17_19_BL2h2_25 : powLoop case17_19.q ((10^21-1)/case17_19.q+1) (bootBody2 case17_19) 29 605625 1124640 56232 = true := boot17_19_BL2h2_25_pl.down

theorem boot17_19_BL2_19 : powLoop case17_19.q ((10^21-1)/case17_19.q+1) (bootBody2 case17_19) 30 31875 56232 56232 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_19_BL2h1_20 boot17_19_BL2h2_25

theorem boot17_19_BL1h1_18 : (Nat.ble ((10^21-1)/case17_19.q+1) 31875 || (bootQ2 case17_19) 31875 56232) = true := or_right_true boot17_19_BL2_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_BL1h2_26_pl : PLift (powLoop case17_19.p ((10^21-1)/case17_19.q+1) (bootQ2 case17_19) 29 31875 56232 3124 = true) := ⟨by decide +kernel⟩
theorem boot17_19_BL1h2_26 : powLoop case17_19.p ((10^21-1)/case17_19.q+1) (bootQ2 case17_19) 29 31875 56232 3124 = true := boot17_19_BL1h2_26_pl.down

theorem boot17_19_BL1_17 : powLoop case17_19.p ((10^21-1)/case17_19.q+1) (bootQ2 case17_19) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_19_BL1h1_18 boot17_19_BL1h2_26

theorem boot17_19_BL0h1_16 : (Nat.ble ((10^21-1)/case17_19.q+1) 1875 || (bootP2 case17_19) 1875 3124) = true := or_right_true boot17_19_BL1_17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_19_BL0h2_27_pl : PLift (powLoop 5 ((10^21-1)/case17_19.q+1) (bootP2 case17_19) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem boot17_19_BL0h2_27 : powLoop 5 ((10^21-1)/case17_19.q+1) (bootP2 case17_19) 11 1875 3124 4 = true := boot17_19_BL0h2_27_pl.down

theorem boot17_19_BL0h2_15 : powLoop 5 ((10^21-1)/case17_19.q+1) (bootP2 case17_19) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_19_BL0h1_16 boot17_19_BL0h2_27

theorem boot17_19_btop_1 : powLoop 5 ((10^21-1)/case17_19.q+1) (bootP2 case17_19) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_19_BL0h1_2 boot17_19_BL0h2_15

theorem boot17_19 : scanBoot case17_19 = true := boot17_19_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_2_pl : PLift (scanGap case17_19 2 = true) := ⟨by decide +kernel⟩
theorem gap17_19_2 : scanGap case17_19 2 = true := gap17_19_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_7_pl : PLift (scanGap case17_19 7 = true) := ⟨by decide +kernel⟩
theorem gap17_19_7 : scanGap case17_19 7 = true := gap17_19_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_10_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_19.q+1) 375 || (gapP2 case17_19 10) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap17_19_10_GL0h1_2 : (Nat.ble ((10^21-1)/case17_19.q+1) 375 || (gapP2 case17_19 10) 375 624) = true := gap17_19_10_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_10_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_19.q+1) 1875 || (gapP2 case17_19 10) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap17_19_10_GL0h1_4 : (Nat.ble ((10^21-1)/case17_19.q+1) 1875 || (gapP2 case17_19 10) 1875 3124) = true := gap17_19_10_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_10_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case17_19.q+1) (gapP2 case17_19 10) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap17_19_10_GL0h2_5 : powLoop 5 ((10^21-1)/case17_19.q+1) (gapP2 case17_19 10) 11 1875 3124 4 = true := gap17_19_10_GL0h2_5_pl.down

theorem gap17_19_10_GL0h2_3 : powLoop 5 ((10^21-1)/case17_19.q+1) (gapP2 case17_19 10) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap17_19_10_GL0h1_4 gap17_19_10_GL0h2_5

theorem gap17_19_10_gtop_1 : powLoop 5 ((10^21-1)/case17_19.q+1) (gapP2 case17_19 10) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap17_19_10_GL0h1_2 gap17_19_10_GL0h2_3

theorem gap17_19_10 : scanGap case17_19 10 = true := gap17_19_10_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_11_pl : PLift (scanGap case17_19 11 = true) := ⟨by decide +kernel⟩
theorem gap17_19_11 : scanGap case17_19 11 = true := gap17_19_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_12_pl : PLift (scanGap case17_19 12 = true) := ⟨by decide +kernel⟩
theorem gap17_19_12 : scanGap case17_19 12 = true := gap17_19_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_13_pl : PLift (scanGap case17_19 13 = true) := ⟨by decide +kernel⟩
theorem gap17_19_13 : scanGap case17_19 13 = true := gap17_19_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_19_14_pl : PLift (scanGap case17_19 14 = true) := ⟨by decide +kernel⟩
theorem gap17_19_14 : scanGap case17_19 14 = true := gap17_19_14_pl.down

theorem scan17_19 : ScanOK case17_19 := ⟨boot17_19, fun z hz => by
  simp only [case17_19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_19_2
  · exact gap17_19_7
  · exact gap17_19_10
  · exact gap17_19_11
  · exact gap17_19_12
  · exact gap17_19_13
  · exact gap17_19_14
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_23_pl : PLift (Seeded case17_23) := ⟨
  start (g:=14) (k:=74) (n:=44728) (last:=25)
    (L:=[1, 3, 5, 15, 17, 23, 25]) (D:=[51, 69, 75, 85, 115, 125, 255, 345, 375, 391, 425, 575, 1173, 1275, 1725, 1955, 2125, 2875, 5865, 6375, 8625, 9775]) (by decide +kernel)⟩
theorem seed17_23 : Seeded case17_23 := seed17_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 146625 269568) 14 25 = true) := ⟨by decide +kernel⟩
theorem boot17_23_bo_8 : testOdd (bootStepPred 13365 48 7 146625 269568) 14 25 = true := boot17_23_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 146625 269568) 26 53 = true) := ⟨by decide +kernel⟩
theorem boot17_23_bo_9 : testOdd (bootStepPred 13365 48 7 146625 269568) 26 53 = true := boot17_23_bo_9_pl.down

theorem boot17_23_bc_10 : testOdd (bootStepPred 13365 48 7 146625 269568) 40 25 = true := testOdd_split_eq (by decide) (by decide) boot17_23_bo_8 boot17_23_bo_9

theorem boot17_23_b8_7 : bootstrap 13365 48 8 (case17_23.q+2) 146625 269568 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot17_23_bc_10

theorem boot17_23_BL2h1_6 : (Nat.ble ((10^21-1)/case17_23.q+1) 146625 || (bootBody2 case17_23) 146625 269568) = true := or_right_true boot17_23_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_BL2h2_11_pl : PLift (powLoop case17_23.q ((10^21-1)/case17_23.q+1) (bootBody2 case17_23) 29 146625 269568 11232 = true) := ⟨by decide +kernel⟩
theorem boot17_23_BL2h2_11 : powLoop case17_23.q ((10^21-1)/case17_23.q+1) (bootBody2 case17_23) 29 146625 269568 11232 = true := boot17_23_BL2h2_11_pl.down

theorem boot17_23_BL2_5 : powLoop case17_23.q ((10^21-1)/case17_23.q+1) (bootBody2 case17_23) 30 6375 11232 11232 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_23_BL2h1_6 boot17_23_BL2h2_11

theorem boot17_23_BL1h1_4 : (Nat.ble ((10^21-1)/case17_23.q+1) 6375 || (bootQ2 case17_23) 6375 11232) = true := or_right_true boot17_23_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_BL1h2_12_pl : PLift (powLoop case17_23.p ((10^21-1)/case17_23.q+1) (bootQ2 case17_23) 29 6375 11232 624 = true) := ⟨by decide +kernel⟩
theorem boot17_23_BL1h2_12 : powLoop case17_23.p ((10^21-1)/case17_23.q+1) (bootQ2 case17_23) 29 6375 11232 624 = true := boot17_23_BL1h2_12_pl.down

theorem boot17_23_BL1_3 : powLoop case17_23.p ((10^21-1)/case17_23.q+1) (bootQ2 case17_23) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_23_BL1h1_4 boot17_23_BL1h2_12

theorem boot17_23_BL0h1_2 : (Nat.ble ((10^21-1)/case17_23.q+1) 375 || (bootP2 case17_23) 375 624) = true := or_right_true boot17_23_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_BL1h1_16_pl : PLift ((Nat.ble ((10^21-1)/case17_23.q+1) 31875 || (bootQ2 case17_23) 31875 56232) = true) := ⟨by decide +kernel⟩
theorem boot17_23_BL1h1_16 : (Nat.ble ((10^21-1)/case17_23.q+1) 31875 || (bootQ2 case17_23) 31875 56232) = true := boot17_23_BL1h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_BL1h2_17_pl : PLift (powLoop case17_23.p ((10^21-1)/case17_23.q+1) (bootQ2 case17_23) 29 31875 56232 3124 = true) := ⟨by decide +kernel⟩
theorem boot17_23_BL1h2_17 : powLoop case17_23.p ((10^21-1)/case17_23.q+1) (bootQ2 case17_23) 29 31875 56232 3124 = true := boot17_23_BL1h2_17_pl.down

theorem boot17_23_BL1_15 : powLoop case17_23.p ((10^21-1)/case17_23.q+1) (bootQ2 case17_23) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_23_BL1h1_16 boot17_23_BL1h2_17

theorem boot17_23_BL0h1_14 : (Nat.ble ((10^21-1)/case17_23.q+1) 1875 || (bootP2 case17_23) 1875 3124) = true := or_right_true boot17_23_BL1_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_23_BL0h2_18_pl : PLift (powLoop 5 ((10^21-1)/case17_23.q+1) (bootP2 case17_23) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem boot17_23_BL0h2_18 : powLoop 5 ((10^21-1)/case17_23.q+1) (bootP2 case17_23) 11 1875 3124 4 = true := boot17_23_BL0h2_18_pl.down

theorem boot17_23_BL0h2_13 : powLoop 5 ((10^21-1)/case17_23.q+1) (bootP2 case17_23) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_23_BL0h1_14 boot17_23_BL0h2_18

theorem boot17_23_btop_1 : powLoop 5 ((10^21-1)/case17_23.q+1) (bootP2 case17_23) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_23_BL0h1_2 boot17_23_BL0h2_13

theorem boot17_23 : scanBoot case17_23 = true := boot17_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_2_pl : PLift (scanGap case17_23 2 = true) := ⟨by decide +kernel⟩
theorem gap17_23_2 : scanGap case17_23 2 = true := gap17_23_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_7_pl : PLift (scanGap case17_23 7 = true) := ⟨by decide +kernel⟩
theorem gap17_23_7 : scanGap case17_23 7 = true := gap17_23_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_10_pl : PLift (scanGap case17_23 10 = true) := ⟨by decide +kernel⟩
theorem gap17_23_10 : scanGap case17_23 10 = true := gap17_23_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_11_pl : PLift (scanGap case17_23 11 = true) := ⟨by decide +kernel⟩
theorem gap17_23_11 : scanGap case17_23 11 = true := gap17_23_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_12_pl : PLift (scanGap case17_23 12 = true) := ⟨by decide +kernel⟩
theorem gap17_23_12 : scanGap case17_23 12 = true := gap17_23_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_13_pl : PLift (scanGap case17_23 13 = true) := ⟨by decide +kernel⟩
theorem gap17_23_13 : scanGap case17_23 13 = true := gap17_23_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_23_14_pl : PLift (scanGap case17_23 14 = true) := ⟨by decide +kernel⟩
theorem gap17_23_14 : scanGap case17_23 14 = true := gap17_23_14_pl.down

theorem scan17_23 : ScanOK case17_23 := ⟨boot17_23, fun z hz => by
  simp only [case17_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_23_2
  · exact gap17_23_7
  · exact gap17_23_10
  · exact gap17_23_11
  · exact gap17_23_12
  · exact gap17_23_13
  · exact gap17_23_14
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_29_pl : PLift (Seeded case17_29) := ⟨
  start (g:=39) (k:=181) (n:=53445) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 29, 51, 75]) (D:=[85, 87, 125, 145, 255, 375, 425, 435, 493, 725, 1275, 1479, 2125, 2175, 2465, 3625, 6375, 7395, 10875, 12325]) (by decide +kernel)⟩
theorem seed17_29 : Seeded case17_29 := seed17_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_29_BL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_29.q+1) 6375 || (bootQ2 case17_29) 6375 11232) = true) := ⟨by decide +kernel⟩
theorem boot17_29_BL1h1_4 : (Nat.ble ((10^21-1)/case17_29.q+1) 6375 || (bootQ2 case17_29) 6375 11232) = true := boot17_29_BL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_29_BL1h2_5_pl : PLift (powLoop case17_29.p ((10^21-1)/case17_29.q+1) (bootQ2 case17_29) 29 6375 11232 624 = true) := ⟨by decide +kernel⟩
theorem boot17_29_BL1h2_5 : powLoop case17_29.p ((10^21-1)/case17_29.q+1) (bootQ2 case17_29) 29 6375 11232 624 = true := boot17_29_BL1h2_5_pl.down

theorem boot17_29_BL1_3 : powLoop case17_29.p ((10^21-1)/case17_29.q+1) (bootQ2 case17_29) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_29_BL1h1_4 boot17_29_BL1h2_5

theorem boot17_29_BL0h1_2 : (Nat.ble ((10^21-1)/case17_29.q+1) 375 || (bootP2 case17_29) 375 624) = true := or_right_true boot17_29_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_29_BL0h2_6_pl : PLift (powLoop 5 ((10^21-1)/case17_29.q+1) (bootP2 case17_29) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot17_29_BL0h2_6 : powLoop 5 ((10^21-1)/case17_29.q+1) (bootP2 case17_29) 12 375 624 4 = true := boot17_29_BL0h2_6_pl.down

theorem boot17_29_btop_1 : powLoop 5 ((10^21-1)/case17_29.q+1) (bootP2 case17_29) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_29_BL0h1_2 boot17_29_BL0h2_6

theorem boot17_29 : scanBoot case17_29 = true := boot17_29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_2_pl : PLift (scanGap case17_29 2 = true) := ⟨by decide +kernel⟩
theorem gap17_29_2 : scanGap case17_29 2 = true := gap17_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_7_pl : PLift (scanGap case17_29 7 = true) := ⟨by decide +kernel⟩
theorem gap17_29_7 : scanGap case17_29 7 = true := gap17_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_10_pl : PLift (scanGap case17_29 10 = true) := ⟨by decide +kernel⟩
theorem gap17_29_10 : scanGap case17_29 10 = true := gap17_29_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_11_pl : PLift (scanGap case17_29 11 = true) := ⟨by decide +kernel⟩
theorem gap17_29_11 : scanGap case17_29 11 = true := gap17_29_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_12_pl : PLift (scanGap case17_29 12 = true) := ⟨by decide +kernel⟩
theorem gap17_29_12 : scanGap case17_29 12 = true := gap17_29_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_13_pl : PLift (scanGap case17_29 13 = true) := ⟨by decide +kernel⟩
theorem gap17_29_13 : scanGap case17_29 13 = true := gap17_29_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_14_pl : PLift (scanGap case17_29 14 = true) := ⟨by decide +kernel⟩
theorem gap17_29_14 : scanGap case17_29 14 = true := gap17_29_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_27_pl : PLift (scanGap case17_29 27 = true) := ⟨by decide +kernel⟩
theorem gap17_29_27 : scanGap case17_29 27 = true := gap17_29_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_29_39_pl : PLift (scanGap case17_29 39 = true) := ⟨by decide +kernel⟩
theorem gap17_29_39 : scanGap case17_29 39 = true := gap17_29_39_pl.down

theorem scan17_29 : ScanOK case17_29 := ⟨boot17_29, fun z hz => by
  simp only [case17_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_29_2
  · exact gap17_29_7
  · exact gap17_29_10
  · exact gap17_29_11
  · exact gap17_29_12
  · exact gap17_29_13
  · exact gap17_29_14
  · exact gap17_29_27
  · exact gap17_29_39
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_31_pl : PLift (Seeded case17_31) := ⟨
  start (g:=27) (k:=120) (n:=56371) (last:=51)
    (L:=[1, 3, 5, 15, 17, 25, 31, 51]) (D:=[75, 85, 93, 125, 155, 255, 375, 425, 465, 527, 775, 1275, 1581, 2125, 2325, 2635, 3875, 6375, 7905, 11625, 13175]) (by decide +kernel)⟩
theorem seed17_31 : Seeded case17_31 := seed17_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_31_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_31.q+1) 375 || (bootP2 case17_31) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot17_31_BL0h1_2 : (Nat.ble ((10^21-1)/case17_31.q+1) 375 || (bootP2 case17_31) 375 624) = true := boot17_31_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_31_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case17_31.q+1) (bootP2 case17_31) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot17_31_BL0h2_3 : powLoop 5 ((10^21-1)/case17_31.q+1) (bootP2 case17_31) 12 375 624 4 = true := boot17_31_BL0h2_3_pl.down

theorem boot17_31_btop_1 : powLoop 5 ((10^21-1)/case17_31.q+1) (bootP2 case17_31) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_31_BL0h1_2 boot17_31_BL0h2_3

theorem boot17_31 : scanBoot case17_31 = true := boot17_31_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_2_pl : PLift (scanGap case17_31 2 = true) := ⟨by decide +kernel⟩
theorem gap17_31_2 : scanGap case17_31 2 = true := gap17_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_7_pl : PLift (scanGap case17_31 7 = true) := ⟨by decide +kernel⟩
theorem gap17_31_7 : scanGap case17_31 7 = true := gap17_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_10_pl : PLift (scanGap case17_31 10 = true) := ⟨by decide +kernel⟩
theorem gap17_31_10 : scanGap case17_31 10 = true := gap17_31_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_11_pl : PLift (scanGap case17_31 11 = true) := ⟨by decide +kernel⟩
theorem gap17_31_11 : scanGap case17_31 11 = true := gap17_31_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_12_pl : PLift (scanGap case17_31 12 = true) := ⟨by decide +kernel⟩
theorem gap17_31_12 : scanGap case17_31 12 = true := gap17_31_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_13_pl : PLift (scanGap case17_31 13 = true) := ⟨by decide +kernel⟩
theorem gap17_31_13 : scanGap case17_31 13 = true := gap17_31_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_14_pl : PLift (scanGap case17_31 14 = true) := ⟨by decide +kernel⟩
theorem gap17_31_14 : scanGap case17_31 14 = true := gap17_31_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_27_pl : PLift (scanGap case17_31 27 = true) := ⟨by decide +kernel⟩
theorem gap17_31_27 : scanGap case17_31 27 = true := gap17_31_27_pl.down

theorem scan17_31 : ScanOK case17_31 := ⟨boot17_31, fun z hz => by
  simp only [case17_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_31_2
  · exact gap17_31_7
  · exact gap17_31_10
  · exact gap17_31_11
  · exact gap17_31_12
  · exact gap17_31_13
  · exact gap17_31_14
  · exact gap17_31_27
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_37_pl : PLift (Seeded case17_37) := ⟨
  start (g:=64) (k:=164) (n:=65076) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 37, 51, 75]) (D:=[85, 111, 125, 185, 255, 375, 425, 555, 629, 925, 1275, 1887, 2125, 2775, 3145, 4625, 6375, 9435, 13875, 15725]) (by decide +kernel)⟩
theorem seed17_37 : Seeded case17_37 := seed17_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_37_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 375 || (bootP2 case17_37) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot17_37_BL0h1_2 : (Nat.ble ((10^21-1)/case17_37.q+1) 375 || (bootP2 case17_37) 375 624) = true := boot17_37_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_37_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case17_37.q+1) (bootP2 case17_37) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot17_37_BL0h2_3 : powLoop 5 ((10^21-1)/case17_37.q+1) (bootP2 case17_37) 12 375 624 4 = true := boot17_37_BL0h2_3_pl.down

theorem boot17_37_btop_1 : powLoop 5 ((10^21-1)/case17_37.q+1) (bootP2 case17_37) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot17_37_BL0h1_2 boot17_37_BL0h2_3

theorem boot17_37 : scanBoot case17_37 = true := boot17_37_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_2_pl : PLift (scanGap case17_37 2 = true) := ⟨by decide +kernel⟩
theorem gap17_37_2 : scanGap case17_37 2 = true := gap17_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_7_pl : PLift (scanGap case17_37 7 = true) := ⟨by decide +kernel⟩
theorem gap17_37_7 : scanGap case17_37 7 = true := gap17_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_10_pl : PLift (scanGap case17_37 10 = true) := ⟨by decide +kernel⟩
theorem gap17_37_10 : scanGap case17_37 10 = true := gap17_37_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_11_pl : PLift (scanGap case17_37 11 = true) := ⟨by decide +kernel⟩
theorem gap17_37_11 : scanGap case17_37 11 = true := gap17_37_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_12_pl : PLift (scanGap case17_37 12 = true) := ⟨by decide +kernel⟩
theorem gap17_37_12 : scanGap case17_37 12 = true := gap17_37_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_13_pl : PLift (scanGap case17_37 13 = true) := ⟨by decide +kernel⟩
theorem gap17_37_13 : scanGap case17_37 13 = true := gap17_37_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_14_pl : PLift (scanGap case17_37 14 = true) := ⟨by decide +kernel⟩
theorem gap17_37_14 : scanGap case17_37 14 = true := gap17_37_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_27_pl : PLift (scanGap case17_37 27 = true) := ⟨by decide +kernel⟩
theorem gap17_37_27 : scanGap case17_37 27 = true := gap17_37_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_39_pl : PLift (scanGap case17_37 39 = true) := ⟨by decide +kernel⟩
theorem gap17_37_39 : scanGap case17_37 39 = true := gap17_37_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_64_pl : PLift (scanGap case17_37 64 = true) := ⟨by decide +kernel⟩
theorem gap17_37_64 : scanGap case17_37 64 = true := gap17_37_64_pl.down

theorem scan17_37 : ScanOK case17_37 := ⟨boot17_37, fun z hz => by
  simp only [case17_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_37_2
  · exact gap17_37_7
  · exact gap17_37_10
  · exact gap17_37_11
  · exact gap17_37_12
  · exact gap17_37_13
  · exact gap17_37_14
  · exact gap17_37_27
  · exact gap17_37_39
  · exact gap17_37_64
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_41_pl : PLift (Seeded case17_41) := ⟨
  start (g:=53) (k:=179) (n:=70915) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 41, 51, 75]) (D:=[85, 123, 125, 205, 255, 375, 425, 615, 697, 1025, 1275, 2091, 2125, 3075, 3485, 5125, 6375, 10455, 15375, 17425]) (by decide +kernel)⟩
theorem seed17_41 : Seeded case17_41 := seed17_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_41_pl : PLift (scanBoot case17_41 = true) := ⟨by decide +kernel⟩
theorem boot17_41 : scanBoot case17_41 = true := boot17_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_2_pl : PLift (scanGap case17_41 2 = true) := ⟨by decide +kernel⟩
theorem gap17_41_2 : scanGap case17_41 2 = true := gap17_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_7_pl : PLift (scanGap case17_41 7 = true) := ⟨by decide +kernel⟩
theorem gap17_41_7 : scanGap case17_41 7 = true := gap17_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_10_pl : PLift (scanGap case17_41 10 = true) := ⟨by decide +kernel⟩
theorem gap17_41_10 : scanGap case17_41 10 = true := gap17_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_11_pl : PLift (scanGap case17_41 11 = true) := ⟨by decide +kernel⟩
theorem gap17_41_11 : scanGap case17_41 11 = true := gap17_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_12_pl : PLift (scanGap case17_41 12 = true) := ⟨by decide +kernel⟩
theorem gap17_41_12 : scanGap case17_41 12 = true := gap17_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_13_pl : PLift (scanGap case17_41 13 = true) := ⟨by decide +kernel⟩
theorem gap17_41_13 : scanGap case17_41 13 = true := gap17_41_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_14_pl : PLift (scanGap case17_41 14 = true) := ⟨by decide +kernel⟩
theorem gap17_41_14 : scanGap case17_41 14 = true := gap17_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_27_pl : PLift (scanGap case17_41 27 = true) := ⟨by decide +kernel⟩
theorem gap17_41_27 : scanGap case17_41 27 = true := gap17_41_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_39_pl : PLift (scanGap case17_41 39 = true) := ⟨by decide +kernel⟩
theorem gap17_41_39 : scanGap case17_41 39 = true := gap17_41_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_53_pl : PLift (scanGap case17_41 53 = true) := ⟨by decide +kernel⟩
theorem gap17_41_53 : scanGap case17_41 53 = true := gap17_41_53_pl.down

theorem scan17_41 : ScanOK case17_41 := ⟨boot17_41, fun z hz => by
  simp only [case17_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_41_2
  · exact gap17_41_7
  · exact gap17_41_10
  · exact gap17_41_11
  · exact gap17_41_12
  · exact gap17_41_13
  · exact gap17_41_14
  · exact gap17_41_27
  · exact gap17_41_39
  · exact gap17_41_53
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_43_pl : PLift (Seeded case17_43) := ⟨
  start (g:=53) (k:=181) (n:=73829) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 43, 51, 75]) (D:=[85, 125, 129, 215, 255, 375, 425, 645, 731, 1075, 1275, 2125, 2193, 3225, 3655, 5375, 6375, 10965, 16125, 18275]) (by decide +kernel)⟩
theorem seed17_43 : Seeded case17_43 := seed17_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_43_pl : PLift (scanBoot case17_43 = true) := ⟨by decide +kernel⟩
theorem boot17_43 : scanBoot case17_43 = true := boot17_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_2_pl : PLift (scanGap case17_43 2 = true) := ⟨by decide +kernel⟩
theorem gap17_43_2 : scanGap case17_43 2 = true := gap17_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_7_pl : PLift (scanGap case17_43 7 = true) := ⟨by decide +kernel⟩
theorem gap17_43_7 : scanGap case17_43 7 = true := gap17_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_10_pl : PLift (scanGap case17_43 10 = true) := ⟨by decide +kernel⟩
theorem gap17_43_10 : scanGap case17_43 10 = true := gap17_43_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_11_pl : PLift (scanGap case17_43 11 = true) := ⟨by decide +kernel⟩
theorem gap17_43_11 : scanGap case17_43 11 = true := gap17_43_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_12_pl : PLift (scanGap case17_43 12 = true) := ⟨by decide +kernel⟩
theorem gap17_43_12 : scanGap case17_43 12 = true := gap17_43_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_13_pl : PLift (scanGap case17_43 13 = true) := ⟨by decide +kernel⟩
theorem gap17_43_13 : scanGap case17_43 13 = true := gap17_43_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_14_pl : PLift (scanGap case17_43 14 = true) := ⟨by decide +kernel⟩
theorem gap17_43_14 : scanGap case17_43 14 = true := gap17_43_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_27_pl : PLift (scanGap case17_43 27 = true) := ⟨by decide +kernel⟩
theorem gap17_43_27 : scanGap case17_43 27 = true := gap17_43_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_39_pl : PLift (scanGap case17_43 39 = true) := ⟨by decide +kernel⟩
theorem gap17_43_39 : scanGap case17_43 39 = true := gap17_43_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_53_pl : PLift (scanGap case17_43 53 = true) := ⟨by decide +kernel⟩
theorem gap17_43_53 : scanGap case17_43 53 = true := gap17_43_53_pl.down

theorem scan17_43 : ScanOK case17_43 := ⟨boot17_43, fun z hz => by
  simp only [case17_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_43_2
  · exact gap17_43_7
  · exact gap17_43_10
  · exact gap17_43_11
  · exact gap17_43_12
  · exact gap17_43_13
  · exact gap17_43_14
  · exact gap17_43_27
  · exact gap17_43_39
  · exact gap17_43_53
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_47_pl : PLift (Seeded case17_47) := ⟨
  start (g:=39) (k:=124) (n:=79671) (last:=51)
    (L:=[1, 3, 5, 15, 17, 25, 47, 51]) (D:=[75, 85, 125, 141, 235, 255, 375, 425, 705, 799, 1175, 1275, 2125, 2397, 3525, 3995, 5875, 6375, 11985, 17625, 19975]) (by decide +kernel)⟩
theorem seed17_47 : Seeded case17_47 := seed17_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_47_pl : PLift (scanBoot case17_47 = true) := ⟨by decide +kernel⟩
theorem boot17_47 : scanBoot case17_47 = true := boot17_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_2_pl : PLift (scanGap case17_47 2 = true) := ⟨by decide +kernel⟩
theorem gap17_47_2 : scanGap case17_47 2 = true := gap17_47_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_7_pl : PLift (scanGap case17_47 7 = true) := ⟨by decide +kernel⟩
theorem gap17_47_7 : scanGap case17_47 7 = true := gap17_47_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_10_pl : PLift (scanGap case17_47 10 = true) := ⟨by decide +kernel⟩
theorem gap17_47_10 : scanGap case17_47 10 = true := gap17_47_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_11_pl : PLift (scanGap case17_47 11 = true) := ⟨by decide +kernel⟩
theorem gap17_47_11 : scanGap case17_47 11 = true := gap17_47_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_12_pl : PLift (scanGap case17_47 12 = true) := ⟨by decide +kernel⟩
theorem gap17_47_12 : scanGap case17_47 12 = true := gap17_47_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_13_pl : PLift (scanGap case17_47 13 = true) := ⟨by decide +kernel⟩
theorem gap17_47_13 : scanGap case17_47 13 = true := gap17_47_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_14_pl : PLift (scanGap case17_47 14 = true) := ⟨by decide +kernel⟩
theorem gap17_47_14 : scanGap case17_47 14 = true := gap17_47_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_27_pl : PLift (scanGap case17_47 27 = true) := ⟨by decide +kernel⟩
theorem gap17_47_27 : scanGap case17_47 27 = true := gap17_47_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_39_pl : PLift (scanGap case17_47 39 = true) := ⟨by decide +kernel⟩
theorem gap17_47_39 : scanGap case17_47 39 = true := gap17_47_39_pl.down

theorem scan17_47 : ScanOK case17_47 := ⟨boot17_47, fun z hz => by
  simp only [case17_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_47_2
  · exact gap17_47_7
  · exact gap17_47_10
  · exact gap17_47_11
  · exact gap17_47_12
  · exact gap17_47_13
  · exact gap17_47_14
  · exact gap17_47_27
  · exact gap17_47_39
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_53_pl : PLift (Seeded case17_53) := ⟨
  start (g:=64) (k:=180) (n:=88388) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 51, 53, 75]) (D:=[85, 125, 159, 255, 265, 375, 425, 795, 901, 1275, 1325, 2125, 2703, 3975, 4505, 6375, 6625, 13515, 19875, 22525]) (by decide +kernel)⟩
theorem seed17_53 : Seeded case17_53 := seed17_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_53_pl : PLift (scanBoot case17_53 = true) := ⟨by decide +kernel⟩
theorem boot17_53 : scanBoot case17_53 = true := boot17_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_2_pl : PLift (scanGap case17_53 2 = true) := ⟨by decide +kernel⟩
theorem gap17_53_2 : scanGap case17_53 2 = true := gap17_53_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_7_pl : PLift (scanGap case17_53 7 = true) := ⟨by decide +kernel⟩
theorem gap17_53_7 : scanGap case17_53 7 = true := gap17_53_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_10_pl : PLift (scanGap case17_53 10 = true) := ⟨by decide +kernel⟩
theorem gap17_53_10 : scanGap case17_53 10 = true := gap17_53_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_11_pl : PLift (scanGap case17_53 11 = true) := ⟨by decide +kernel⟩
theorem gap17_53_11 : scanGap case17_53 11 = true := gap17_53_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_12_pl : PLift (scanGap case17_53 12 = true) := ⟨by decide +kernel⟩
theorem gap17_53_12 : scanGap case17_53 12 = true := gap17_53_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_13_pl : PLift (scanGap case17_53 13 = true) := ⟨by decide +kernel⟩
theorem gap17_53_13 : scanGap case17_53 13 = true := gap17_53_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_14_pl : PLift (scanGap case17_53 14 = true) := ⟨by decide +kernel⟩
theorem gap17_53_14 : scanGap case17_53 14 = true := gap17_53_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_27_pl : PLift (scanGap case17_53 27 = true) := ⟨by decide +kernel⟩
theorem gap17_53_27 : scanGap case17_53 27 = true := gap17_53_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_39_pl : PLift (scanGap case17_53 39 = true) := ⟨by decide +kernel⟩
theorem gap17_53_39 : scanGap case17_53 39 = true := gap17_53_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_64_pl : PLift (scanGap case17_53 64 = true) := ⟨by decide +kernel⟩
theorem gap17_53_64 : scanGap case17_53 64 = true := gap17_53_64_pl.down

theorem scan17_53 : ScanOK case17_53 := ⟨boot17_53, fun z hz => by
  simp only [case17_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_53_2
  · exact gap17_53_7
  · exact gap17_53_10
  · exact gap17_53_11
  · exact gap17_53_12
  · exact gap17_53_13
  · exact gap17_53_14
  · exact gap17_53_27
  · exact gap17_53_39
  · exact gap17_53_64
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_59_pl : PLift (Seeded case17_59) := ⟨
  start (g:=53) (k:=197) (n:=97141) (last:=75)
    (L:=[1, 3, 5, 15, 17, 25, 51, 59, 75]) (D:=[85, 125, 177, 255, 295, 375, 425, 885, 1003, 1275, 1475, 2125, 3009, 4425, 5015, 6375, 7375, 15045, 22125, 25075]) (by decide +kernel)⟩
theorem seed17_59 : Seeded case17_59 := seed17_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_59_pl : PLift (scanBoot case17_59 = true) := ⟨by decide +kernel⟩
theorem boot17_59 : scanBoot case17_59 = true := boot17_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_2_pl : PLift (scanGap case17_59 2 = true) := ⟨by decide +kernel⟩
theorem gap17_59_2 : scanGap case17_59 2 = true := gap17_59_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_7_pl : PLift (scanGap case17_59 7 = true) := ⟨by decide +kernel⟩
theorem gap17_59_7 : scanGap case17_59 7 = true := gap17_59_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_10_pl : PLift (scanGap case17_59 10 = true) := ⟨by decide +kernel⟩
theorem gap17_59_10 : scanGap case17_59 10 = true := gap17_59_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_11_pl : PLift (scanGap case17_59 11 = true) := ⟨by decide +kernel⟩
theorem gap17_59_11 : scanGap case17_59 11 = true := gap17_59_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_12_pl : PLift (scanGap case17_59 12 = true) := ⟨by decide +kernel⟩
theorem gap17_59_12 : scanGap case17_59 12 = true := gap17_59_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_13_pl : PLift (scanGap case17_59 13 = true) := ⟨by decide +kernel⟩
theorem gap17_59_13 : scanGap case17_59 13 = true := gap17_59_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_14_pl : PLift (scanGap case17_59 14 = true) := ⟨by decide +kernel⟩
theorem gap17_59_14 : scanGap case17_59 14 = true := gap17_59_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_27_pl : PLift (scanGap case17_59 27 = true) := ⟨by decide +kernel⟩
theorem gap17_59_27 : scanGap case17_59 27 = true := gap17_59_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_39_pl : PLift (scanGap case17_59 39 = true) := ⟨by decide +kernel⟩
theorem gap17_59_39 : scanGap case17_59 39 = true := gap17_59_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_53_pl : PLift (scanGap case17_59 53 = true) := ⟨by decide +kernel⟩
theorem gap17_59_53 : scanGap case17_59 53 = true := gap17_59_53_pl.down

theorem scan17_59 : ScanOK case17_59 := ⟨boot17_59, fun z hz => by
  simp only [case17_59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_59_2
  · exact gap17_59_7
  · exact gap17_59_10
  · exact gap17_59_11
  · exact gap17_59_12
  · exact gap17_59_13
  · exact gap17_59_14
  · exact gap17_59_27
  · exact gap17_59_39
  · exact gap17_59_53
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_23_pl : PLift (Seeded case19_23) := ⟨
  start (g:=55) (k:=161) (n:=48189) (last:=69)
    (L:=[1, 3, 5, 15, 19, 23, 25, 57, 69]) (D:=[75, 95, 115, 125, 285, 345, 375, 437, 475, 575, 1311, 1425, 1725, 2185, 2375, 2875, 6555, 7125, 8625, 10925]) (by decide +kernel)⟩
theorem seed19_23 : Seeded case19_23 := seed19_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_23_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 163875 299520) 21 25 = true) := ⟨by decide +kernel⟩
theorem boot19_23_bo_8 : testOdd (bootStepPred 13365 48 7 163875 299520) 21 25 = true := boot19_23_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_23_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 163875 299520) 15 67 = true) := ⟨by decide +kernel⟩
theorem boot19_23_bo_9 : testOdd (bootStepPred 13365 48 7 163875 299520) 15 67 = true := boot19_23_bo_9_pl.down

theorem boot19_23_bc_10 : testOdd (bootStepPred 13365 48 7 163875 299520) 36 25 = true := testOdd_split_eq (by decide) (by decide) boot19_23_bo_8 boot19_23_bo_9

theorem boot19_23_b8_7 : bootstrap 13365 48 8 (case19_23.q+2) 163875 299520 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_23_bc_10

theorem boot19_23_BL2h1_6 : (Nat.ble ((10^21-1)/case19_23.q+1) 163875 || (bootBody2 case19_23) 163875 299520) = true := or_right_true boot19_23_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_23_BL2h2_11_pl : PLift (powLoop case19_23.q ((10^21-1)/case19_23.q+1) (bootBody2 case19_23) 29 163875 299520 12480 = true) := ⟨by decide +kernel⟩
theorem boot19_23_BL2h2_11 : powLoop case19_23.q ((10^21-1)/case19_23.q+1) (bootBody2 case19_23) 29 163875 299520 12480 = true := boot19_23_BL2h2_11_pl.down

theorem boot19_23_BL2_5 : powLoop case19_23.q ((10^21-1)/case19_23.q+1) (bootBody2 case19_23) 30 7125 12480 12480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot19_23_BL2h1_6 boot19_23_BL2h2_11

theorem boot19_23_BL1h1_4 : (Nat.ble ((10^21-1)/case19_23.q+1) 7125 || (bootQ2 case19_23) 7125 12480) = true := or_right_true boot19_23_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_23_BL1h2_12_pl : PLift (powLoop case19_23.p ((10^21-1)/case19_23.q+1) (bootQ2 case19_23) 29 7125 12480 624 = true) := ⟨by decide +kernel⟩
theorem boot19_23_BL1h2_12 : powLoop case19_23.p ((10^21-1)/case19_23.q+1) (bootQ2 case19_23) 29 7125 12480 624 = true := boot19_23_BL1h2_12_pl.down

theorem boot19_23_BL1_3 : powLoop case19_23.p ((10^21-1)/case19_23.q+1) (bootQ2 case19_23) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot19_23_BL1h1_4 boot19_23_BL1h2_12

theorem boot19_23_BL0h1_2 : (Nat.ble ((10^21-1)/case19_23.q+1) 375 || (bootP2 case19_23) 375 624) = true := or_right_true boot19_23_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_23_BL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/case19_23.q+1) 1875 || (bootP2 case19_23) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem boot19_23_BL0h1_14 : (Nat.ble ((10^21-1)/case19_23.q+1) 1875 || (bootP2 case19_23) 1875 3124) = true := boot19_23_BL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_23_BL0h2_15_pl : PLift (powLoop 5 ((10^21-1)/case19_23.q+1) (bootP2 case19_23) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem boot19_23_BL0h2_15 : powLoop 5 ((10^21-1)/case19_23.q+1) (bootP2 case19_23) 11 1875 3124 4 = true := boot19_23_BL0h2_15_pl.down

theorem boot19_23_BL0h2_13 : powLoop 5 ((10^21-1)/case19_23.q+1) (bootP2 case19_23) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot19_23_BL0h1_14 boot19_23_BL0h2_15

theorem boot19_23_btop_1 : powLoop 5 ((10^21-1)/case19_23.q+1) (bootP2 case19_23) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot19_23_BL0h1_2 boot19_23_BL0h2_13

theorem boot19_23 : scanBoot case19_23 = true := boot19_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_2_pl : PLift (scanGap case19_23 2 = true) := ⟨by decide +kernel⟩
theorem gap19_23_2 : scanGap case19_23 2 = true := gap19_23_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_7_pl : PLift (scanGap case19_23 7 = true) := ⟨by decide +kernel⟩
theorem gap19_23_7 : scanGap case19_23 7 = true := gap19_23_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_10_pl : PLift (scanGap case19_23 10 = true) := ⟨by decide +kernel⟩
theorem gap19_23_10 : scanGap case19_23 10 = true := gap19_23_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_11_pl : PLift (scanGap case19_23 11 = true) := ⟨by decide +kernel⟩
theorem gap19_23_11 : scanGap case19_23 11 = true := gap19_23_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_12_pl : PLift (scanGap case19_23 12 = true) := ⟨by decide +kernel⟩
theorem gap19_23_12 : scanGap case19_23 12 = true := gap19_23_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_13_pl : PLift (scanGap case19_23 13 = true) := ⟨by decide +kernel⟩
theorem gap19_23_13 : scanGap case19_23 13 = true := gap19_23_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_14_pl : PLift (scanGap case19_23 14 = true) := ⟨by decide +kernel⟩
theorem gap19_23_14 : scanGap case19_23 14 = true := gap19_23_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_17_pl : PLift (scanGap case19_23 17 = true) := ⟨by decide +kernel⟩
theorem gap19_23_17 : scanGap case19_23 17 = true := gap19_23_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_36_pl : PLift (scanGap case19_23 36 = true) := ⟨by decide +kernel⟩
theorem gap19_23_36 : scanGap case19_23 36 = true := gap19_23_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_23_55_pl : PLift (scanGap case19_23 55 = true) := ⟨by decide +kernel⟩
theorem gap19_23_55 : scanGap case19_23 55 = true := gap19_23_55_pl.down

theorem scan19_23 : ScanOK case19_23 := ⟨boot19_23, fun z hz => by
  simp only [case19_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_23_2
  · exact gap19_23_7
  · exact gap19_23_10
  · exact gap19_23_11
  · exact gap19_23_12
  · exact gap19_23_13
  · exact gap19_23_14
  · exact gap19_23_17
  · exact gap19_23_36
  · exact gap19_23_55
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_29_pl : PLift (Seeded case19_29) := ⟨
  start (g:=36) (k:=117) (n:=57538) (last:=57)
    (L:=[1, 3, 5, 15, 19, 25, 29, 57]) (D:=[75, 87, 95, 125, 145, 285, 375, 435, 475, 551, 725, 1425, 1653, 2175, 2375, 2755, 3625, 7125, 8265, 10875, 13775]) (by decide +kernel)⟩
theorem seed19_29 : Seeded case19_29 := seed19_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_29_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case19_29.q+1) 375 || (bootP2 case19_29) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot19_29_BL0h1_2 : (Nat.ble ((10^21-1)/case19_29.q+1) 375 || (bootP2 case19_29) 375 624) = true := boot19_29_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_29_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case19_29.q+1) (bootP2 case19_29) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot19_29_BL0h2_3 : powLoop 5 ((10^21-1)/case19_29.q+1) (bootP2 case19_29) 12 375 624 4 = true := boot19_29_BL0h2_3_pl.down

theorem boot19_29_btop_1 : powLoop 5 ((10^21-1)/case19_29.q+1) (bootP2 case19_29) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot19_29_BL0h1_2 boot19_29_BL0h2_3

theorem boot19_29 : scanBoot case19_29 = true := boot19_29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_2_pl : PLift (scanGap case19_29 2 = true) := ⟨by decide +kernel⟩
theorem gap19_29_2 : scanGap case19_29 2 = true := gap19_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_7_pl : PLift (scanGap case19_29 7 = true) := ⟨by decide +kernel⟩
theorem gap19_29_7 : scanGap case19_29 7 = true := gap19_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_10_pl : PLift (scanGap case19_29 10 = true) := ⟨by decide +kernel⟩
theorem gap19_29_10 : scanGap case19_29 10 = true := gap19_29_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_11_pl : PLift (scanGap case19_29 11 = true) := ⟨by decide +kernel⟩
theorem gap19_29_11 : scanGap case19_29 11 = true := gap19_29_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_12_pl : PLift (scanGap case19_29 12 = true) := ⟨by decide +kernel⟩
theorem gap19_29_12 : scanGap case19_29 12 = true := gap19_29_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_13_pl : PLift (scanGap case19_29 13 = true) := ⟨by decide +kernel⟩
theorem gap19_29_13 : scanGap case19_29 13 = true := gap19_29_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_14_pl : PLift (scanGap case19_29 14 = true) := ⟨by decide +kernel⟩
theorem gap19_29_14 : scanGap case19_29 14 = true := gap19_29_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_17_pl : PLift (scanGap case19_29 17 = true) := ⟨by decide +kernel⟩
theorem gap19_29_17 : scanGap case19_29 17 = true := gap19_29_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_29_36_pl : PLift (scanGap case19_29 36 = true) := ⟨by decide +kernel⟩
theorem gap19_29_36 : scanGap case19_29 36 = true := gap19_29_36_pl.down

theorem scan19_29 : ScanOK case19_29 := ⟨boot19_29, fun z hz => by
  simp only [case19_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_29_2
  · exact gap19_29_7
  · exact gap19_29_10
  · exact gap19_29_11
  · exact gap19_29_12
  · exact gap19_29_13
  · exact gap19_29_14
  · exact gap19_29_17
  · exact gap19_29_36
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_31_pl : PLift (Seeded case19_31) := ⟨
  start (g:=17) (k:=81) (n:=60667) (last:=31)
    (L:=[1, 3, 5, 15, 19, 25, 31]) (D:=[57, 75, 93, 95, 125, 155, 285, 375, 465, 475, 589, 775, 1425, 1767, 2325, 2375, 2945, 3875, 7125, 8835, 11625, 14725]) (by decide +kernel)⟩
theorem seed19_31 : Seeded case19_31 := seed19_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_31_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case19_31.q+1) 375 || (bootP2 case19_31) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot19_31_BL0h1_2 : (Nat.ble ((10^21-1)/case19_31.q+1) 375 || (bootP2 case19_31) 375 624) = true := boot19_31_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_31_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case19_31.q+1) (bootP2 case19_31) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot19_31_BL0h2_3 : powLoop 5 ((10^21-1)/case19_31.q+1) (bootP2 case19_31) 12 375 624 4 = true := boot19_31_BL0h2_3_pl.down

theorem boot19_31_btop_1 : powLoop 5 ((10^21-1)/case19_31.q+1) (bootP2 case19_31) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot19_31_BL0h1_2 boot19_31_BL0h2_3

theorem boot19_31 : scanBoot case19_31 = true := boot19_31_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_2_pl : PLift (scanGap case19_31 2 = true) := ⟨by decide +kernel⟩
theorem gap19_31_2 : scanGap case19_31 2 = true := gap19_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_7_pl : PLift (scanGap case19_31 7 = true) := ⟨by decide +kernel⟩
theorem gap19_31_7 : scanGap case19_31 7 = true := gap19_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_10_pl : PLift (scanGap case19_31 10 = true) := ⟨by decide +kernel⟩
theorem gap19_31_10 : scanGap case19_31 10 = true := gap19_31_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_11_pl : PLift (scanGap case19_31 11 = true) := ⟨by decide +kernel⟩
theorem gap19_31_11 : scanGap case19_31 11 = true := gap19_31_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_12_pl : PLift (scanGap case19_31 12 = true) := ⟨by decide +kernel⟩
theorem gap19_31_12 : scanGap case19_31 12 = true := gap19_31_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_13_pl : PLift (scanGap case19_31 13 = true) := ⟨by decide +kernel⟩
theorem gap19_31_13 : scanGap case19_31 13 = true := gap19_31_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_14_pl : PLift (scanGap case19_31 14 = true) := ⟨by decide +kernel⟩
theorem gap19_31_14 : scanGap case19_31 14 = true := gap19_31_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_31_17_pl : PLift (scanGap case19_31 17 = true) := ⟨by decide +kernel⟩
theorem gap19_31_17 : scanGap case19_31 17 = true := gap19_31_17_pl.down

theorem scan19_31 : ScanOK case19_31 := ⟨boot19_31, fun z hz => by
  simp only [case19_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_31_2
  · exact gap19_31_7
  · exact gap19_31_10
  · exact gap19_31_11
  · exact gap19_31_12
  · exact gap19_31_13
  · exact gap19_31_14
  · exact gap19_31_17
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_37_pl : PLift (Seeded case19_37) := ⟨
  start (g:=69) (k:=262) (n:=69945) (last:=95)
    (L:=[1, 3, 5, 15, 19, 25, 37, 57, 75, 95]) (D:=[111, 125, 185, 285, 375, 475, 555, 703, 925, 1425, 2109, 2375, 2775, 3515, 4625, 7125, 10545, 13875, 17575]) (by decide +kernel)⟩
theorem seed19_37 : Seeded case19_37 := seed19_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_37_pl : PLift (scanBoot case19_37 = true) := ⟨by decide +kernel⟩
theorem boot19_37 : scanBoot case19_37 = true := boot19_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_2_pl : PLift (scanGap case19_37 2 = true) := ⟨by decide +kernel⟩
theorem gap19_37_2 : scanGap case19_37 2 = true := gap19_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_7_pl : PLift (scanGap case19_37 7 = true) := ⟨by decide +kernel⟩
theorem gap19_37_7 : scanGap case19_37 7 = true := gap19_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_10_pl : PLift (scanGap case19_37 10 = true) := ⟨by decide +kernel⟩
theorem gap19_37_10 : scanGap case19_37 10 = true := gap19_37_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_11_pl : PLift (scanGap case19_37 11 = true) := ⟨by decide +kernel⟩
theorem gap19_37_11 : scanGap case19_37 11 = true := gap19_37_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_12_pl : PLift (scanGap case19_37 12 = true) := ⟨by decide +kernel⟩
theorem gap19_37_12 : scanGap case19_37 12 = true := gap19_37_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_13_pl : PLift (scanGap case19_37 13 = true) := ⟨by decide +kernel⟩
theorem gap19_37_13 : scanGap case19_37 13 = true := gap19_37_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_14_pl : PLift (scanGap case19_37 14 = true) := ⟨by decide +kernel⟩
theorem gap19_37_14 : scanGap case19_37 14 = true := gap19_37_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_17_pl : PLift (scanGap case19_37 17 = true) := ⟨by decide +kernel⟩
theorem gap19_37_17 : scanGap case19_37 17 = true := gap19_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_32_pl : PLift (scanGap case19_37 32 = true) := ⟨by decide +kernel⟩
theorem gap19_37_32 : scanGap case19_37 32 = true := gap19_37_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_36_pl : PLift (scanGap case19_37 36 = true) := ⟨by decide +kernel⟩
theorem gap19_37_36 : scanGap case19_37 36 = true := gap19_37_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_51_pl : PLift (scanGap case19_37 51 = true) := ⟨by decide +kernel⟩
theorem gap19_37_51 : scanGap case19_37 51 = true := gap19_37_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_54_pl : PLift (scanGap case19_37 54 = true) := ⟨by decide +kernel⟩
theorem gap19_37_54 : scanGap case19_37 54 = true := gap19_37_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_37_69_pl : PLift (scanGap case19_37 69 = true) := ⟨by decide +kernel⟩
theorem gap19_37_69 : scanGap case19_37 69 = true := gap19_37_69_pl.down

theorem scan19_37 : ScanOK case19_37 := ⟨boot19_37, fun z hz => by
  simp only [case19_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_37_2
  · exact gap19_37_7
  · exact gap19_37_10
  · exact gap19_37_11
  · exact gap19_37_12
  · exact gap19_37_13
  · exact gap19_37_14
  · exact gap19_37_17
  · exact gap19_37_32
  · exact gap19_37_36
  · exact gap19_37_51
  · exact gap19_37_54
  · exact gap19_37_69
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_41_pl : PLift (Seeded case19_41) := ⟨
  start (g:=55) (k:=280) (n:=76179) (last:=95)
    (L:=[1, 3, 5, 15, 19, 25, 41, 57, 75, 95]) (D:=[123, 125, 205, 285, 375, 475, 615, 779, 1025, 1425, 2337, 2375, 3075, 3895, 5125, 7125, 11685, 15375, 19475]) (by decide +kernel)⟩
theorem seed19_41 : Seeded case19_41 := seed19_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_41_pl : PLift (scanBoot case19_41 = true) := ⟨by decide +kernel⟩
theorem boot19_41 : scanBoot case19_41 = true := boot19_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_2_pl : PLift (scanGap case19_41 2 = true) := ⟨by decide +kernel⟩
theorem gap19_41_2 : scanGap case19_41 2 = true := gap19_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_7_pl : PLift (scanGap case19_41 7 = true) := ⟨by decide +kernel⟩
theorem gap19_41_7 : scanGap case19_41 7 = true := gap19_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_10_pl : PLift (scanGap case19_41 10 = true) := ⟨by decide +kernel⟩
theorem gap19_41_10 : scanGap case19_41 10 = true := gap19_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_11_pl : PLift (scanGap case19_41 11 = true) := ⟨by decide +kernel⟩
theorem gap19_41_11 : scanGap case19_41 11 = true := gap19_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_12_pl : PLift (scanGap case19_41 12 = true) := ⟨by decide +kernel⟩
theorem gap19_41_12 : scanGap case19_41 12 = true := gap19_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_13_pl : PLift (scanGap case19_41 13 = true) := ⟨by decide +kernel⟩
theorem gap19_41_13 : scanGap case19_41 13 = true := gap19_41_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_14_pl : PLift (scanGap case19_41 14 = true) := ⟨by decide +kernel⟩
theorem gap19_41_14 : scanGap case19_41 14 = true := gap19_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_17_pl : PLift (scanGap case19_41 17 = true) := ⟨by decide +kernel⟩
theorem gap19_41_17 : scanGap case19_41 17 = true := gap19_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_32_pl : PLift (scanGap case19_41 32 = true) := ⟨by decide +kernel⟩
theorem gap19_41_32 : scanGap case19_41 32 = true := gap19_41_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_36_pl : PLift (scanGap case19_41 36 = true) := ⟨by decide +kernel⟩
theorem gap19_41_36 : scanGap case19_41 36 = true := gap19_41_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_51_pl : PLift (scanGap case19_41 51 = true) := ⟨by decide +kernel⟩
theorem gap19_41_51 : scanGap case19_41 51 = true := gap19_41_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_54_pl : PLift (scanGap case19_41 54 = true) := ⟨by decide +kernel⟩
theorem gap19_41_54 : scanGap case19_41 54 = true := gap19_41_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_41_55_pl : PLift (scanGap case19_41 55 = true) := ⟨by decide +kernel⟩
theorem gap19_41_55 : scanGap case19_41 55 = true := gap19_41_55_pl.down

theorem scan19_41 : ScanOK case19_41 := ⟨boot19_41, fun z hz => by
  simp only [case19_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_41_2
  · exact gap19_41_7
  · exact gap19_41_10
  · exact gap19_41_11
  · exact gap19_41_12
  · exact gap19_41_13
  · exact gap19_41_14
  · exact gap19_41_17
  · exact gap19_41_32
  · exact gap19_41_36
  · exact gap19_41_51
  · exact gap19_41_54
  · exact gap19_41_55
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_43_pl : PLift (Seeded case19_43) := ⟨
  start (g:=56) (k:=186) (n:=79288) (last:=75)
    (L:=[1, 3, 5, 15, 19, 25, 43, 57, 75]) (D:=[95, 125, 129, 215, 285, 375, 475, 645, 817, 1075, 1425, 2375, 2451, 3225, 4085, 5375, 7125, 12255, 16125, 20425]) (by decide +kernel)⟩
theorem seed19_43 : Seeded case19_43 := seed19_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_43_pl : PLift (scanBoot case19_43 = true) := ⟨by decide +kernel⟩
theorem boot19_43 : scanBoot case19_43 = true := boot19_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_2_pl : PLift (scanGap case19_43 2 = true) := ⟨by decide +kernel⟩
theorem gap19_43_2 : scanGap case19_43 2 = true := gap19_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_7_pl : PLift (scanGap case19_43 7 = true) := ⟨by decide +kernel⟩
theorem gap19_43_7 : scanGap case19_43 7 = true := gap19_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_10_pl : PLift (scanGap case19_43 10 = true) := ⟨by decide +kernel⟩
theorem gap19_43_10 : scanGap case19_43 10 = true := gap19_43_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_11_pl : PLift (scanGap case19_43 11 = true) := ⟨by decide +kernel⟩
theorem gap19_43_11 : scanGap case19_43 11 = true := gap19_43_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_12_pl : PLift (scanGap case19_43 12 = true) := ⟨by decide +kernel⟩
theorem gap19_43_12 : scanGap case19_43 12 = true := gap19_43_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_13_pl : PLift (scanGap case19_43 13 = true) := ⟨by decide +kernel⟩
theorem gap19_43_13 : scanGap case19_43 13 = true := gap19_43_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_14_pl : PLift (scanGap case19_43 14 = true) := ⟨by decide +kernel⟩
theorem gap19_43_14 : scanGap case19_43 14 = true := gap19_43_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_17_pl : PLift (scanGap case19_43 17 = true) := ⟨by decide +kernel⟩
theorem gap19_43_17 : scanGap case19_43 17 = true := gap19_43_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_32_pl : PLift (scanGap case19_43 32 = true) := ⟨by decide +kernel⟩
theorem gap19_43_32 : scanGap case19_43 32 = true := gap19_43_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_36_pl : PLift (scanGap case19_43 36 = true) := ⟨by decide +kernel⟩
theorem gap19_43_36 : scanGap case19_43 36 = true := gap19_43_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_54_pl : PLift (scanGap case19_43 54 = true) := ⟨by decide +kernel⟩
theorem gap19_43_54 : scanGap case19_43 54 = true := gap19_43_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_55_pl : PLift (scanGap case19_43 55 = true) := ⟨by decide +kernel⟩
theorem gap19_43_55 : scanGap case19_43 55 = true := gap19_43_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_43_56_pl : PLift (scanGap case19_43 56 = true) := ⟨by decide +kernel⟩
theorem gap19_43_56 : scanGap case19_43 56 = true := gap19_43_56_pl.down

theorem scan19_43 : ScanOK case19_43 := ⟨boot19_43, fun z hz => by
  simp only [case19_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_43_2
  · exact gap19_43_7
  · exact gap19_43_10
  · exact gap19_43_11
  · exact gap19_43_12
  · exact gap19_43_13
  · exact gap19_43_14
  · exact gap19_43_17
  · exact gap19_43_32
  · exact gap19_43_36
  · exact gap19_43_54
  · exact gap19_43_55
  · exact gap19_43_56
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_47_pl : PLift (Seeded case19_47) := ⟨
  start (g:=54) (k:=192) (n:=85510) (last:=75)
    (L:=[1, 3, 5, 15, 19, 25, 47, 57, 75]) (D:=[95, 125, 141, 235, 285, 375, 475, 705, 893, 1175, 1425, 2375, 2679, 3525, 4465, 5875, 7125, 13395, 17625, 22325]) (by decide +kernel)⟩
theorem seed19_47 : Seeded case19_47 := seed19_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_47_pl : PLift (scanBoot case19_47 = true) := ⟨by decide +kernel⟩
theorem boot19_47 : scanBoot case19_47 = true := boot19_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_2_pl : PLift (scanGap case19_47 2 = true) := ⟨by decide +kernel⟩
theorem gap19_47_2 : scanGap case19_47 2 = true := gap19_47_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_7_pl : PLift (scanGap case19_47 7 = true) := ⟨by decide +kernel⟩
theorem gap19_47_7 : scanGap case19_47 7 = true := gap19_47_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_10_pl : PLift (scanGap case19_47 10 = true) := ⟨by decide +kernel⟩
theorem gap19_47_10 : scanGap case19_47 10 = true := gap19_47_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_11_pl : PLift (scanGap case19_47 11 = true) := ⟨by decide +kernel⟩
theorem gap19_47_11 : scanGap case19_47 11 = true := gap19_47_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_12_pl : PLift (scanGap case19_47 12 = true) := ⟨by decide +kernel⟩
theorem gap19_47_12 : scanGap case19_47 12 = true := gap19_47_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_13_pl : PLift (scanGap case19_47 13 = true) := ⟨by decide +kernel⟩
theorem gap19_47_13 : scanGap case19_47 13 = true := gap19_47_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_14_pl : PLift (scanGap case19_47 14 = true) := ⟨by decide +kernel⟩
theorem gap19_47_14 : scanGap case19_47 14 = true := gap19_47_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_17_pl : PLift (scanGap case19_47 17 = true) := ⟨by decide +kernel⟩
theorem gap19_47_17 : scanGap case19_47 17 = true := gap19_47_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_32_pl : PLift (scanGap case19_47 32 = true) := ⟨by decide +kernel⟩
theorem gap19_47_32 : scanGap case19_47 32 = true := gap19_47_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_36_pl : PLift (scanGap case19_47 36 = true) := ⟨by decide +kernel⟩
theorem gap19_47_36 : scanGap case19_47 36 = true := gap19_47_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_47_54_pl : PLift (scanGap case19_47 54 = true) := ⟨by decide +kernel⟩
theorem gap19_47_54 : scanGap case19_47 54 = true := gap19_47_54_pl.down

theorem scan19_47 : ScanOK case19_47 := ⟨boot19_47, fun z hz => by
  simp only [case19_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_47_2
  · exact gap19_47_7
  · exact gap19_47_10
  · exact gap19_47_11
  · exact gap19_47_12
  · exact gap19_47_13
  · exact gap19_47_14
  · exact gap19_47_17
  · exact gap19_47_32
  · exact gap19_47_36
  · exact gap19_47_54
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed19_53_pl : PLift (Seeded case19_53) := ⟨
  start (g:=89) (k:=258) (n:=94805) (last:=95)
    (L:=[1, 3, 5, 15, 19, 25, 53, 57, 75, 95]) (D:=[125, 159, 265, 285, 375, 475, 795, 1007, 1325, 1425, 2375, 3021, 3975, 5035, 6625, 7125, 15105, 19875, 25175]) (by decide +kernel)⟩
theorem seed19_53 : Seeded case19_53 := seed19_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_53_pl : PLift (scanBoot case19_53 = true) := ⟨by decide +kernel⟩
theorem boot19_53 : scanBoot case19_53 = true := boot19_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_2_pl : PLift (scanGap case19_53 2 = true) := ⟨by decide +kernel⟩
theorem gap19_53_2 : scanGap case19_53 2 = true := gap19_53_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_7_pl : PLift (scanGap case19_53 7 = true) := ⟨by decide +kernel⟩
theorem gap19_53_7 : scanGap case19_53 7 = true := gap19_53_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_10_pl : PLift (scanGap case19_53 10 = true) := ⟨by decide +kernel⟩
theorem gap19_53_10 : scanGap case19_53 10 = true := gap19_53_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_11_pl : PLift (scanGap case19_53 11 = true) := ⟨by decide +kernel⟩
theorem gap19_53_11 : scanGap case19_53 11 = true := gap19_53_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_12_pl : PLift (scanGap case19_53 12 = true) := ⟨by decide +kernel⟩
theorem gap19_53_12 : scanGap case19_53 12 = true := gap19_53_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_13_pl : PLift (scanGap case19_53 13 = true) := ⟨by decide +kernel⟩
theorem gap19_53_13 : scanGap case19_53 13 = true := gap19_53_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_14_pl : PLift (scanGap case19_53 14 = true) := ⟨by decide +kernel⟩
theorem gap19_53_14 : scanGap case19_53 14 = true := gap19_53_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_17_pl : PLift (scanGap case19_53 17 = true) := ⟨by decide +kernel⟩
theorem gap19_53_17 : scanGap case19_53 17 = true := gap19_53_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_32_pl : PLift (scanGap case19_53 32 = true) := ⟨by decide +kernel⟩
theorem gap19_53_32 : scanGap case19_53 32 = true := gap19_53_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_36_pl : PLift (scanGap case19_53 36 = true) := ⟨by decide +kernel⟩
theorem gap19_53_36 : scanGap case19_53 36 = true := gap19_53_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_51_pl : PLift (scanGap case19_53 51 = true) := ⟨by decide +kernel⟩
theorem gap19_53_51 : scanGap case19_53 51 = true := gap19_53_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_55_pl : PLift (scanGap case19_53 55 = true) := ⟨by decide +kernel⟩
theorem gap19_53_55 : scanGap case19_53 55 = true := gap19_53_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_70_pl : PLift (scanGap case19_53 70 = true) := ⟨by decide +kernel⟩
theorem gap19_53_70 : scanGap case19_53 70 = true := gap19_53_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_53_89_pl : PLift (scanGap case19_53 89 = true) := ⟨by decide +kernel⟩
theorem gap19_53_89 : scanGap case19_53 89 = true := gap19_53_89_pl.down

theorem scan19_53 : ScanOK case19_53 := ⟨boot19_53, fun z hz => by
  simp only [case19_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap19_53_2
  · exact gap19_53_7
  · exact gap19_53_10
  · exact gap19_53_11
  · exact gap19_53_12
  · exact gap19_53_13
  · exact gap19_53_14
  · exact gap19_53_17
  · exact gap19_53_32
  · exact gap19_53_36
  · exact gap19_53_51
  · exact gap19_53_55
  · exact gap19_53_70
  · exact gap19_53_89
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed23_29_pl : PLift (Seeded case23_29) := ⟨
  start (g:=65) (k:=179) (n:=65689) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 29, 69, 75]) (D:=[87, 115, 125, 145, 345, 375, 435, 575, 667, 725, 1725, 2001, 2175, 2875, 3335, 3625, 8625, 10005, 10875, 16675]) (by decide +kernel)⟩
theorem seed23_29 : Seeded case23_29 := seed23_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_29_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case23_29.q+1) 375 || (bootP2 case23_29) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot23_29_BL0h1_2 : (Nat.ble ((10^21-1)/case23_29.q+1) 375 || (bootP2 case23_29) 375 624) = true := boot23_29_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_29_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case23_29.q+1) (bootP2 case23_29) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot23_29_BL0h2_3 : powLoop 5 ((10^21-1)/case23_29.q+1) (bootP2 case23_29) 12 375 624 4 = true := boot23_29_BL0h2_3_pl.down

theorem boot23_29_btop_1 : powLoop 5 ((10^21-1)/case23_29.q+1) (bootP2 case23_29) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot23_29_BL0h1_2 boot23_29_BL0h2_3

theorem boot23_29 : scanBoot case23_29 = true := boot23_29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_2_pl : PLift (scanGap case23_29 2 = true) := ⟨by decide +kernel⟩
theorem gap23_29_2 : scanGap case23_29 2 = true := gap23_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_7_pl : PLift (scanGap case23_29 7 = true) := ⟨by decide +kernel⟩
theorem gap23_29_7 : scanGap case23_29 7 = true := gap23_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_10_pl : PLift (scanGap case23_29 10 = true) := ⟨by decide +kernel⟩
theorem gap23_29_10 : scanGap case23_29 10 = true := gap23_29_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_11_pl : PLift (scanGap case23_29 11 = true) := ⟨by decide +kernel⟩
theorem gap23_29_11 : scanGap case23_29 11 = true := gap23_29_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_12_pl : PLift (scanGap case23_29 12 = true) := ⟨by decide +kernel⟩
theorem gap23_29_12 : scanGap case23_29 12 = true := gap23_29_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_13_pl : PLift (scanGap case23_29 13 = true) := ⟨by decide +kernel⟩
theorem gap23_29_13 : scanGap case23_29 13 = true := gap23_29_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_14_pl : PLift (scanGap case23_29 14 = true) := ⟨by decide +kernel⟩
theorem gap23_29_14 : scanGap case23_29 14 = true := gap23_29_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_17_pl : PLift (scanGap case23_29 17 = true) := ⟨by decide +kernel⟩
theorem gap23_29_17 : scanGap case23_29 17 = true := gap23_29_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_22_pl : PLift (scanGap case23_29 22 = true) := ⟨by decide +kernel⟩
theorem gap23_29_22 : scanGap case23_29 22 = true := gap23_29_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_36_pl : PLift (scanGap case23_29 36 = true) := ⟨by decide +kernel⟩
theorem gap23_29_36 : scanGap case23_29 36 = true := gap23_29_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_29_65_pl : PLift (scanGap case23_29 65 = true) := ⟨by decide +kernel⟩
theorem gap23_29_65 : scanGap case23_29 65 = true := gap23_29_65_pl.down

theorem scan23_29 : ScanOK case23_29 := ⟨boot23_29, fun z hz => by
  simp only [case23_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap23_29_2
  · exact gap23_29_7
  · exact gap23_29_10
  · exact gap23_29_11
  · exact gap23_29_12
  · exact gap23_29_13
  · exact gap23_29_14
  · exact gap23_29_17
  · exact gap23_29_22
  · exact gap23_29_36
  · exact gap23_29_65
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed23_31_pl : PLift (Seeded case23_31) := ⟨
  start (g:=86) (k:=253) (n:=69170) (last:=93)
    (L:=[1, 3, 5, 15, 23, 25, 31, 69, 75, 93]) (D:=[115, 125, 155, 345, 375, 465, 575, 713, 775, 1725, 2139, 2325, 2875, 3565, 3875, 8625, 10695, 11625, 17825]) (by decide +kernel)⟩
theorem seed23_31 : Seeded case23_31 := seed23_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_31_pl : PLift (scanBoot case23_31 = true) := ⟨by decide +kernel⟩
theorem boot23_31 : scanBoot case23_31 = true := boot23_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_2_pl : PLift (scanGap case23_31 2 = true) := ⟨by decide +kernel⟩
theorem gap23_31_2 : scanGap case23_31 2 = true := gap23_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_7_pl : PLift (scanGap case23_31 7 = true) := ⟨by decide +kernel⟩
theorem gap23_31_7 : scanGap case23_31 7 = true := gap23_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_10_pl : PLift (scanGap case23_31 10 = true) := ⟨by decide +kernel⟩
theorem gap23_31_10 : scanGap case23_31 10 = true := gap23_31_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_11_pl : PLift (scanGap case23_31 11 = true) := ⟨by decide +kernel⟩
theorem gap23_31_11 : scanGap case23_31 11 = true := gap23_31_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_12_pl : PLift (scanGap case23_31 12 = true) := ⟨by decide +kernel⟩
theorem gap23_31_12 : scanGap case23_31 12 = true := gap23_31_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_13_pl : PLift (scanGap case23_31 13 = true) := ⟨by decide +kernel⟩
theorem gap23_31_13 : scanGap case23_31 13 = true := gap23_31_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_14_pl : PLift (scanGap case23_31 14 = true) := ⟨by decide +kernel⟩
theorem gap23_31_14 : scanGap case23_31 14 = true := gap23_31_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_17_pl : PLift (scanGap case23_31 17 = true) := ⟨by decide +kernel⟩
theorem gap23_31_17 : scanGap case23_31 17 = true := gap23_31_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_22_pl : PLift (scanGap case23_31 22 = true) := ⟨by decide +kernel⟩
theorem gap23_31_22 : scanGap case23_31 22 = true := gap23_31_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_31_86_pl : PLift (scanGap case23_31 86 = true) := ⟨by decide +kernel⟩
theorem gap23_31_86 : scanGap case23_31 86 = true := gap23_31_86_pl.down

theorem scan23_31 : ScanOK case23_31 := ⟨boot23_31, fun z hz => by
  simp only [case23_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap23_31_2
  · exact gap23_31_7
  · exact gap23_31_10
  · exact gap23_31_11
  · exact gap23_31_12
  · exact gap23_31_13
  · exact gap23_31_14
  · exact gap23_31_17
  · exact gap23_31_22
  · exact gap23_31_86
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed23_37_pl : PLift (Seeded case23_37) := ⟨
  start (g:=59) (k:=193) (n:=143528) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 37, 69, 75]) (D:=[111, 115, 125, 185, 345, 375, 555, 575, 851, 925, 1725, 2553, 2775, 2875, 4255, 4625, 8625, 12765, 13875, 21275, 63825]) (by decide +kernel)⟩
theorem seed23_37 : Seeded case23_37 := seed23_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_37_pl : PLift (scanBoot case23_37 = true) := ⟨by decide +kernel⟩
theorem boot23_37 : scanBoot case23_37 = true := boot23_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_2_pl : PLift (scanGap case23_37 2 = true) := ⟨by decide +kernel⟩
theorem gap23_37_2 : scanGap case23_37 2 = true := gap23_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_7_pl : PLift (scanGap case23_37 7 = true) := ⟨by decide +kernel⟩
theorem gap23_37_7 : scanGap case23_37 7 = true := gap23_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_10_pl : PLift (scanGap case23_37 10 = true) := ⟨by decide +kernel⟩
theorem gap23_37_10 : scanGap case23_37 10 = true := gap23_37_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_11_pl : PLift (scanGap case23_37 11 = true) := ⟨by decide +kernel⟩
theorem gap23_37_11 : scanGap case23_37 11 = true := gap23_37_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_12_pl : PLift (scanGap case23_37 12 = true) := ⟨by decide +kernel⟩
theorem gap23_37_12 : scanGap case23_37 12 = true := gap23_37_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_13_pl : PLift (scanGap case23_37 13 = true) := ⟨by decide +kernel⟩
theorem gap23_37_13 : scanGap case23_37 13 = true := gap23_37_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_14_pl : PLift (scanGap case23_37 14 = true) := ⟨by decide +kernel⟩
theorem gap23_37_14 : scanGap case23_37 14 = true := gap23_37_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_17_pl : PLift (scanGap case23_37 17 = true) := ⟨by decide +kernel⟩
theorem gap23_37_17 : scanGap case23_37 17 = true := gap23_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_22_pl : PLift (scanGap case23_37 22 = true) := ⟨by decide +kernel⟩
theorem gap23_37_22 : scanGap case23_37 22 = true := gap23_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_35_pl : PLift (scanGap case23_37 35 = true) := ⟨by decide +kernel⟩
theorem gap23_37_35 : scanGap case23_37 35 = true := gap23_37_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_36_pl : PLift (scanGap case23_37 36 = true) := ⟨by decide +kernel⟩
theorem gap23_37_36 : scanGap case23_37 36 = true := gap23_37_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_50_pl : PLift (scanGap case23_37 50 = true) := ⟨by decide +kernel⟩
theorem gap23_37_50 : scanGap case23_37 50 = true := gap23_37_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_37_59_pl : PLift (scanGap case23_37 59 = true) := ⟨by decide +kernel⟩
theorem gap23_37_59 : scanGap case23_37 59 = true := gap23_37_59_pl.down

theorem scan23_37 : ScanOK case23_37 := ⟨boot23_37, fun z hz => by
  simp only [case23_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap23_37_2
  · exact gap23_37_7
  · exact gap23_37_10
  · exact gap23_37_11
  · exact gap23_37_12
  · exact gap23_37_13
  · exact gap23_37_14
  · exact gap23_37_17
  · exact gap23_37_22
  · exact gap23_37_35
  · exact gap23_37_36
  · exact gap23_37_50
  · exact gap23_37_59
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed23_41_pl : PLift (Seeded case23_41) := ⟨
  start (g:=58) (k:=198) (n:=157433) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 41, 69, 75]) (D:=[115, 123, 125, 205, 345, 375, 575, 615, 943, 1025, 1725, 2829, 2875, 3075, 4715, 5125, 8625, 14145, 15375, 23575, 70725]) (by decide +kernel)⟩
theorem seed23_41 : Seeded case23_41 := seed23_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_41_pl : PLift (scanBoot case23_41 = true) := ⟨by decide +kernel⟩
theorem boot23_41 : scanBoot case23_41 = true := boot23_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_2_pl : PLift (scanGap case23_41 2 = true) := ⟨by decide +kernel⟩
theorem gap23_41_2 : scanGap case23_41 2 = true := gap23_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_7_pl : PLift (scanGap case23_41 7 = true) := ⟨by decide +kernel⟩
theorem gap23_41_7 : scanGap case23_41 7 = true := gap23_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_10_pl : PLift (scanGap case23_41 10 = true) := ⟨by decide +kernel⟩
theorem gap23_41_10 : scanGap case23_41 10 = true := gap23_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_11_pl : PLift (scanGap case23_41 11 = true) := ⟨by decide +kernel⟩
theorem gap23_41_11 : scanGap case23_41 11 = true := gap23_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_12_pl : PLift (scanGap case23_41 12 = true) := ⟨by decide +kernel⟩
theorem gap23_41_12 : scanGap case23_41 12 = true := gap23_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_13_pl : PLift (scanGap case23_41 13 = true) := ⟨by decide +kernel⟩
theorem gap23_41_13 : scanGap case23_41 13 = true := gap23_41_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_14_pl : PLift (scanGap case23_41 14 = true) := ⟨by decide +kernel⟩
theorem gap23_41_14 : scanGap case23_41 14 = true := gap23_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_17_pl : PLift (scanGap case23_41 17 = true) := ⟨by decide +kernel⟩
theorem gap23_41_17 : scanGap case23_41 17 = true := gap23_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_22_pl : PLift (scanGap case23_41 22 = true) := ⟨by decide +kernel⟩
theorem gap23_41_22 : scanGap case23_41 22 = true := gap23_41_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_35_pl : PLift (scanGap case23_41 35 = true) := ⟨by decide +kernel⟩
theorem gap23_41_35 : scanGap case23_41 35 = true := gap23_41_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_36_pl : PLift (scanGap case23_41 36 = true) := ⟨by decide +kernel⟩
theorem gap23_41_36 : scanGap case23_41 36 = true := gap23_41_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_37_pl : PLift (scanGap case23_41 37 = true) := ⟨by decide +kernel⟩
theorem gap23_41_37 : scanGap case23_41 37 = true := gap23_41_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_55_pl : PLift (scanGap case23_41 55 = true) := ⟨by decide +kernel⟩
theorem gap23_41_55 : scanGap case23_41 55 = true := gap23_41_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_41_58_pl : PLift (scanGap case23_41 58 = true) := ⟨by decide +kernel⟩
theorem gap23_41_58 : scanGap case23_41 58 = true := gap23_41_58_pl.down

theorem scan23_41 : ScanOK case23_41 := ⟨boot23_41, fun z hz => by
  simp only [case23_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap23_41_2
  · exact gap23_41_7
  · exact gap23_41_10
  · exact gap23_41_11
  · exact gap23_41_12
  · exact gap23_41_13
  · exact gap23_41_14
  · exact gap23_41_17
  · exact gap23_41_22
  · exact gap23_41_35
  · exact gap23_41_36
  · exact gap23_41_37
  · exact gap23_41_55
  · exact gap23_41_58
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed23_43_pl : PLift (Seeded case23_43) := ⟨
  start (g:=65) (k:=193) (n:=164378) (last:=75)
    (L:=[1, 3, 5, 15, 23, 25, 43, 69, 75]) (D:=[115, 125, 129, 215, 345, 375, 575, 645, 989, 1075, 1725, 2875, 2967, 3225, 4945, 5375, 8625, 14835, 16125, 24725, 74175]) (by decide +kernel)⟩
theorem seed23_43 : Seeded case23_43 := seed23_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_43_pl : PLift (scanBoot case23_43 = true) := ⟨by decide +kernel⟩
theorem boot23_43 : scanBoot case23_43 = true := boot23_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_2_pl : PLift (scanGap case23_43 2 = true) := ⟨by decide +kernel⟩
theorem gap23_43_2 : scanGap case23_43 2 = true := gap23_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_7_pl : PLift (scanGap case23_43 7 = true) := ⟨by decide +kernel⟩
theorem gap23_43_7 : scanGap case23_43 7 = true := gap23_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_10_pl : PLift (scanGap case23_43 10 = true) := ⟨by decide +kernel⟩
theorem gap23_43_10 : scanGap case23_43 10 = true := gap23_43_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_11_pl : PLift (scanGap case23_43 11 = true) := ⟨by decide +kernel⟩
theorem gap23_43_11 : scanGap case23_43 11 = true := gap23_43_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_12_pl : PLift (scanGap case23_43 12 = true) := ⟨by decide +kernel⟩
theorem gap23_43_12 : scanGap case23_43 12 = true := gap23_43_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_13_pl : PLift (scanGap case23_43 13 = true) := ⟨by decide +kernel⟩
theorem gap23_43_13 : scanGap case23_43 13 = true := gap23_43_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_14_pl : PLift (scanGap case23_43 14 = true) := ⟨by decide +kernel⟩
theorem gap23_43_14 : scanGap case23_43 14 = true := gap23_43_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_17_pl : PLift (scanGap case23_43 17 = true) := ⟨by decide +kernel⟩
theorem gap23_43_17 : scanGap case23_43 17 = true := gap23_43_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_22_pl : PLift (scanGap case23_43 22 = true) := ⟨by decide +kernel⟩
theorem gap23_43_22 : scanGap case23_43 22 = true := gap23_43_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_35_pl : PLift (scanGap case23_43 35 = true) := ⟨by decide +kernel⟩
theorem gap23_43_35 : scanGap case23_43 35 = true := gap23_43_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_36_pl : PLift (scanGap case23_43 36 = true) := ⟨by decide +kernel⟩
theorem gap23_43_36 : scanGap case23_43 36 = true := gap23_43_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_37_pl : PLift (scanGap case23_43 37 = true) := ⟨by decide +kernel⟩
theorem gap23_43_37 : scanGap case23_43 37 = true := gap23_43_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_50_pl : PLift (scanGap case23_43 50 = true) := ⟨by decide +kernel⟩
theorem gap23_43_50 : scanGap case23_43 50 = true := gap23_43_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_55_pl : PLift (scanGap case23_43 55 = true) := ⟨by decide +kernel⟩
theorem gap23_43_55 : scanGap case23_43 55 = true := gap23_43_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_60_pl : PLift (scanGap case23_43 60 = true) := ⟨by decide +kernel⟩
theorem gap23_43_60 : scanGap case23_43 60 = true := gap23_43_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_43_65_pl : PLift (scanGap case23_43 65 = true) := ⟨by decide +kernel⟩
theorem gap23_43_65 : scanGap case23_43 65 = true := gap23_43_65_pl.down

theorem scan23_43 : ScanOK case23_43 := ⟨boot23_43, fun z hz => by
  simp only [case23_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap23_43_2
  · exact gap23_43_7
  · exact gap23_43_10
  · exact gap23_43_11
  · exact gap23_43_12
  · exact gap23_43_13
  · exact gap23_43_14
  · exact gap23_43_17
  · exact gap23_43_22
  · exact gap23_43_35
  · exact gap23_43_36
  · exact gap23_43_37
  · exact gap23_43_50
  · exact gap23_43_55
  · exact gap23_43_60
  · exact gap23_43_65
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed23_47_pl : PLift (Seeded case23_47) := ⟨
  start (g:=82) (k:=295) (n:=178265) (last:=115)
    (L:=[1, 3, 5, 15, 23, 25, 47, 69, 75, 115]) (D:=[125, 141, 235, 345, 375, 575, 705, 1081, 1175, 1725, 2875, 3243, 3525, 5405, 5875, 8625, 16215, 17625, 27025, 81075]) (by decide +kernel)⟩
theorem seed23_47 : Seeded case23_47 := seed23_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_47_pl : PLift (scanBoot case23_47 = true) := ⟨by decide +kernel⟩
theorem boot23_47 : scanBoot case23_47 = true := boot23_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_2_pl : PLift (scanGap case23_47 2 = true) := ⟨by decide +kernel⟩
theorem gap23_47_2 : scanGap case23_47 2 = true := gap23_47_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_7_pl : PLift (scanGap case23_47 7 = true) := ⟨by decide +kernel⟩
theorem gap23_47_7 : scanGap case23_47 7 = true := gap23_47_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_10_pl : PLift (scanGap case23_47 10 = true) := ⟨by decide +kernel⟩
theorem gap23_47_10 : scanGap case23_47 10 = true := gap23_47_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_11_pl : PLift (scanGap case23_47 11 = true) := ⟨by decide +kernel⟩
theorem gap23_47_11 : scanGap case23_47 11 = true := gap23_47_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_12_pl : PLift (scanGap case23_47 12 = true) := ⟨by decide +kernel⟩
theorem gap23_47_12 : scanGap case23_47 12 = true := gap23_47_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_13_pl : PLift (scanGap case23_47 13 = true) := ⟨by decide +kernel⟩
theorem gap23_47_13 : scanGap case23_47 13 = true := gap23_47_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_14_pl : PLift (scanGap case23_47 14 = true) := ⟨by decide +kernel⟩
theorem gap23_47_14 : scanGap case23_47 14 = true := gap23_47_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_17_pl : PLift (scanGap case23_47 17 = true) := ⟨by decide +kernel⟩
theorem gap23_47_17 : scanGap case23_47 17 = true := gap23_47_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_22_pl : PLift (scanGap case23_47 22 = true) := ⟨by decide +kernel⟩
theorem gap23_47_22 : scanGap case23_47 22 = true := gap23_47_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_35_pl : PLift (scanGap case23_47 35 = true) := ⟨by decide +kernel⟩
theorem gap23_47_35 : scanGap case23_47 35 = true := gap23_47_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_36_pl : PLift (scanGap case23_47 36 = true) := ⟨by decide +kernel⟩
theorem gap23_47_36 : scanGap case23_47 36 = true := gap23_47_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_37_pl : PLift (scanGap case23_47 37 = true) := ⟨by decide +kernel⟩
theorem gap23_47_37 : scanGap case23_47 37 = true := gap23_47_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_58_pl : PLift (scanGap case23_47 58 = true) := ⟨by decide +kernel⟩
theorem gap23_47_58 : scanGap case23_47 58 = true := gap23_47_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_59_pl : PLift (scanGap case23_47 59 = true) := ⟨by decide +kernel⟩
theorem gap23_47_59 : scanGap case23_47 59 = true := gap23_47_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_60_pl : PLift (scanGap case23_47 60 = true) := ⟨by decide +kernel⟩
theorem gap23_47_60 : scanGap case23_47 60 = true := gap23_47_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_61_pl : PLift (scanGap case23_47 61 = true) := ⟨by decide +kernel⟩
theorem gap23_47_61 : scanGap case23_47 61 = true := gap23_47_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_47_82_pl : PLift (scanGap case23_47 82 = true) := ⟨by decide +kernel⟩
theorem gap23_47_82 : scanGap case23_47 82 = true := gap23_47_82_pl.down

theorem scan23_47 : ScanOK case23_47 := ⟨boot23_47, fun z hz => by
  simp only [case23_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap23_47_2
  · exact gap23_47_7
  · exact gap23_47_10
  · exact gap23_47_11
  · exact gap23_47_12
  · exact gap23_47_13
  · exact gap23_47_14
  · exact gap23_47_17
  · exact gap23_47_22
  · exact gap23_47_35
  · exact gap23_47_36
  · exact gap23_47_37
  · exact gap23_47_58
  · exact gap23_47_59
  · exact gap23_47_60
  · exact gap23_47_61
  · exact gap23_47_82
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed29_31_pl : PLift (Seeded case29_31) := ⟨
  start (g:=82) (k:=281) (n:=149457) (last:=93)
    (L:=[1, 3, 5, 15, 25, 29, 31, 75, 87, 93]) (D:=[125, 145, 155, 375, 435, 465, 725, 775, 899, 2175, 2325, 2697, 3625, 3875, 4495, 10875, 11625, 13485, 22475, 67425]) (by decide +kernel)⟩
theorem seed29_31 : Seeded case29_31 := seed29_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_31_pl : PLift (scanBoot case29_31 = true) := ⟨by decide +kernel⟩
theorem boot29_31 : scanBoot case29_31 = true := boot29_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_2_pl : PLift (scanGap case29_31 2 = true) := ⟨by decide +kernel⟩
theorem gap29_31_2 : scanGap case29_31 2 = true := gap29_31_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_7_pl : PLift (scanGap case29_31 7 = true) := ⟨by decide +kernel⟩
theorem gap29_31_7 : scanGap case29_31 7 = true := gap29_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_10_pl : PLift (scanGap case29_31 10 = true) := ⟨by decide +kernel⟩
theorem gap29_31_10 : scanGap case29_31 10 = true := gap29_31_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_11_pl : PLift (scanGap case29_31 11 = true) := ⟨by decide +kernel⟩
theorem gap29_31_11 : scanGap case29_31 11 = true := gap29_31_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_12_pl : PLift (scanGap case29_31 12 = true) := ⟨by decide +kernel⟩
theorem gap29_31_12 : scanGap case29_31 12 = true := gap29_31_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_13_pl : PLift (scanGap case29_31 13 = true) := ⟨by decide +kernel⟩
theorem gap29_31_13 : scanGap case29_31 13 = true := gap29_31_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_14_pl : PLift (scanGap case29_31 14 = true) := ⟨by decide +kernel⟩
theorem gap29_31_14 : scanGap case29_31 14 = true := gap29_31_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_17_pl : PLift (scanGap case29_31 17 = true) := ⟨by decide +kernel⟩
theorem gap29_31_17 : scanGap case29_31 17 = true := gap29_31_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_22_pl : PLift (scanGap case29_31 22 = true) := ⟨by decide +kernel⟩
theorem gap29_31_22 : scanGap case29_31 22 = true := gap29_31_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_27_pl : PLift (scanGap case29_31 27 = true) := ⟨by decide +kernel⟩
theorem gap29_31_27 : scanGap case29_31 27 = true := gap29_31_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_42_pl : PLift (scanGap case29_31 42 = true) := ⟨by decide +kernel⟩
theorem gap29_31_42 : scanGap case29_31 42 = true := gap29_31_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_67_pl : PLift (scanGap case29_31 67 = true) := ⟨by decide +kernel⟩
theorem gap29_31_67 : scanGap case29_31 67 = true := gap29_31_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_31_82_pl : PLift (scanGap case29_31 82 = true) := ⟨by decide +kernel⟩
theorem gap29_31_82 : scanGap case29_31 82 = true := gap29_31_82_pl.down

theorem scan29_31 : ScanOK case29_31 := ⟨boot29_31, fun z hz => by
  simp only [case29_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap29_31_2
  · exact gap29_31_7
  · exact gap29_31_10
  · exact gap29_31_11
  · exact gap29_31_12
  · exact gap29_31_13
  · exact gap29_31_14
  · exact gap29_31_17
  · exact gap29_31_22
  · exact gap29_31_27
  · exact gap29_31_42
  · exact gap29_31_67
  · exact gap29_31_82
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed29_37_pl : PLift (Seeded case29_37) := ⟨
  start (g:=64) (k:=323) (n:=174795) (last:=111)
    (L:=[1, 3, 5, 15, 25, 29, 37, 75, 87, 111]) (D:=[125, 145, 185, 375, 435, 555, 725, 925, 1073, 2175, 2775, 3219, 3625, 4625, 5365, 10875, 13875, 16095, 26825, 80475]) (by decide +kernel)⟩
theorem seed29_37 : Seeded case29_37 := seed29_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_37_pl : PLift (scanBoot case29_37 = true) := ⟨by decide +kernel⟩
theorem boot29_37 : scanBoot case29_37 = true := boot29_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_2_pl : PLift (scanGap case29_37 2 = true) := ⟨by decide +kernel⟩
theorem gap29_37_2 : scanGap case29_37 2 = true := gap29_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_7_pl : PLift (scanGap case29_37 7 = true) := ⟨by decide +kernel⟩
theorem gap29_37_7 : scanGap case29_37 7 = true := gap29_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_10_pl : PLift (scanGap case29_37 10 = true) := ⟨by decide +kernel⟩
theorem gap29_37_10 : scanGap case29_37 10 = true := gap29_37_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_11_pl : PLift (scanGap case29_37 11 = true) := ⟨by decide +kernel⟩
theorem gap29_37_11 : scanGap case29_37 11 = true := gap29_37_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_12_pl : PLift (scanGap case29_37 12 = true) := ⟨by decide +kernel⟩
theorem gap29_37_12 : scanGap case29_37 12 = true := gap29_37_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_13_pl : PLift (scanGap case29_37 13 = true) := ⟨by decide +kernel⟩
theorem gap29_37_13 : scanGap case29_37 13 = true := gap29_37_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_14_pl : PLift (scanGap case29_37 14 = true) := ⟨by decide +kernel⟩
theorem gap29_37_14 : scanGap case29_37 14 = true := gap29_37_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_17_pl : PLift (scanGap case29_37 17 = true) := ⟨by decide +kernel⟩
theorem gap29_37_17 : scanGap case29_37 17 = true := gap29_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_22_pl : PLift (scanGap case29_37 22 = true) := ⟨by decide +kernel⟩
theorem gap29_37_22 : scanGap case29_37 22 = true := gap29_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_27_pl : PLift (scanGap case29_37 27 = true) := ⟨by decide +kernel⟩
theorem gap29_37_27 : scanGap case29_37 27 = true := gap29_37_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_36_pl : PLift (scanGap case29_37 36 = true) := ⟨by decide +kernel⟩
theorem gap29_37_36 : scanGap case29_37 36 = true := gap29_37_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_39_pl : PLift (scanGap case29_37 39 = true) := ⟨by decide +kernel⟩
theorem gap29_37_39 : scanGap case29_37 39 = true := gap29_37_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_51_pl : PLift (scanGap case29_37 51 = true) := ⟨by decide +kernel⟩
theorem gap29_37_51 : scanGap case29_37 51 = true := gap29_37_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_37_64_pl : PLift (scanGap case29_37 64 = true) := ⟨by decide +kernel⟩
theorem gap29_37_64 : scanGap case29_37 64 = true := gap29_37_64_pl.down

theorem scan29_37 : ScanOK case29_37 := ⟨boot29_37, fun z hz => by
  simp only [case29_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap29_37_2
  · exact gap29_37_7
  · exact gap29_37_10
  · exact gap29_37_11
  · exact gap29_37_12
  · exact gap29_37_13
  · exact gap29_37_14
  · exact gap29_37_17
  · exact gap29_37_22
  · exact gap29_37_27
  · exact gap29_37_36
  · exact gap29_37_39
  · exact gap29_37_51
  · exact gap29_37_64
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed29_41_pl : PLift (Seeded case29_41) := ⟨
  start (g:=97) (k:=306) (n:=191642) (last:=123)
    (L:=[1, 3, 5, 15, 25, 29, 41, 75, 87, 123]) (D:=[125, 145, 205, 375, 435, 615, 725, 1025, 1189, 2175, 3075, 3567, 3625, 5125, 5945, 10875, 15375, 17835, 29725, 89175]) (by decide +kernel)⟩
theorem seed29_41 : Seeded case29_41 := seed29_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_41_pl : PLift (scanBoot case29_41 = true) := ⟨by decide +kernel⟩
theorem boot29_41 : scanBoot case29_41 = true := boot29_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_2_pl : PLift (scanGap case29_41 2 = true) := ⟨by decide +kernel⟩
theorem gap29_41_2 : scanGap case29_41 2 = true := gap29_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_7_pl : PLift (scanGap case29_41 7 = true) := ⟨by decide +kernel⟩
theorem gap29_41_7 : scanGap case29_41 7 = true := gap29_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_10_pl : PLift (scanGap case29_41 10 = true) := ⟨by decide +kernel⟩
theorem gap29_41_10 : scanGap case29_41 10 = true := gap29_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_11_pl : PLift (scanGap case29_41 11 = true) := ⟨by decide +kernel⟩
theorem gap29_41_11 : scanGap case29_41 11 = true := gap29_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_12_pl : PLift (scanGap case29_41 12 = true) := ⟨by decide +kernel⟩
theorem gap29_41_12 : scanGap case29_41 12 = true := gap29_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_13_pl : PLift (scanGap case29_41 13 = true) := ⟨by decide +kernel⟩
theorem gap29_41_13 : scanGap case29_41 13 = true := gap29_41_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_14_pl : PLift (scanGap case29_41 14 = true) := ⟨by decide +kernel⟩
theorem gap29_41_14 : scanGap case29_41 14 = true := gap29_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_17_pl : PLift (scanGap case29_41 17 = true) := ⟨by decide +kernel⟩
theorem gap29_41_17 : scanGap case29_41 17 = true := gap29_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_22_pl : PLift (scanGap case29_41 22 = true) := ⟨by decide +kernel⟩
theorem gap29_41_22 : scanGap case29_41 22 = true := gap29_41_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_27_pl : PLift (scanGap case29_41 27 = true) := ⟨by decide +kernel⟩
theorem gap29_41_27 : scanGap case29_41 27 = true := gap29_41_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_36_pl : PLift (scanGap case29_41 36 = true) := ⟨by decide +kernel⟩
theorem gap29_41_36 : scanGap case29_41 36 = true := gap29_41_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_39_pl : PLift (scanGap case29_41 39 = true) := ⟨by decide +kernel⟩
theorem gap29_41_39 : scanGap case29_41 39 = true := gap29_41_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_51_pl : PLift (scanGap case29_41 51 = true) := ⟨by decide +kernel⟩
theorem gap29_41_51 : scanGap case29_41 51 = true := gap29_41_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_68_pl : PLift (scanGap case29_41 68 = true) := ⟨by decide +kernel⟩
theorem gap29_41_68 : scanGap case29_41 68 = true := gap29_41_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_41_97_pl : PLift (scanGap case29_41 97 = true) := ⟨by decide +kernel⟩
theorem gap29_41_97 : scanGap case29_41 97 = true := gap29_41_97_pl.down

theorem scan29_41 : ScanOK case29_41 := ⟨boot29_41, fun z hz => by
  simp only [case29_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap29_41_2
  · exact gap29_41_7
  · exact gap29_41_10
  · exact gap29_41_11
  · exact gap29_41_12
  · exact gap29_41_13
  · exact gap29_41_14
  · exact gap29_41_17
  · exact gap29_41_22
  · exact gap29_41_27
  · exact gap29_41_36
  · exact gap29_41_39
  · exact gap29_41_51
  · exact gap29_41_68
  · exact gap29_41_97
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed29_43_pl : PLift (Seeded case29_43) := ⟨
  start (g:=114) (k:=293) (n:=200065) (last:=125)
    (L:=[1, 3, 5, 15, 25, 29, 43, 75, 87, 125]) (D:=[129, 145, 215, 375, 435, 645, 725, 1075, 1247, 2175, 3225, 3625, 3741, 5375, 6235, 10875, 16125, 18705, 31175, 93525]) (by decide +kernel)⟩
theorem seed29_43 : Seeded case29_43 := seed29_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_43_pl : PLift (scanBoot case29_43 = true) := ⟨by decide +kernel⟩
theorem boot29_43 : scanBoot case29_43 = true := boot29_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_2_pl : PLift (scanGap case29_43 2 = true) := ⟨by decide +kernel⟩
theorem gap29_43_2 : scanGap case29_43 2 = true := gap29_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_7_pl : PLift (scanGap case29_43 7 = true) := ⟨by decide +kernel⟩
theorem gap29_43_7 : scanGap case29_43 7 = true := gap29_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_10_pl : PLift (scanGap case29_43 10 = true) := ⟨by decide +kernel⟩
theorem gap29_43_10 : scanGap case29_43 10 = true := gap29_43_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_11_pl : PLift (scanGap case29_43 11 = true) := ⟨by decide +kernel⟩
theorem gap29_43_11 : scanGap case29_43 11 = true := gap29_43_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_12_pl : PLift (scanGap case29_43 12 = true) := ⟨by decide +kernel⟩
theorem gap29_43_12 : scanGap case29_43 12 = true := gap29_43_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_13_pl : PLift (scanGap case29_43 13 = true) := ⟨by decide +kernel⟩
theorem gap29_43_13 : scanGap case29_43 13 = true := gap29_43_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_14_pl : PLift (scanGap case29_43 14 = true) := ⟨by decide +kernel⟩
theorem gap29_43_14 : scanGap case29_43 14 = true := gap29_43_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_17_pl : PLift (scanGap case29_43 17 = true) := ⟨by decide +kernel⟩
theorem gap29_43_17 : scanGap case29_43 17 = true := gap29_43_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_22_pl : PLift (scanGap case29_43 22 = true) := ⟨by decide +kernel⟩
theorem gap29_43_22 : scanGap case29_43 22 = true := gap29_43_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_27_pl : PLift (scanGap case29_43 27 = true) := ⟨by decide +kernel⟩
theorem gap29_43_27 : scanGap case29_43 27 = true := gap29_43_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_36_pl : PLift (scanGap case29_43 36 = true) := ⟨by decide +kernel⟩
theorem gap29_43_36 : scanGap case29_43 36 = true := gap29_43_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_39_pl : PLift (scanGap case29_43 39 = true) := ⟨by decide +kernel⟩
theorem gap29_43_39 : scanGap case29_43 39 = true := gap29_43_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_42_pl : PLift (scanGap case29_43 42 = true) := ⟨by decide +kernel⟩
theorem gap29_43_42 : scanGap case29_43 42 = true := gap29_43_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_56_pl : PLift (scanGap case29_43 56 = true) := ⟨by decide +kernel⟩
theorem gap29_43_56 : scanGap case29_43 56 = true := gap29_43_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_65_pl : PLift (scanGap case29_43 65 = true) := ⟨by decide +kernel⟩
theorem gap29_43_65 : scanGap case29_43 65 = true := gap29_43_65_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_82_pl : PLift (scanGap case29_43 82 = true) := ⟨by decide +kernel⟩
theorem gap29_43_82 : scanGap case29_43 82 = true := gap29_43_82_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_85_pl : PLift (scanGap case29_43 85 = true) := ⟨by decide +kernel⟩
theorem gap29_43_85 : scanGap case29_43 85 = true := gap29_43_85_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_43_114_pl : PLift (scanGap case29_43 114 = true) := ⟨by decide +kernel⟩
theorem gap29_43_114 : scanGap case29_43 114 = true := gap29_43_114_pl.down

theorem scan29_43 : ScanOK case29_43 := ⟨boot29_43, fun z hz => by
  simp only [case29_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap29_43_2
  · exact gap29_43_7
  · exact gap29_43_10
  · exact gap29_43_11
  · exact gap29_43_12
  · exact gap29_43_13
  · exact gap29_43_14
  · exact gap29_43_17
  · exact gap29_43_22
  · exact gap29_43_27
  · exact gap29_43_36
  · exact gap29_43_39
  · exact gap29_43_42
  · exact gap29_43_56
  · exact gap29_43_65
  · exact gap29_43_82
  · exact gap29_43_85
  · exact gap29_43_114
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed31_37_pl : PLift (Seeded case31_37) := ⟨
  start (g:=27) (k:=164) (n:=185256) (last:=75)
    (L:=[1, 3, 5, 15, 25, 31, 37, 75]) (D:=[93, 111, 125, 155, 185, 375, 465, 555, 775, 925, 1147, 2325, 2775, 3441, 3875, 4625, 5735, 11625, 13875, 17205, 28675, 86025]) (by decide +kernel)⟩
theorem seed31_37 : Seeded case31_37 := seed31_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_37_pl : PLift (scanBoot case31_37 = true) := ⟨by decide +kernel⟩
theorem boot31_37 : scanBoot case31_37 = true := boot31_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_2_pl : PLift (scanGap case31_37 2 = true) := ⟨by decide +kernel⟩
theorem gap31_37_2 : scanGap case31_37 2 = true := gap31_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_7_pl : PLift (scanGap case31_37 7 = true) := ⟨by decide +kernel⟩
theorem gap31_37_7 : scanGap case31_37 7 = true := gap31_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_10_pl : PLift (scanGap case31_37 10 = true) := ⟨by decide +kernel⟩
theorem gap31_37_10 : scanGap case31_37 10 = true := gap31_37_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_11_pl : PLift (scanGap case31_37 11 = true) := ⟨by decide +kernel⟩
theorem gap31_37_11 : scanGap case31_37 11 = true := gap31_37_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_12_pl : PLift (scanGap case31_37 12 = true) := ⟨by decide +kernel⟩
theorem gap31_37_12 : scanGap case31_37 12 = true := gap31_37_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_13_pl : PLift (scanGap case31_37 13 = true) := ⟨by decide +kernel⟩
theorem gap31_37_13 : scanGap case31_37 13 = true := gap31_37_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_14_pl : PLift (scanGap case31_37 14 = true) := ⟨by decide +kernel⟩
theorem gap31_37_14 : scanGap case31_37 14 = true := gap31_37_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_17_pl : PLift (scanGap case31_37 17 = true) := ⟨by decide +kernel⟩
theorem gap31_37_17 : scanGap case31_37 17 = true := gap31_37_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_22_pl : PLift (scanGap case31_37 22 = true) := ⟨by decide +kernel⟩
theorem gap31_37_22 : scanGap case31_37 22 = true := gap31_37_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_37_27_pl : PLift (scanGap case31_37 27 = true) := ⟨by decide +kernel⟩
theorem gap31_37_27 : scanGap case31_37 27 = true := gap31_37_27_pl.down

theorem scan31_37 : ScanOK case31_37 := ⟨boot31_37, fun z hz => by
  simp only [case31_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap31_37_2
  · exact gap31_37_7
  · exact gap31_37_10
  · exact gap31_37_11
  · exact gap31_37_12
  · exact gap31_37_13
  · exact gap31_37_14
  · exact gap31_37_17
  · exact gap31_37_22
  · exact gap31_37_27
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed31_41_pl : PLift (Seeded case31_41) := ⟨
  start (g:=68) (k:=220) (n:=203087) (last:=93)
    (L:=[1, 3, 5, 15, 25, 31, 41, 75, 93]) (D:=[123, 125, 155, 205, 375, 465, 615, 775, 1025, 1271, 2325, 3075, 3813, 3875, 5125, 6355, 11625, 15375, 19065, 31775, 95325]) (by decide +kernel)⟩
theorem seed31_41 : Seeded case31_41 := seed31_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_41_pl : PLift (scanBoot case31_41 = true) := ⟨by decide +kernel⟩
theorem boot31_41 : scanBoot case31_41 = true := boot31_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_2_pl : PLift (scanGap case31_41 2 = true) := ⟨by decide +kernel⟩
theorem gap31_41_2 : scanGap case31_41 2 = true := gap31_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_7_pl : PLift (scanGap case31_41 7 = true) := ⟨by decide +kernel⟩
theorem gap31_41_7 : scanGap case31_41 7 = true := gap31_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_10_pl : PLift (scanGap case31_41 10 = true) := ⟨by decide +kernel⟩
theorem gap31_41_10 : scanGap case31_41 10 = true := gap31_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_11_pl : PLift (scanGap case31_41 11 = true) := ⟨by decide +kernel⟩
theorem gap31_41_11 : scanGap case31_41 11 = true := gap31_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_12_pl : PLift (scanGap case31_41 12 = true) := ⟨by decide +kernel⟩
theorem gap31_41_12 : scanGap case31_41 12 = true := gap31_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_13_pl : PLift (scanGap case31_41 13 = true) := ⟨by decide +kernel⟩
theorem gap31_41_13 : scanGap case31_41 13 = true := gap31_41_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_14_pl : PLift (scanGap case31_41 14 = true) := ⟨by decide +kernel⟩
theorem gap31_41_14 : scanGap case31_41 14 = true := gap31_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_17_pl : PLift (scanGap case31_41 17 = true) := ⟨by decide +kernel⟩
theorem gap31_41_17 : scanGap case31_41 17 = true := gap31_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_22_pl : PLift (scanGap case31_41 22 = true) := ⟨by decide +kernel⟩
theorem gap31_41_22 : scanGap case31_41 22 = true := gap31_41_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_27_pl : PLift (scanGap case31_41 27 = true) := ⟨by decide +kernel⟩
theorem gap31_41_27 : scanGap case31_41 27 = true := gap31_41_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_38_pl : PLift (scanGap case31_41 38 = true) := ⟨by decide +kernel⟩
theorem gap31_41_38 : scanGap case31_41 38 = true := gap31_41_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_53_pl : PLift (scanGap case31_41 53 = true) := ⟨by decide +kernel⟩
theorem gap31_41_53 : scanGap case31_41 53 = true := gap31_41_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_58_pl : PLift (scanGap case31_41 58 = true) := ⟨by decide +kernel⟩
theorem gap31_41_58 : scanGap case31_41 58 = true := gap31_41_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_63_pl : PLift (scanGap case31_41 63 = true) := ⟨by decide +kernel⟩
theorem gap31_41_63 : scanGap case31_41 63 = true := gap31_41_63_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_41_68_pl : PLift (scanGap case31_41 68 = true) := ⟨by decide +kernel⟩
theorem gap31_41_68 : scanGap case31_41 68 = true := gap31_41_68_pl.down

theorem scan31_41 : ScanOK case31_41 := ⟨boot31_41, fun z hz => by
  simp only [case31_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap31_41_2
  · exact gap31_41_7
  · exact gap31_41_10
  · exact gap31_41_11
  · exact gap31_41_12
  · exact gap31_41_13
  · exact gap31_41_14
  · exact gap31_41_17
  · exact gap31_41_22
  · exact gap31_41_27
  · exact gap31_41_38
  · exact gap31_41_53
  · exact gap31_41_58
  · exact gap31_41_63
  · exact gap31_41_68
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed31_43_pl : PLift (Seeded case31_43) := ⟨
  start (g:=85) (k:=330) (n:=212006) (last:=125)
    (L:=[1, 3, 5, 15, 25, 31, 43, 75, 93, 125]) (D:=[129, 155, 215, 375, 465, 645, 775, 1075, 1333, 2325, 3225, 3875, 3999, 5375, 6665, 11625, 16125, 19995, 33325, 99975]) (by decide +kernel)⟩
theorem seed31_43 : Seeded case31_43 := seed31_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_43_pl : PLift (scanBoot case31_43 = true) := ⟨by decide +kernel⟩
theorem boot31_43 : scanBoot case31_43 = true := boot31_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_2_pl : PLift (scanGap case31_43 2 = true) := ⟨by decide +kernel⟩
theorem gap31_43_2 : scanGap case31_43 2 = true := gap31_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_7_pl : PLift (scanGap case31_43 7 = true) := ⟨by decide +kernel⟩
theorem gap31_43_7 : scanGap case31_43 7 = true := gap31_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_10_pl : PLift (scanGap case31_43 10 = true) := ⟨by decide +kernel⟩
theorem gap31_43_10 : scanGap case31_43 10 = true := gap31_43_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_11_pl : PLift (scanGap case31_43 11 = true) := ⟨by decide +kernel⟩
theorem gap31_43_11 : scanGap case31_43 11 = true := gap31_43_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_12_pl : PLift (scanGap case31_43 12 = true) := ⟨by decide +kernel⟩
theorem gap31_43_12 : scanGap case31_43 12 = true := gap31_43_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_13_pl : PLift (scanGap case31_43 13 = true) := ⟨by decide +kernel⟩
theorem gap31_43_13 : scanGap case31_43 13 = true := gap31_43_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_14_pl : PLift (scanGap case31_43 14 = true) := ⟨by decide +kernel⟩
theorem gap31_43_14 : scanGap case31_43 14 = true := gap31_43_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_17_pl : PLift (scanGap case31_43 17 = true) := ⟨by decide +kernel⟩
theorem gap31_43_17 : scanGap case31_43 17 = true := gap31_43_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_22_pl : PLift (scanGap case31_43 22 = true) := ⟨by decide +kernel⟩
theorem gap31_43_22 : scanGap case31_43 22 = true := gap31_43_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_27_pl : PLift (scanGap case31_43 27 = true) := ⟨by decide +kernel⟩
theorem gap31_43_27 : scanGap case31_43 27 = true := gap31_43_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_38_pl : PLift (scanGap case31_43 38 = true) := ⟨by decide +kernel⟩
theorem gap31_43_38 : scanGap case31_43 38 = true := gap31_43_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_42_pl : PLift (scanGap case31_43 42 = true) := ⟨by decide +kernel⟩
theorem gap31_43_42 : scanGap case31_43 42 = true := gap31_43_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_53_pl : PLift (scanGap case31_43 53 = true) := ⟨by decide +kernel⟩
theorem gap31_43_53 : scanGap case31_43 53 = true := gap31_43_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_70_pl : PLift (scanGap case31_43 70 = true) := ⟨by decide +kernel⟩
theorem gap31_43_70 : scanGap case31_43 70 = true := gap31_43_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_43_85_pl : PLift (scanGap case31_43 85 = true) := ⟨by decide +kernel⟩
theorem gap31_43_85 : scanGap case31_43 85 = true := gap31_43_85_pl.down

theorem scan31_43 : ScanOK case31_43 := ⟨boot31_43, fun z hz => by
  simp only [case31_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap31_43_2
  · exact gap31_43_7
  · exact gap31_43_10
  · exact gap31_43_11
  · exact gap31_43_12
  · exact gap31_43_13
  · exact gap31_43_14
  · exact gap31_43_17
  · exact gap31_43_22
  · exact gap31_43_27
  · exact gap31_43_38
  · exact gap31_43_42
  · exact gap31_43_53
  · exact gap31_43_70
  · exact gap31_43_85
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed37_41_pl : PLift (Seeded case37_41) := ⟨
  start (g:=110) (k:=325) (n:=237293) (last:=123)
    (L:=[1, 3, 5, 15, 25, 37, 41, 75, 111, 123]) (D:=[125, 185, 205, 375, 555, 615, 925, 1025, 1517, 2775, 3075, 4551, 4625, 5125, 7585, 13875, 15375, 22755, 37925, 113775]) (by decide +kernel)⟩
theorem seed37_41 : Seeded case37_41 := seed37_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_41_pl : PLift (scanBoot case37_41 = true) := ⟨by decide +kernel⟩
theorem boot37_41 : scanBoot case37_41 = true := boot37_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_2_pl : PLift (scanGap case37_41 2 = true) := ⟨by decide +kernel⟩
theorem gap37_41_2 : scanGap case37_41 2 = true := gap37_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_7_pl : PLift (scanGap case37_41 7 = true) := ⟨by decide +kernel⟩
theorem gap37_41_7 : scanGap case37_41 7 = true := gap37_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_10_pl : PLift (scanGap case37_41 10 = true) := ⟨by decide +kernel⟩
theorem gap37_41_10 : scanGap case37_41 10 = true := gap37_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_11_pl : PLift (scanGap case37_41 11 = true) := ⟨by decide +kernel⟩
theorem gap37_41_11 : scanGap case37_41 11 = true := gap37_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_12_pl : PLift (scanGap case37_41 12 = true) := ⟨by decide +kernel⟩
theorem gap37_41_12 : scanGap case37_41 12 = true := gap37_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_13_pl : PLift (scanGap case37_41 13 = true) := ⟨by decide +kernel⟩
theorem gap37_41_13 : scanGap case37_41 13 = true := gap37_41_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_14_pl : PLift (scanGap case37_41 14 = true) := ⟨by decide +kernel⟩
theorem gap37_41_14 : scanGap case37_41 14 = true := gap37_41_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_17_pl : PLift (scanGap case37_41 17 = true) := ⟨by decide +kernel⟩
theorem gap37_41_17 : scanGap case37_41 17 = true := gap37_41_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_22_pl : PLift (scanGap case37_41 22 = true) := ⟨by decide +kernel⟩
theorem gap37_41_22 : scanGap case37_41 22 = true := gap37_41_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_27_pl : PLift (scanGap case37_41 27 = true) := ⟨by decide +kernel⟩
theorem gap37_41_27 : scanGap case37_41 27 = true := gap37_41_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_32_pl : PLift (scanGap case37_41 32 = true) := ⟨by decide +kernel⟩
theorem gap37_41_32 : scanGap case37_41 32 = true := gap37_41_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_35_pl : PLift (scanGap case37_41 35 = true) := ⟨by decide +kernel⟩
theorem gap37_41_35 : scanGap case37_41 35 = true := gap37_41_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_36_pl : PLift (scanGap case37_41 36 = true) := ⟨by decide +kernel⟩
theorem gap37_41_36 : scanGap case37_41 36 = true := gap37_41_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_39_pl : PLift (scanGap case37_41 39 = true) := ⟨by decide +kernel⟩
theorem gap37_41_39 : scanGap case37_41 39 = true := gap37_41_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_51_pl : PLift (scanGap case37_41 51 = true) := ⟨by decide +kernel⟩
theorem gap37_41_51 : scanGap case37_41 51 = true := gap37_41_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_54_pl : PLift (scanGap case37_41 54 = true) := ⟨by decide +kernel⟩
theorem gap37_41_54 : scanGap case37_41 54 = true := gap37_41_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_73_pl : PLift (scanGap case37_41 73 = true) := ⟨by decide +kernel⟩
theorem gap37_41_73 : scanGap case37_41 73 = true := gap37_41_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_88_pl : PLift (scanGap case37_41 88 = true) := ⟨by decide +kernel⟩
theorem gap37_41_88 : scanGap case37_41 88 = true := gap37_41_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_92_pl : PLift (scanGap case37_41 92 = true) := ⟨by decide +kernel⟩
theorem gap37_41_92 : scanGap case37_41 92 = true := gap37_41_92_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_41_110_pl : PLift (scanGap case37_41 110 = true) := ⟨by decide +kernel⟩
theorem gap37_41_110 : scanGap case37_41 110 = true := gap37_41_110_pl.down

theorem scan37_41 : ScanOK case37_41 := ⟨boot37_41, fun z hz => by
  simp only [case37_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap37_41_2
  · exact gap37_41_7
  · exact gap37_41_10
  · exact gap37_41_11
  · exact gap37_41_12
  · exact gap37_41_13
  · exact gap37_41_14
  · exact gap37_41_17
  · exact gap37_41_22
  · exact gap37_41_27
  · exact gap37_41_32
  · exact gap37_41_35
  · exact gap37_41_36
  · exact gap37_41_39
  · exact gap37_41_51
  · exact gap37_41_54
  · exact gap37_41_73
  · exact gap37_41_88
  · exact gap37_41_92
  · exact gap37_41_110
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed17_19, scan17_19⟩, ⟨⟨seed17_23, scan17_23⟩, ⟨⟨seed17_29, scan17_29⟩, ⟨⟨seed17_31, scan17_31⟩, ⟨⟨seed17_37, scan17_37⟩, ⟨⟨seed17_41, scan17_41⟩, ⟨⟨seed17_43, scan17_43⟩, ⟨⟨seed17_47, scan17_47⟩, ⟨⟨seed17_53, scan17_53⟩, ⟨⟨seed17_59, scan17_59⟩, ⟨⟨seed19_23, scan19_23⟩, ⟨⟨seed19_29, scan19_29⟩, ⟨⟨seed19_31, scan19_31⟩, ⟨⟨seed19_37, scan19_37⟩, ⟨⟨seed19_41, scan19_41⟩, ⟨⟨seed19_43, scan19_43⟩, ⟨⟨seed19_47, scan19_47⟩, ⟨⟨seed19_53, scan19_53⟩, ⟨⟨seed23_29, scan23_29⟩, ⟨⟨seed23_31, scan23_31⟩, ⟨⟨seed23_37, scan23_37⟩, ⟨⟨seed23_41, scan23_41⟩, ⟨⟨seed23_43, scan23_43⟩, ⟨⟨seed23_47, scan23_47⟩, ⟨⟨seed29_31, scan29_31⟩, ⟨⟨seed29_37, scan29_37⟩, ⟨⟨seed29_41, scan29_41⟩, ⟨⟨seed29_43, scan29_43⟩, ⟨⟨seed31_37, scan31_37⟩, ⟨⟨seed31_41, scan31_41⟩, ⟨⟨seed31_43, scan31_43⟩, ⟨⟨seed37_41, scan37_41⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T, sub, s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.cast_sum, s, Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T, ?_, val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd, ?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro b q h3 h5b hv5_lo hv5_hi hn7b hn11b hn13b hb hq _hq3 _hcop largest _n bound odd abundant primitive three_n many _E _P _R _G _gap _dvd _pos _emod4 _hno _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q h3 h5b hv5_lo hv5_hi hn7b hn11b hn13b hb hq largest bound odd abundant primitive three_n card)
