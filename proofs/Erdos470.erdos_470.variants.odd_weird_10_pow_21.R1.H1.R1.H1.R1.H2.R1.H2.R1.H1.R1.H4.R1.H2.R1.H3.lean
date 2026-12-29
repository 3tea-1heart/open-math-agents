import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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


def powLoopEven (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k + 1, m, s, s₀ =>
    Nat.ble cap m || (f m s && powLoopEven p cap f k (m * (p * p)) (s * (p * p) + s₀ * (p + 1)) s₀)

theorem powLoopEven_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * (p * p) = m1) (hs : s * (p * p) + s₀ * (p + 1) = s1)
    (h1 : (Nat.ble cap m || f m s) = true)
    (h2 : powLoopEven p cap f k m1 s1 s₀ = true) :
    powLoopEven p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs
  rw [powLoopEven]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

def scanWalk2_11 (m s : ℕ) : Bool :=
  powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 10 (m * 121) (s * 133) s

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



theorem powLoopEven_sound {p cap k M s₀ e0 r m0 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 0 < p) (hr : r < k) (ub : M * p ^ (2 * (e0 + r)) < cap)
    (hm0 : M * p ^ (2 * e0) = m0) (hs1 : s₀ * powerSum p (2 * e0) = s1)
    (ok : powLoopEven p cap f k m0 s1 s₀ = true) :
    f (M * p ^ (2 * (e0 + r))) (s₀ * powerSum p (2 * (e0 + r))) = true := by
  subst hm0; subst hs1
  induction k generalizing e0 r with
  | zero => omega
  | succ k ih =>
    simp only [powLoopEven, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have hle : M * p ^ (2 * e0) ≤ M * p ^ (2 * (e0 + r)) :=
      Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp (by omega))
    have hok := ok.resolve_left (by omega)
    rcases r with _ | r
    · simpa only [Nat.add_zero] using hok.1
    · have hm_step : M * p ^ (2 * e0) * (p * p) = M * p ^ (2 * (e0 + 1)) := by
        rw [show 2 * (e0 + 1) = 2 * e0 + 2 by omega, pow_add]; ring
      have hs_step : s₀ * powerSum p (2 * e0) * (p * p) + s₀ * (p + 1) = s₀ * powerSum p (2 * (e0 + 1)) := by
        rw [show 2 * (e0 + 1) = (2 * e0 + 1) + 1 by omega, powerSum_succ_mul, powerSum_succ_mul]
        ring
      have harg : e0 + 1 + r = e0 + (r + 1) := by omega
      have hok2 := hok.2
      rw [hm_step, hs_step] at hok2
      have hres := ih (e0 := e0 + 1) (r := r) (by omega) (by rwa [harg]) hok2
      rwa [harg] at hres

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_1_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 2 63 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_1 : testOdd (walkStepPred 2 11 3 27225 53599) 2 63 = true := w2_4_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_6_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 10 1067 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_6 : testOdd (walkStepPred 2 10 2 1824075 3644732) 10 1067 = true := w2_4_wo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_11_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 56143 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_11 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 56143 = true := w2_4_wo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_12_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 58543 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_12 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 58543 = true := w2_4_wo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_13_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 60943 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_13 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 60943 = true := w2_4_wo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_14_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 63343 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_14 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 63343 = true := w2_4_wo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_15_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 65743 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_15 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 65743 = true := w2_4_wo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_16_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 68143 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_16 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 68143 = true := w2_4_wo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_17_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 70543 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_17 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 70543 = true := w2_4_wo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_18_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 72943 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_18 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 72943 = true := w2_4_wo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_19_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 75343 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_19 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 75343 = true := w2_4_wo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_20_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 77743 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_20 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 77743 = true := w2_4_wo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_21_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 80143 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_21 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 80143 = true := w2_4_wo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_22_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 82543 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_22 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 82543 = true := w2_4_wo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_23_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 84943 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_23 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 84943 = true := w2_4_wo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_24_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 87343 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_24 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 87343 = true := w2_4_wo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_25_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 89743 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_25 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 89743 = true := w2_4_wo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_26_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 92143 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_26 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 92143 = true := w2_4_wo_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_27_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 94543 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_27 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 94543 = true := w2_4_wo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_28_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 96943 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_28 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 96943 = true := w2_4_wo_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_29_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 99343 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_29 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 99343 = true := w2_4_wo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_30_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 101743 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_30 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 101743 = true := w2_4_wo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_31_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 104143 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_31 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 104143 = true := w2_4_wo_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_32_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 106543 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_32 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 106543 = true := w2_4_wo_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_33_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 108943 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_33 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 1200 108943 = true := w2_4_wo_33_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_34_pl : PLift (testOdd (walkStepPred 2 9 1 1982769525 3965468416) 472 111343 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_34 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 472 111343 = true := w2_4_wo_34_pl.down
theorem w2_4_wc_35 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 2400 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_11 w2_4_wo_12
theorem w2_4_wc_36 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 3600 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_35 w2_4_wo_13
theorem w2_4_wc_37 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 4800 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_36 w2_4_wo_14
theorem w2_4_wc_38 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 6000 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_37 w2_4_wo_15
theorem w2_4_wc_39 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 7200 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_38 w2_4_wo_16
theorem w2_4_wc_40 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 8400 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_39 w2_4_wo_17
theorem w2_4_wc_41 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 9600 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_40 w2_4_wo_18
theorem w2_4_wc_42 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 10800 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_41 w2_4_wo_19
theorem w2_4_wc_43 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 12000 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_42 w2_4_wo_20
theorem w2_4_wc_44 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 13200 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_43 w2_4_wo_21
theorem w2_4_wc_45 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 14400 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_44 w2_4_wo_22
theorem w2_4_wc_46 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 15600 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_45 w2_4_wo_23
theorem w2_4_wc_47 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 16800 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_46 w2_4_wo_24
theorem w2_4_wc_48 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 18000 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_47 w2_4_wo_25
theorem w2_4_wc_49 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 19200 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_48 w2_4_wo_26
theorem w2_4_wc_50 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 20400 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_49 w2_4_wo_27
theorem w2_4_wc_51 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 21600 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_50 w2_4_wo_28
theorem w2_4_wc_52 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 22800 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_51 w2_4_wo_29
theorem w2_4_wc_53 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 24000 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_52 w2_4_wo_30
theorem w2_4_wc_54 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 25200 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_53 w2_4_wo_31
theorem w2_4_wc_55 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 26400 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_54 w2_4_wo_32
theorem w2_4_wc_56 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 27600 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_55 w2_4_wo_33
theorem w2_4_wc_57 : testOdd (walkStepPred 2 9 1 1982769525 3965468416) 28072 56143 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_56 w2_4_wo_34
theorem w2_4_ew_10 : walk 2 10 1 (1087+2) 1982769525 3965468416 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_57
theorem w2_4_wh1_9 : (Nat.ble ((10^21-1)/1087+1) 1982769525 || (walk 2 10 1 (1087+2)) 1982769525 3965468416) = true := or_right_true w2_4_ew_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_58_pl : PLift (powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 1 (1087+2)) 29 1982769525 3965468416 3644732 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_58 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 1 (1087+2)) 29 1982769525 3965468416 3644732 = true := w2_4_wh2_58_pl.down
theorem w2_4_wp1087_8 : powLoop 1087 ((10^21-1)/1087+1) (walk 2 10 1 (1087+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_9 w2_4_wh2_58
theorem w2_4_wo_7 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1 1087 = true := testOdd_one (or_right_true w2_4_wp1087_8)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_59_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 2 1089 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_59 : testOdd (walkStepPred 2 10 2 1824075 3644732) 2 1089 = true := w2_4_wo_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_64_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 43749 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_64 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 43749 = true := w2_4_wo_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_65_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 46149 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_65 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 46149 = true := w2_4_wo_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_66_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 48549 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_66 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 48549 = true := w2_4_wo_66_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_67_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 50949 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_67 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 50949 = true := w2_4_wo_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_68_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 53349 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_68 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 53349 = true := w2_4_wo_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_69_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 55749 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_69 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 55749 = true := w2_4_wo_69_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_70_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 58149 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_70 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 58149 = true := w2_4_wo_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_71_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 60549 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_71 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 60549 = true := w2_4_wo_71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_72_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 62949 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_72 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 62949 = true := w2_4_wo_72_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_73_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 65349 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_73 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 65349 = true := w2_4_wo_73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_74_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 67749 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_74 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 67749 = true := w2_4_wo_74_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_75_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 70149 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_75 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 70149 = true := w2_4_wo_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_76_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 72549 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_76 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 72549 = true := w2_4_wo_76_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_77_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 74949 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_77 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 74949 = true := w2_4_wo_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_78_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 77349 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_78 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 77349 = true := w2_4_wo_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_79_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 79749 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_79 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 79749 = true := w2_4_wo_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_80_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 82149 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_80 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 82149 = true := w2_4_wo_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_81_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 84549 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_81 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 1200 84549 = true := w2_4_wo_81_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_82_pl : PLift (testOdd (walkStepPred 2 9 1 1993713975 3987336808) 276 86949 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_82 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 276 86949 = true := w2_4_wo_82_pl.down
theorem w2_4_wc_83 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 2400 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_64 w2_4_wo_65
theorem w2_4_wc_84 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 3600 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_83 w2_4_wo_66
theorem w2_4_wc_85 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 4800 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_84 w2_4_wo_67
theorem w2_4_wc_86 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 6000 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_85 w2_4_wo_68
theorem w2_4_wc_87 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 7200 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_86 w2_4_wo_69
theorem w2_4_wc_88 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 8400 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_87 w2_4_wo_70
theorem w2_4_wc_89 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 9600 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_88 w2_4_wo_71
theorem w2_4_wc_90 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 10800 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_89 w2_4_wo_72
theorem w2_4_wc_91 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 12000 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_90 w2_4_wo_73
theorem w2_4_wc_92 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 13200 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_91 w2_4_wo_74
theorem w2_4_wc_93 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 14400 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_92 w2_4_wo_75
theorem w2_4_wc_94 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 15600 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_93 w2_4_wo_76
theorem w2_4_wc_95 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 16800 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_94 w2_4_wo_77
theorem w2_4_wc_96 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 18000 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_95 w2_4_wo_78
theorem w2_4_wc_97 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 19200 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_96 w2_4_wo_79
theorem w2_4_wc_98 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 20400 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_97 w2_4_wo_80
theorem w2_4_wc_99 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 21600 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_98 w2_4_wo_81
theorem w2_4_wc_100 : testOdd (walkStepPred 2 9 1 1993713975 3987336808) 21876 43749 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_99 w2_4_wo_82
theorem w2_4_ew_63 : walk 2 10 1 (1093+2) 1993713975 3987336808 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_100
theorem w2_4_wh1_62 : (Nat.ble ((10^21-1)/1093+1) 1993713975 || (walk 2 10 1 (1093+2)) 1993713975 3987336808) = true := or_right_true w2_4_ew_63
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_101_pl : PLift (powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 1 (1093+2)) 29 1993713975 3987336808 3644732 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_101 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 1 (1093+2)) 29 1993713975 3987336808 3644732 = true := w2_4_wh2_101_pl.down
theorem w2_4_wp1093_61 : powLoop 1093 ((10^21-1)/1093+1) (walk 2 10 1 (1093+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_62 w2_4_wh2_101
theorem w2_4_wo_60 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1 1093 = true := testOdd_one (or_right_true w2_4_wp1093_61)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_102_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 11 1095 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_102 : testOdd (walkStepPred 2 10 2 1824075 3644732) 11 1095 = true := w2_4_wo_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_107_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 23531 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_107 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 23531 = true := w2_4_wo_107_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_108_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 25931 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_108 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 25931 = true := w2_4_wo_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_109_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 28331 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_109 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 28331 = true := w2_4_wo_109_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_110_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 30731 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_110 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 30731 = true := w2_4_wo_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_111_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 33131 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_111 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 33131 = true := w2_4_wo_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_112_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 35531 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_112 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 35531 = true := w2_4_wo_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_113_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 37931 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_113 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 37931 = true := w2_4_wo_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_114_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 40331 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_114 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 40331 = true := w2_4_wo_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_115_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 42731 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_115 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 1200 42731 = true := w2_4_wo_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_116_pl : PLift (testOdd (walkStepPred 2 9 1 2037491775 4074810376) 967 45131 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_116 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 967 45131 = true := w2_4_wo_116_pl.down
theorem w2_4_wc_117 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 2400 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_107 w2_4_wo_108
theorem w2_4_wc_118 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 3600 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_117 w2_4_wo_109
theorem w2_4_wc_119 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 4800 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_118 w2_4_wo_110
theorem w2_4_wc_120 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 6000 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_119 w2_4_wo_111
theorem w2_4_wc_121 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 7200 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_120 w2_4_wo_112
theorem w2_4_wc_122 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 8400 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_121 w2_4_wo_113
theorem w2_4_wc_123 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 9600 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_122 w2_4_wo_114
theorem w2_4_wc_124 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 10800 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_123 w2_4_wo_115
theorem w2_4_wc_125 : testOdd (walkStepPred 2 9 1 2037491775 4074810376) 11767 23531 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_124 w2_4_wo_116
theorem w2_4_ew_106 : walk 2 10 1 (1117+2) 2037491775 4074810376 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_125
theorem w2_4_wh1_105 : (Nat.ble ((10^21-1)/1117+1) 2037491775 || (walk 2 10 1 (1117+2)) 2037491775 4074810376) = true := or_right_true w2_4_ew_106
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_126_pl : PLift (powLoop 1117 ((10^21-1)/1117+1) (walk 2 10 1 (1117+2)) 29 2037491775 4074810376 3644732 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_126 : powLoop 1117 ((10^21-1)/1117+1) (walk 2 10 1 (1117+2)) 29 2037491775 4074810376 3644732 = true := w2_4_wh2_126_pl.down
theorem w2_4_wp1117_104 : powLoop 1117 ((10^21-1)/1117+1) (walk 2 10 1 (1117+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_105 w2_4_wh2_126
theorem w2_4_wo_103 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1 1117 = true := testOdd_one (or_right_true w2_4_wp1117_104)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_127_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 2 1119 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_127 : testOdd (walkStepPred 2 10 2 1824075 3644732) 2 1119 = true := w2_4_wo_127_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_132_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 21153 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_132 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 21153 = true := w2_4_wo_132_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_133_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 23553 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_133 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 23553 = true := w2_4_wo_133_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_134_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 25953 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_134 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 25953 = true := w2_4_wo_134_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_135_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 28353 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_135 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 28353 = true := w2_4_wo_135_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_136_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 30753 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_136 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 30753 = true := w2_4_wo_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_137_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 33153 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_137 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 33153 = true := w2_4_wo_137_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_138_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 35553 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_138 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 35553 = true := w2_4_wo_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_139_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 37953 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_139 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 1200 37953 = true := w2_4_wo_139_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_140_pl : PLift (testOdd (walkStepPred 2 9 1 2048436225 4096678768) 977 40353 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_140 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 977 40353 = true := w2_4_wo_140_pl.down
theorem w2_4_wc_141 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 2400 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_132 w2_4_wo_133
theorem w2_4_wc_142 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 3600 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_141 w2_4_wo_134
theorem w2_4_wc_143 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 4800 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_142 w2_4_wo_135
theorem w2_4_wc_144 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 6000 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_143 w2_4_wo_136
theorem w2_4_wc_145 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 7200 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_144 w2_4_wo_137
theorem w2_4_wc_146 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 8400 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_145 w2_4_wo_138
theorem w2_4_wc_147 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 9600 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_146 w2_4_wo_139
theorem w2_4_wc_148 : testOdd (walkStepPred 2 9 1 2048436225 4096678768) 10577 21153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_147 w2_4_wo_140
theorem w2_4_ew_131 : walk 2 10 1 (1123+2) 2048436225 4096678768 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_148
theorem w2_4_wh1_130 : (Nat.ble ((10^21-1)/1123+1) 2048436225 || (walk 2 10 1 (1123+2)) 2048436225 4096678768) = true := or_right_true w2_4_ew_131
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_149_pl : PLift (powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 1 (1123+2)) 29 2048436225 4096678768 3644732 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_149 : powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 1 (1123+2)) 29 2048436225 4096678768 3644732 = true := w2_4_wh2_149_pl.down
theorem w2_4_wp1123_129 : powLoop 1123 ((10^21-1)/1123+1) (walk 2 10 1 (1123+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_130 w2_4_wh2_149
theorem w2_4_wo_128 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1 1123 = true := testOdd_one (or_right_true w2_4_wp1123_129)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_150_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 23 1125 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_150 : testOdd (walkStepPred 2 10 2 1824075 3644732) 23 1125 = true := w2_4_wo_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_151_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1171 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_151 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1171 = true := w2_4_wo_151_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_152_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 18 1201 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_152 : testOdd (walkStepPred 2 10 2 1824075 3644732) 18 1201 = true := w2_4_wo_152_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_153_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 33 1237 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_153 : testOdd (walkStepPred 2 10 2 1824075 3644732) 33 1237 = true := w2_4_wo_153_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_154_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1303 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_154 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1303 = true := w2_4_wo_154_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_155_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 48 1327 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_155 : testOdd (walkStepPred 2 10 2 1824075 3644732) 48 1327 = true := w2_4_wo_155_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_156_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1423 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_156 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1423 = true := w2_4_wo_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_157_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1453 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_157 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1453 = true := w2_4_wo_157_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_158_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 30 1483 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_158 : testOdd (walkStepPred 2 10 2 1824075 3644732) 30 1483 = true := w2_4_wo_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_159_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1543 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_159 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1543 = true := w2_4_wo_159_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_160_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1567 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_160 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1567 = true := w2_4_wo_160_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_161_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1597 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_161 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1597 = true := w2_4_wo_161_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_162_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 18 1621 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_162 : testOdd (walkStepPred 2 10 2 1824075 3644732) 18 1621 = true := w2_4_wo_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_163_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 3 1657 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_163 : testOdd (walkStepPred 2 10 2 1824075 3644732) 3 1657 = true := w2_4_wo_163_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_164_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 30 1663 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_164 : testOdd (walkStepPred 2 10 2 1824075 3644732) 30 1663 = true := w2_4_wo_164_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_165_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1723 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_165 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1723 = true := w2_4_wo_165_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_166_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 3 1747 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_166 : testOdd (walkStepPred 2 10 2 1824075 3644732) 3 1747 = true := w2_4_wo_166_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_167_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1753 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_167 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1753 = true := w2_4_wo_167_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_168_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 3 1777 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_168 : testOdd (walkStepPred 2 10 2 1824075 3644732) 3 1777 = true := w2_4_wo_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_169_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 9 1783 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_169 : testOdd (walkStepPred 2 10 2 1824075 3644732) 9 1783 = true := w2_4_wo_169_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_170_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1801 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_170 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 1801 = true := w2_4_wo_170_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_171_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 18 1831 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_171 : testOdd (walkStepPred 2 10 2 1824075 3644732) 18 1831 = true := w2_4_wo_171_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_172_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 33 1867 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_172 : testOdd (walkStepPred 2 10 2 1824075 3644732) 33 1867 = true := w2_4_wo_172_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_173_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 27 1933 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_173 : testOdd (walkStepPred 2 10 2 1824075 3644732) 27 1933 = true := w2_4_wo_173_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_174_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1987 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_174 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 1987 = true := w2_4_wo_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_175_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 21 2011 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_175 : testOdd (walkStepPred 2 10 2 1824075 3644732) 21 2011 = true := w2_4_wo_175_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_176_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2053 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_176 : testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2053 = true := w2_4_wo_176_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_177_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 12 2113 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_177 : testOdd (walkStepPred 2 10 2 1824075 3644732) 12 2113 = true := w2_4_wo_177_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_178_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 33 2137 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_178 : testOdd (walkStepPred 2 10 2 1824075 3644732) 33 2137 = true := w2_4_wo_178_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_179_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 39 2203 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_179 : testOdd (walkStepPred 2 10 2 1824075 3644732) 39 2203 = true := w2_4_wo_179_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_180_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 2281 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_180 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 2281 = true := w2_4_wo_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_181_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 18 2311 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_181 : testOdd (walkStepPred 2 10 2 1824075 3644732) 18 2311 = true := w2_4_wo_181_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_182_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 15 2347 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_182 : testOdd (walkStepPred 2 10 2 1824075 3644732) 15 2347 = true := w2_4_wo_182_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_183_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2377 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_183 : testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2377 = true := w2_4_wo_183_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_184_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 18 2437 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_184 : testOdd (walkStepPred 2 10 2 1824075 3644732) 18 2437 = true := w2_4_wo_184_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_185_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 24 2473 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_185 : testOdd (walkStepPred 2 10 2 1824075 3644732) 24 2473 = true := w2_4_wo_185_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_186_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 63 2521 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_186 : testOdd (walkStepPred 2 10 2 1824075 3644732) 63 2521 = true := w2_4_wo_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_187_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2647 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_187 : testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2647 = true := w2_4_wo_187_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_188_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2707 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_188 : testOdd (walkStepPred 2 10 2 1824075 3644732) 30 2707 = true := w2_4_wo_188_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_189_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 18 2767 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_189 : testOdd (walkStepPred 2 10 2 1824075 3644732) 18 2767 = true := w2_4_wo_189_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_190_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 27 2803 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_190 : testOdd (walkStepPred 2 10 2 1824075 3644732) 27 2803 = true := w2_4_wo_190_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_191_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 57 2857 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_191 : testOdd (walkStepPred 2 10 2 1824075 3644732) 57 2857 = true := w2_4_wo_191_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_192_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 48 2971 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_192 : testOdd (walkStepPred 2 10 2 1824075 3644732) 48 2971 = true := w2_4_wo_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_193_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 75 3067 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_193 : testOdd (walkStepPred 2 10 2 1824075 3644732) 75 3067 = true := w2_4_wo_193_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_194_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 48 3217 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_194 : testOdd (walkStepPred 2 10 2 1824075 3644732) 48 3217 = true := w2_4_wo_194_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_195_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 72 3313 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_195 : testOdd (walkStepPred 2 10 2 1824075 3644732) 72 3313 = true := w2_4_wo_195_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_196_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 87 3457 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_196 : testOdd (walkStepPred 2 10 2 1824075 3644732) 87 3457 = true := w2_4_wo_196_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_197_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 123 3631 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_197 : testOdd (walkStepPred 2 10 2 1824075 3644732) 123 3631 = true := w2_4_wo_197_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_198_pl : PLift (testOdd (walkStepPred 2 10 2 1824075 3644732) 198 3877 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_198 : testOdd (walkStepPred 2 10 2 1824075 3644732) 198 3877 = true := w2_4_wo_198_pl.down
theorem w2_4_wc_199 : testOdd (walkStepPred 2 10 2 1824075 3644732) 11 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_6 w2_4_wo_7
theorem w2_4_wc_200 : testOdd (walkStepPred 2 10 2 1824075 3644732) 13 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_199 w2_4_wo_59
theorem w2_4_wc_201 : testOdd (walkStepPred 2 10 2 1824075 3644732) 14 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_200 w2_4_wo_60
theorem w2_4_wc_202 : testOdd (walkStepPred 2 10 2 1824075 3644732) 25 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_201 w2_4_wo_102
theorem w2_4_wc_203 : testOdd (walkStepPred 2 10 2 1824075 3644732) 26 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_202 w2_4_wo_103
theorem w2_4_wc_204 : testOdd (walkStepPred 2 10 2 1824075 3644732) 28 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_203 w2_4_wo_127
theorem w2_4_wc_205 : testOdd (walkStepPred 2 10 2 1824075 3644732) 29 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_204 w2_4_wo_128
theorem w2_4_wc_206 : testOdd (walkStepPred 2 10 2 1824075 3644732) 52 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_205 w2_4_wo_150
theorem w2_4_wc_207 : testOdd (walkStepPred 2 10 2 1824075 3644732) 67 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_206 w2_4_wo_151
theorem w2_4_wc_208 : testOdd (walkStepPred 2 10 2 1824075 3644732) 85 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_207 w2_4_wo_152
theorem w2_4_wc_209 : testOdd (walkStepPred 2 10 2 1824075 3644732) 118 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_208 w2_4_wo_153
theorem w2_4_wc_210 : testOdd (walkStepPred 2 10 2 1824075 3644732) 130 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_209 w2_4_wo_154
theorem w2_4_wc_211 : testOdd (walkStepPred 2 10 2 1824075 3644732) 178 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_210 w2_4_wo_155
theorem w2_4_wc_212 : testOdd (walkStepPred 2 10 2 1824075 3644732) 193 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_211 w2_4_wo_156
theorem w2_4_wc_213 : testOdd (walkStepPred 2 10 2 1824075 3644732) 208 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_212 w2_4_wo_157
theorem w2_4_wc_214 : testOdd (walkStepPred 2 10 2 1824075 3644732) 238 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_213 w2_4_wo_158
theorem w2_4_wc_215 : testOdd (walkStepPred 2 10 2 1824075 3644732) 250 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_214 w2_4_wo_159
theorem w2_4_wc_216 : testOdd (walkStepPred 2 10 2 1824075 3644732) 265 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_215 w2_4_wo_160
theorem w2_4_wc_217 : testOdd (walkStepPred 2 10 2 1824075 3644732) 277 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_216 w2_4_wo_161
theorem w2_4_wc_218 : testOdd (walkStepPred 2 10 2 1824075 3644732) 295 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_217 w2_4_wo_162
theorem w2_4_wc_219 : testOdd (walkStepPred 2 10 2 1824075 3644732) 298 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_218 w2_4_wo_163
theorem w2_4_wc_220 : testOdd (walkStepPred 2 10 2 1824075 3644732) 328 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_219 w2_4_wo_164
theorem w2_4_wc_221 : testOdd (walkStepPred 2 10 2 1824075 3644732) 340 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_220 w2_4_wo_165
theorem w2_4_wc_222 : testOdd (walkStepPred 2 10 2 1824075 3644732) 343 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_221 w2_4_wo_166
theorem w2_4_wc_223 : testOdd (walkStepPred 2 10 2 1824075 3644732) 355 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_222 w2_4_wo_167
theorem w2_4_wc_224 : testOdd (walkStepPred 2 10 2 1824075 3644732) 358 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_223 w2_4_wo_168
theorem w2_4_wc_225 : testOdd (walkStepPred 2 10 2 1824075 3644732) 367 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_224 w2_4_wo_169
theorem w2_4_wc_226 : testOdd (walkStepPred 2 10 2 1824075 3644732) 382 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_225 w2_4_wo_170
theorem w2_4_wc_227 : testOdd (walkStepPred 2 10 2 1824075 3644732) 400 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_226 w2_4_wo_171
theorem w2_4_wc_228 : testOdd (walkStepPred 2 10 2 1824075 3644732) 433 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_227 w2_4_wo_172
theorem w2_4_wc_229 : testOdd (walkStepPred 2 10 2 1824075 3644732) 460 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_228 w2_4_wo_173
theorem w2_4_wc_230 : testOdd (walkStepPred 2 10 2 1824075 3644732) 472 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_229 w2_4_wo_174
theorem w2_4_wc_231 : testOdd (walkStepPred 2 10 2 1824075 3644732) 493 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_230 w2_4_wo_175
theorem w2_4_wc_232 : testOdd (walkStepPred 2 10 2 1824075 3644732) 523 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_231 w2_4_wo_176
theorem w2_4_wc_233 : testOdd (walkStepPred 2 10 2 1824075 3644732) 535 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_232 w2_4_wo_177
theorem w2_4_wc_234 : testOdd (walkStepPred 2 10 2 1824075 3644732) 568 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_233 w2_4_wo_178
theorem w2_4_wc_235 : testOdd (walkStepPred 2 10 2 1824075 3644732) 607 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_234 w2_4_wo_179
theorem w2_4_wc_236 : testOdd (walkStepPred 2 10 2 1824075 3644732) 622 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_235 w2_4_wo_180
theorem w2_4_wc_237 : testOdd (walkStepPred 2 10 2 1824075 3644732) 640 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_236 w2_4_wo_181
theorem w2_4_wc_238 : testOdd (walkStepPred 2 10 2 1824075 3644732) 655 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_237 w2_4_wo_182
theorem w2_4_wc_239 : testOdd (walkStepPred 2 10 2 1824075 3644732) 685 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_238 w2_4_wo_183
theorem w2_4_wc_240 : testOdd (walkStepPred 2 10 2 1824075 3644732) 703 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_239 w2_4_wo_184
theorem w2_4_wc_241 : testOdd (walkStepPred 2 10 2 1824075 3644732) 727 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_240 w2_4_wo_185
theorem w2_4_wc_242 : testOdd (walkStepPred 2 10 2 1824075 3644732) 790 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_241 w2_4_wo_186
theorem w2_4_wc_243 : testOdd (walkStepPred 2 10 2 1824075 3644732) 820 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_242 w2_4_wo_187
theorem w2_4_wc_244 : testOdd (walkStepPred 2 10 2 1824075 3644732) 850 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_243 w2_4_wo_188
theorem w2_4_wc_245 : testOdd (walkStepPred 2 10 2 1824075 3644732) 868 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_244 w2_4_wo_189
theorem w2_4_wc_246 : testOdd (walkStepPred 2 10 2 1824075 3644732) 895 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_245 w2_4_wo_190
theorem w2_4_wc_247 : testOdd (walkStepPred 2 10 2 1824075 3644732) 952 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_246 w2_4_wo_191
theorem w2_4_wc_248 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1000 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_247 w2_4_wo_192
theorem w2_4_wc_249 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1075 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_248 w2_4_wo_193
theorem w2_4_wc_250 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1123 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_249 w2_4_wo_194
theorem w2_4_wc_251 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1195 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_250 w2_4_wo_195
theorem w2_4_wc_252 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1282 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_251 w2_4_wo_196
theorem w2_4_wc_253 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1405 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_252 w2_4_wo_197
theorem w2_4_wc_254 : testOdd (walkStepPred 2 10 2 1824075 3644732) 1603 1067 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_253 w2_4_wo_198
theorem w2_4_ew_5 : walk 2 11 2 (67+2) 1824075 3644732 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_254
theorem w2_4_wh1_4 : (Nat.ble ((10^21-1)/67+1) 1824075 || (walk 2 11 2 (67+2)) 1824075 3644732) = true := or_right_true w2_4_ew_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_255_pl : PLift (powLoop 67 ((10^21-1)/67+1) (walk 2 11 2 (67+2)) 29 1824075 3644732 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_255 : powLoop 67 ((10^21-1)/67+1) (walk 2 11 2 (67+2)) 29 1824075 3644732 53599 = true := w2_4_wh2_255_pl.down
theorem w2_4_wp67_3 : powLoop 67 ((10^21-1)/67+1) (walk 2 11 2 (67+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_4 w2_4_wh2_255
theorem w2_4_wo_2 : testOdd (walkStepPred 2 11 3 27225 53599) 1 67 = true := testOdd_one (or_right_true w2_4_wp67_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_256_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 2 69 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_256 : testOdd (walkStepPred 2 11 3 27225 53599) 2 69 = true := w2_4_wo_256_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_261_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 28 467 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_261 : testOdd (walkStepPred 2 10 2 1987425 3966326) 28 467 = true := w2_4_wo_261_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_262_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 9 523 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_262 : testOdd (walkStepPred 2 10 2 1987425 3966326) 9 523 = true := w2_4_wo_262_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_263_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 3 541 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_263 : testOdd (walkStepPred 2 10 2 1987425 3966326) 3 541 = true := w2_4_wo_263_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_264_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 15 547 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_264 : testOdd (walkStepPred 2 10 2 1987425 3966326) 15 547 = true := w2_4_wo_264_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_265_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 15 577 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_265 : testOdd (walkStepPred 2 10 2 1987425 3966326) 15 577 = true := w2_4_wo_265_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_266_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 12 607 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_266 : testOdd (walkStepPred 2 10 2 1987425 3966326) 12 607 = true := w2_4_wo_266_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_267_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 15 631 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_267 : testOdd (walkStepPred 2 10 2 1987425 3966326) 15 631 = true := w2_4_wo_267_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_268_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 15 661 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_268 : testOdd (walkStepPred 2 10 2 1987425 3966326) 15 661 = true := w2_4_wo_268_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_269_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 30 691 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_269 : testOdd (walkStepPred 2 10 2 1987425 3966326) 30 691 = true := w2_4_wo_269_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_270_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 30 751 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_270 : testOdd (walkStepPred 2 10 2 1987425 3966326) 30 751 = true := w2_4_wo_270_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_271_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 33 811 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_271 : testOdd (walkStepPred 2 10 2 1987425 3966326) 33 811 = true := w2_4_wo_271_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_272_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 57 877 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_272 : testOdd (walkStepPred 2 10 2 1987425 3966326) 57 877 = true := w2_4_wo_272_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_273_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 51 991 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_273 : testOdd (walkStepPred 2 10 2 1987425 3966326) 51 991 = true := w2_4_wo_273_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_274_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 60 1093 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_274 : testOdd (walkStepPred 2 10 2 1987425 3966326) 60 1093 = true := w2_4_wo_274_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_275_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 120 1213 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_275 : testOdd (walkStepPred 2 10 2 1987425 3966326) 120 1213 = true := w2_4_wo_275_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_276_pl : PLift (testOdd (walkStepPred 2 10 2 1987425 3966326) 208 1453 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_276 : testOdd (walkStepPred 2 10 2 1987425 3966326) 208 1453 = true := w2_4_wo_276_pl.down
theorem w2_4_wc_277 : testOdd (walkStepPred 2 10 2 1987425 3966326) 37 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_261 w2_4_wo_262
theorem w2_4_wc_278 : testOdd (walkStepPred 2 10 2 1987425 3966326) 40 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_277 w2_4_wo_263
theorem w2_4_wc_279 : testOdd (walkStepPred 2 10 2 1987425 3966326) 55 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_278 w2_4_wo_264
theorem w2_4_wc_280 : testOdd (walkStepPred 2 10 2 1987425 3966326) 70 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_279 w2_4_wo_265
theorem w2_4_wc_281 : testOdd (walkStepPred 2 10 2 1987425 3966326) 82 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_280 w2_4_wo_266
theorem w2_4_wc_282 : testOdd (walkStepPred 2 10 2 1987425 3966326) 97 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_281 w2_4_wo_267
theorem w2_4_wc_283 : testOdd (walkStepPred 2 10 2 1987425 3966326) 112 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_282 w2_4_wo_268
theorem w2_4_wc_284 : testOdd (walkStepPred 2 10 2 1987425 3966326) 142 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_283 w2_4_wo_269
theorem w2_4_wc_285 : testOdd (walkStepPred 2 10 2 1987425 3966326) 172 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_284 w2_4_wo_270
theorem w2_4_wc_286 : testOdd (walkStepPred 2 10 2 1987425 3966326) 205 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_285 w2_4_wo_271
theorem w2_4_wc_287 : testOdd (walkStepPred 2 10 2 1987425 3966326) 262 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_286 w2_4_wo_272
theorem w2_4_wc_288 : testOdd (walkStepPred 2 10 2 1987425 3966326) 313 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_287 w2_4_wo_273
theorem w2_4_wc_289 : testOdd (walkStepPred 2 10 2 1987425 3966326) 373 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_288 w2_4_wo_274
theorem w2_4_wc_290 : testOdd (walkStepPred 2 10 2 1987425 3966326) 493 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_289 w2_4_wo_275
theorem w2_4_wc_291 : testOdd (walkStepPred 2 10 2 1987425 3966326) 701 467 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_290 w2_4_wo_276
theorem w2_4_ew_260 : walk 2 11 2 (73+2) 1987425 3966326 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_291
theorem w2_4_wh1_259 : (Nat.ble ((10^21-1)/73+1) 1987425 || (walk 2 11 2 (73+2)) 1987425 3966326) = true := or_right_true w2_4_ew_260
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_292_pl : PLift (powLoop 73 ((10^21-1)/73+1) (walk 2 11 2 (73+2)) 29 1987425 3966326 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_292 : powLoop 73 ((10^21-1)/73+1) (walk 2 11 2 (73+2)) 29 1987425 3966326 53599 = true := w2_4_wh2_292_pl.down
theorem w2_4_wp73_258 : powLoop 73 ((10^21-1)/73+1) (walk 2 11 2 (73+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_259 w2_4_wh2_292
theorem w2_4_wo_257 : testOdd (walkStepPred 2 11 3 27225 53599) 1 73 = true := testOdd_one (or_right_true w2_4_wp73_258)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_293_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 11 75 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_293 : testOdd (walkStepPred 2 11 3 27225 53599) 11 75 = true := w2_4_wo_293_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_298_pl : PLift (testOdd (walkStepPred 2 10 2 2640825 5252702) 50 183 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_298 : testOdd (walkStepPred 2 10 2 2640825 5252702) 50 183 = true := w2_4_wo_298_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_299_pl : PLift (testOdd (walkStepPred 2 10 2 2640825 5252702) 42 283 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_299 : testOdd (walkStepPred 2 10 2 2640825 5252702) 42 283 = true := w2_4_wo_299_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_300_pl : PLift (testOdd (walkStepPred 2 10 2 2640825 5252702) 62 367 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_300 : testOdd (walkStepPred 2 10 2 2640825 5252702) 62 367 = true := w2_4_wo_300_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_301_pl : PLift (testOdd (walkStepPred 2 10 2 2640825 5252702) 100 491 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_301 : testOdd (walkStepPred 2 10 2 2640825 5252702) 100 491 = true := w2_4_wo_301_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_302_pl : PLift (testOdd (walkStepPred 2 10 2 2640825 5252702) 112 691 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_302 : testOdd (walkStepPred 2 10 2 2640825 5252702) 112 691 = true := w2_4_wo_302_pl.down
theorem w2_4_wc_303 : testOdd (walkStepPred 2 10 2 2640825 5252702) 92 183 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_298 w2_4_wo_299
theorem w2_4_wc_304 : testOdd (walkStepPred 2 10 2 2640825 5252702) 154 183 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_303 w2_4_wo_300
theorem w2_4_wc_305 : testOdd (walkStepPred 2 10 2 2640825 5252702) 254 183 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_304 w2_4_wo_301
theorem w2_4_wc_306 : testOdd (walkStepPred 2 10 2 2640825 5252702) 366 183 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_305 w2_4_wo_302
theorem w2_4_ew_297 : walk 2 11 2 (97+2) 2640825 5252702 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_306
theorem w2_4_wh1_296 : (Nat.ble ((10^21-1)/97+1) 2640825 || (walk 2 11 2 (97+2)) 2640825 5252702) = true := or_right_true w2_4_ew_297
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_307_pl : PLift (powLoop 97 ((10^21-1)/97+1) (walk 2 11 2 (97+2)) 29 2640825 5252702 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_307 : powLoop 97 ((10^21-1)/97+1) (walk 2 11 2 (97+2)) 29 2640825 5252702 53599 = true := w2_4_wh2_307_pl.down
theorem w2_4_wp97_295 : powLoop 97 ((10^21-1)/97+1) (walk 2 11 2 (97+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_296 w2_4_wh2_307
theorem w2_4_wo_294 : testOdd (walkStepPred 2 11 3 27225 53599) 1 97 = true := testOdd_one (or_right_true w2_4_wp97_295)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_308_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 2 99 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_308 : testOdd (walkStepPred 2 11 3 27225 53599) 2 99 = true := w2_4_wo_308_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_313_pl : PLift (testOdd (walkStepPred 2 10 2 2804175 5574296) 29 165 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_313 : testOdd (walkStepPred 2 10 2 2804175 5574296) 29 165 = true := w2_4_wo_313_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_314_pl : PLift (testOdd (walkStepPred 2 10 2 2804175 5574296) 54 223 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_314 : testOdd (walkStepPred 2 10 2 2804175 5574296) 54 223 = true := w2_4_wo_314_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_315_pl : PLift (testOdd (walkStepPred 2 10 2 2804175 5574296) 63 331 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_315 : testOdd (walkStepPred 2 10 2 2804175 5574296) 63 331 = true := w2_4_wo_315_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_316_pl : PLift (testOdd (walkStepPred 2 10 2 2804175 5574296) 102 457 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_316 : testOdd (walkStepPred 2 10 2 2804175 5574296) 102 457 = true := w2_4_wo_316_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_317_pl : PLift (testOdd (walkStepPred 2 10 2 2804175 5574296) 82 661 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_317 : testOdd (walkStepPred 2 10 2 2804175 5574296) 82 661 = true := w2_4_wo_317_pl.down
theorem w2_4_wc_318 : testOdd (walkStepPred 2 10 2 2804175 5574296) 83 165 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_313 w2_4_wo_314
theorem w2_4_wc_319 : testOdd (walkStepPred 2 10 2 2804175 5574296) 146 165 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_318 w2_4_wo_315
theorem w2_4_wc_320 : testOdd (walkStepPred 2 10 2 2804175 5574296) 248 165 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_319 w2_4_wo_316
theorem w2_4_wc_321 : testOdd (walkStepPred 2 10 2 2804175 5574296) 330 165 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_320 w2_4_wo_317
theorem w2_4_ew_312 : walk 2 11 2 (103+2) 2804175 5574296 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_321
theorem w2_4_wh1_311 : (Nat.ble ((10^21-1)/103+1) 2804175 || (walk 2 11 2 (103+2)) 2804175 5574296) = true := or_right_true w2_4_ew_312
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_322_pl : PLift (powLoop 103 ((10^21-1)/103+1) (walk 2 11 2 (103+2)) 29 2804175 5574296 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_322 : powLoop 103 ((10^21-1)/103+1) (walk 2 11 2 (103+2)) 29 2804175 5574296 53599 = true := w2_4_wh2_322_pl.down
theorem w2_4_wp103_310 : powLoop 103 ((10^21-1)/103+1) (walk 2 11 2 (103+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_311 w2_4_wh2_322
theorem w2_4_wo_309 : testOdd (walkStepPred 2 11 3 27225 53599) 1 103 = true := testOdd_one (or_right_true w2_4_wp103_310)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_323_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 11 105 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_323 : testOdd (walkStepPred 2 11 3 27225 53599) 11 105 = true := w2_4_wo_323_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_328_pl : PLift (testOdd (walkStepPred 2 10 2 3457575 6860672) 32 129 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_328 : testOdd (walkStepPred 2 10 2 3457575 6860672) 32 129 = true := w2_4_wo_328_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_329_pl : PLift (testOdd (walkStepPred 2 10 2 3457575 6860672) 45 193 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_329 : testOdd (walkStepPred 2 10 2 3457575 6860672) 45 193 = true := w2_4_wo_329_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_330_pl : PLift (testOdd (walkStepPred 2 10 2 3457575 6860672) 120 283 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_330 : testOdd (walkStepPred 2 10 2 3457575 6860672) 120 283 = true := w2_4_wo_330_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_331_pl : PLift (testOdd (walkStepPred 2 10 2 3457575 6860672) 56 523 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_331 : testOdd (walkStepPred 2 10 2 3457575 6860672) 56 523 = true := w2_4_wo_331_pl.down
theorem w2_4_wc_332 : testOdd (walkStepPred 2 10 2 3457575 6860672) 77 129 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_328 w2_4_wo_329
theorem w2_4_wc_333 : testOdd (walkStepPred 2 10 2 3457575 6860672) 197 129 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_332 w2_4_wo_330
theorem w2_4_wc_334 : testOdd (walkStepPred 2 10 2 3457575 6860672) 253 129 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_333 w2_4_wo_331
theorem w2_4_ew_327 : walk 2 11 2 (127+2) 3457575 6860672 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_334
theorem w2_4_wh1_326 : (Nat.ble ((10^21-1)/127+1) 3457575 || (walk 2 11 2 (127+2)) 3457575 6860672) = true := or_right_true w2_4_ew_327
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_335_pl : PLift (powLoop 127 ((10^21-1)/127+1) (walk 2 11 2 (127+2)) 29 3457575 6860672 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_335 : powLoop 127 ((10^21-1)/127+1) (walk 2 11 2 (127+2)) 29 3457575 6860672 53599 = true := w2_4_wh2_335_pl.down
theorem w2_4_wp127_325 : powLoop 127 ((10^21-1)/127+1) (walk 2 11 2 (127+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_326 w2_4_wh2_335
theorem w2_4_wo_324 : testOdd (walkStepPred 2 11 3 27225 53599) 1 127 = true := testOdd_one (or_right_true w2_4_wp127_325)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_336_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 11 129 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_336 : testOdd (walkStepPred 2 11 3 27225 53599) 11 129 = true := w2_4_wo_336_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_341_pl : PLift (testOdd (walkStepPred 2 10 2 4110975 8147048) 35 153 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_341 : testOdd (walkStepPred 2 10 2 4110975 8147048) 35 153 = true := w2_4_wo_341_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_342_pl : PLift (testOdd (walkStepPred 2 10 2 4110975 8147048) 142 223 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_342 : testOdd (walkStepPred 2 10 2 4110975 8147048) 142 223 = true := w2_4_wo_342_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_343_pl : PLift (testOdd (walkStepPred 2 10 2 4110975 8147048) 22 507 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_343 : testOdd (walkStepPred 2 10 2 4110975 8147048) 22 507 = true := w2_4_wo_343_pl.down
theorem w2_4_wc_344 : testOdd (walkStepPred 2 10 2 4110975 8147048) 177 153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_341 w2_4_wo_342
theorem w2_4_wc_345 : testOdd (walkStepPred 2 10 2 4110975 8147048) 199 153 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_344 w2_4_wo_343
theorem w2_4_ew_340 : walk 2 11 2 (151+2) 4110975 8147048 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_345
theorem w2_4_wh1_339 : (Nat.ble ((10^21-1)/151+1) 4110975 || (walk 2 11 2 (151+2)) 4110975 8147048) = true := or_right_true w2_4_ew_340
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_346_pl : PLift (powLoop 151 ((10^21-1)/151+1) (walk 2 11 2 (151+2)) 29 4110975 8147048 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_346 : powLoop 151 ((10^21-1)/151+1) (walk 2 11 2 (151+2)) 29 4110975 8147048 53599 = true := w2_4_wh2_346_pl.down
theorem w2_4_wp151_338 : powLoop 151 ((10^21-1)/151+1) (walk 2 11 2 (151+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_339 w2_4_wh2_346
theorem w2_4_wo_337 : testOdd (walkStepPred 2 11 3 27225 53599) 1 151 = true := testOdd_one (or_right_true w2_4_wp151_338)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_347_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 2 153 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_347 : testOdd (walkStepPred 2 11 3 27225 53599) 2 153 = true := w2_4_wo_347_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_352_pl : PLift (testOdd (walkStepPred 2 10 2 4274325 8468642) 59 159 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_352 : testOdd (walkStepPred 2 10 2 4274325 8468642) 59 159 = true := w2_4_wo_352_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_353_pl : PLift (testOdd (walkStepPred 2 10 2 4274325 8468642) 129 277 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_353 : testOdd (walkStepPred 2 10 2 4274325 8468642) 129 277 = true := w2_4_wo_353_pl.down
theorem w2_4_wc_354 : testOdd (walkStepPred 2 10 2 4274325 8468642) 188 159 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_352 w2_4_wo_353
theorem w2_4_ew_351 : walk 2 11 2 (157+2) 4274325 8468642 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_354
theorem w2_4_wh1_350 : (Nat.ble ((10^21-1)/157+1) 4274325 || (walk 2 11 2 (157+2)) 4274325 8468642) = true := or_right_true w2_4_ew_351
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_355_pl : PLift (powLoop 157 ((10^21-1)/157+1) (walk 2 11 2 (157+2)) 29 4274325 8468642 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_355 : powLoop 157 ((10^21-1)/157+1) (walk 2 11 2 (157+2)) 29 4274325 8468642 53599 = true := w2_4_wh2_355_pl.down
theorem w2_4_wp157_349 : powLoop 157 ((10^21-1)/157+1) (walk 2 11 2 (157+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_350 w2_4_wh2_355
theorem w2_4_wo_348 : testOdd (walkStepPred 2 11 3 27225 53599) 1 157 = true := testOdd_one (or_right_true w2_4_wp157_349)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_356_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 2 159 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_356 : testOdd (walkStepPred 2 11 3 27225 53599) 2 159 = true := w2_4_wo_356_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_361_pl : PLift (testOdd (walkStepPred 2 10 2 4437675 8790236) 83 165 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_361 : testOdd (walkStepPred 2 10 2 4437675 8790236) 83 165 = true := w2_4_wo_361_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_362_pl : PLift (testOdd (walkStepPred 2 10 2 4437675 8790236) 97 331 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_362 : testOdd (walkStepPred 2 10 2 4437675 8790236) 97 331 = true := w2_4_wo_362_pl.down
theorem w2_4_wc_363 : testOdd (walkStepPred 2 10 2 4437675 8790236) 180 165 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_361 w2_4_wo_362
theorem w2_4_ew_360 : walk 2 11 2 (163+2) 4437675 8790236 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_363
theorem w2_4_wh1_359 : (Nat.ble ((10^21-1)/163+1) 4437675 || (walk 2 11 2 (163+2)) 4437675 8790236) = true := or_right_true w2_4_ew_360
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wh2_364_pl : PLift (powLoop 163 ((10^21-1)/163+1) (walk 2 11 2 (163+2)) 29 4437675 8790236 53599 = true) := ⟨by decide +kernel⟩
theorem w2_4_wh2_364 : powLoop 163 ((10^21-1)/163+1) (walk 2 11 2 (163+2)) 29 4437675 8790236 53599 = true := w2_4_wh2_364_pl.down
theorem w2_4_wp163_358 : powLoop 163 ((10^21-1)/163+1) (walk 2 11 2 (163+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w2_4_wh1_359 w2_4_wh2_364
theorem w2_4_wo_357 : testOdd (walkStepPred 2 11 3 27225 53599) 1 163 = true := testOdd_one (or_right_true w2_4_wp163_358)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_365_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 8 165 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_365 : testOdd (walkStepPred 2 11 3 27225 53599) 8 165 = true := w2_4_wo_365_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_366_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 6 181 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_366 : testOdd (walkStepPred 2 11 3 27225 53599) 6 181 = true := w2_4_wo_366_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_367_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 9 193 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_367 : testOdd (walkStepPred 2 11 3 27225 53599) 9 193 = true := w2_4_wo_367_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_368_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 20 211 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_368 : testOdd (walkStepPred 2 11 3 27225 53599) 20 211 = true := w2_4_wo_368_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_4_wo_369_pl : PLift (testOdd (walkStepPred 2 11 3 27225 53599) 67 251 = true) := ⟨by decide +kernel⟩
theorem w2_4_wo_369 : testOdd (walkStepPred 2 11 3 27225 53599) 67 251 = true := w2_4_wo_369_pl.down
theorem w2_4_wc_370 : testOdd (walkStepPred 2 11 3 27225 53599) 3 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wo_1 w2_4_wo_2
theorem w2_4_wc_371 : testOdd (walkStepPred 2 11 3 27225 53599) 5 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_370 w2_4_wo_256
theorem w2_4_wc_372 : testOdd (walkStepPred 2 11 3 27225 53599) 6 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_371 w2_4_wo_257
theorem w2_4_wc_373 : testOdd (walkStepPred 2 11 3 27225 53599) 17 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_372 w2_4_wo_293
theorem w2_4_wc_374 : testOdd (walkStepPred 2 11 3 27225 53599) 18 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_373 w2_4_wo_294
theorem w2_4_wc_375 : testOdd (walkStepPred 2 11 3 27225 53599) 20 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_374 w2_4_wo_308
theorem w2_4_wc_376 : testOdd (walkStepPred 2 11 3 27225 53599) 21 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_375 w2_4_wo_309
theorem w2_4_wc_377 : testOdd (walkStepPred 2 11 3 27225 53599) 32 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_376 w2_4_wo_323
theorem w2_4_wc_378 : testOdd (walkStepPred 2 11 3 27225 53599) 33 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_377 w2_4_wo_324
theorem w2_4_wc_379 : testOdd (walkStepPred 2 11 3 27225 53599) 44 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_378 w2_4_wo_336
theorem w2_4_wc_380 : testOdd (walkStepPred 2 11 3 27225 53599) 45 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_379 w2_4_wo_337
theorem w2_4_wc_381 : testOdd (walkStepPred 2 11 3 27225 53599) 47 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_380 w2_4_wo_347
theorem w2_4_wc_382 : testOdd (walkStepPred 2 11 3 27225 53599) 48 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_381 w2_4_wo_348
theorem w2_4_wc_383 : testOdd (walkStepPred 2 11 3 27225 53599) 50 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_382 w2_4_wo_356
theorem w2_4_wc_384 : testOdd (walkStepPred 2 11 3 27225 53599) 51 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_383 w2_4_wo_357
theorem w2_4_wc_385 : testOdd (walkStepPred 2 11 3 27225 53599) 59 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_384 w2_4_wo_365
theorem w2_4_wc_386 : testOdd (walkStepPred 2 11 3 27225 53599) 65 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_385 w2_4_wo_366
theorem w2_4_wc_387 : testOdd (walkStepPred 2 11 3 27225 53599) 74 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_386 w2_4_wo_367
theorem w2_4_wc_388 : testOdd (walkStepPred 2 11 3 27225 53599) 94 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_387 w2_4_wo_368
theorem w2_4_wc_389 : testOdd (walkStepPred 2 11 3 27225 53599) 161 63 = true := testOdd_split_eq (by decide) (by decide) w2_4_wc_388 w2_4_wo_369
theorem ce_ee_4 : walk 2 12 3 13 27225 53599 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_4_wc_389
theorem ce_eh1_3 : (Nat.ble 1000000000000000000000 27225 || (walk 2 12 3 13) 27225 53599) = true := or_right_true ce_ee_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_5_pl : PLift (powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 9 3294225 6490315 403 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_5 : powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 9 3294225 6490315 403 = true := ce_eh2_5_pl.down
theorem ce_ee_2 : powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 10 27225 53599 403 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_3 ce_eh2_5
theorem ce_eh1_1 : (Nat.ble 8264462809917355372 225 || scanWalk2_11 225 403) = true := or_right_true ce_ee_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh1_7_pl : PLift ((Nat.ble 8264462809917355372 5625 || scanWalk2_11 5625 10153) = true) := ⟨by decide +kernel⟩
theorem ce_eh1_7 : (Nat.ble 8264462809917355372 5625 || scanWalk2_11 5625 10153) = true := ce_eh1_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_12_wo_1_pl : PLift (testOdd (walkStepPred 2 11 3 17015625 33769099) 47 129 = true) := ⟨by decide +kernel⟩
theorem w2_12_wo_1 : testOdd (walkStepPred 2 11 3 17015625 33769099) 47 129 = true := w2_12_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_12_wo_2_pl : PLift (testOdd (walkStepPred 2 11 3 17015625 33769099) 105 223 = true) := ⟨by decide +kernel⟩
theorem w2_12_wo_2 : testOdd (walkStepPred 2 11 3 17015625 33769099) 105 223 = true := w2_12_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w2_12_wo_3_pl : PLift (testOdd (walkStepPred 2 11 3 17015625 33769099) 109 433 = true) := ⟨by decide +kernel⟩
theorem w2_12_wo_3 : testOdd (walkStepPred 2 11 3 17015625 33769099) 109 433 = true := w2_12_wo_3_pl.down
theorem w2_12_wc_4 : testOdd (walkStepPred 2 11 3 17015625 33769099) 152 129 = true := testOdd_split_eq (by decide) (by decide) w2_12_wo_1 w2_12_wo_2
theorem w2_12_wc_5 : testOdd (walkStepPred 2 11 3 17015625 33769099) 261 129 = true := testOdd_split_eq (by decide) (by decide) w2_12_wc_4 w2_12_wo_3
theorem ce_ee_12 : walk 2 12 3 13 17015625 33769099 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w2_12_wc_5
theorem ce_eh1_11 : (Nat.ble 1000000000000000000000 17015625 || (walk 2 12 3 13) 17015625 33769099) = true := or_right_true ce_ee_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_13_pl : PLift (powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 9 2058890625 4089107815 253903 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_13 : powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 9 2058890625 4089107815 253903 = true := ce_eh2_13_pl.down
theorem ce_ee_10 : powLoopEven 11 1000000000000000000000 (walk 2 12 3 13) 10 17015625 33769099 253903 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_11 ce_eh2_13
theorem ce_eh1_9 : (Nat.ble 8264462809917355372 140625 || scanWalk2_11 140625 253903) = true := or_right_true ce_ee_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_14_pl : PLift (powLoopEven 5 8264462809917355372 scanWalk2_11 12 3515625 6347653 13 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_14 : powLoopEven 5 8264462809917355372 scanWalk2_11 12 3515625 6347653 13 = true := ce_eh2_14_pl.down
theorem ce_eh2_8 : powLoopEven 5 8264462809917355372 scanWalk2_11 13 140625 253903 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_9 ce_eh2_14
theorem ce_eh2_6 : powLoopEven 5 8264462809917355372 scanWalk2_11 14 5625 10153 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_7 ce_eh2_8
theorem cert_walk_2 : powLoopEven 5 8264462809917355372 scanWalk2_11 15 225 403 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_1 ce_eh2_6

theorem two_dvd_divisorSum_of_lastSingle {xs : Coordinates} {b : ℕ}
    (hne : xs ≠ []) (fit : TailFits b xs) (rep : LastSingle xs) : 2 ∣ divisorSum xs := by
  induction xs generalizing b with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    obtain ⟨p, e⟩ := x
    cases rest with
    | nil =>
      simp only [LastSingle] at rep
      subst rep
      obtain ⟨kp, hkp⟩ := fit.2.2.2.1
      simp only [divisorSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, powerSum, Nat.zero_add, pow_one]
      exact ⟨kp + 1, by omega⟩
    | cons y ys =>
      have hsub := ih (List.cons_ne_nil _ _) fit.2.2.2.2.2 rep
      simp only [divisorSum, List.map_cons, List.prod_cons]
      exact dvd_mul_of_dvd_right hsub _

theorem three_dvd_powerSum_of_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    simp only [Nat.zero_add, powerSum, pow_one]
    omega
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, powerSum_succ_mul, powerSum_succ_mul]
    have h2 : p * (p * powerSum p (2 * k + 1) + 1) + 1 =
        powerSum p (2 * k + 1) * (p * p) + (p + 1) := by ring
    rw [h2]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (by omega)

theorem cofactor_facts_495 {n v5 v11 : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) (_hv5 : 1 ≤ v5) (_hv11 : 1 ≤ v11) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: (11, v11) :: xs) :
    n = 9 * 5^v5 * 11^v11 * number xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: (11, v11) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, v5) :: (11, v11) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 9 * 5^v5 * 11^v11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * (11 ^ v11 * number xs)) = 9 * 5 ^ v5 * 11 ^ v11 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 v5 * (powerSum 11 v11 * divisorSum xs)) =
      ∑ d ∈ (3^2 * (5^v5 * (11^v11 * number xs))).divisors, d at h
    have hn' : 3^2 * (5^v5 * (11^v11 * number xs)) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide] at h
    linarith [show 13 * (powerSum 5 v5 * (powerSum 11 v11 * divisorSum xs)) =
      13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs by ring]
  let M := number ((5, v5) :: (11, v11) :: xs)
  let S := divisorSum ((5, v5) :: (11, v11) :: xs)
  have hM_eq : M = 5^v5 * 11^v11 * number xs := by dsimp [M, number_cons]; ring
  have hS_eq : S = powerSum 5 v5 * powerSum 11 v11 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons]; ring
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, v5) :: (11, v11) :: xs)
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
  refine ⟨nEq, sigmaEq, ?_⟩
  rw [hsig_S, hM_n]; omega


set_option maxHeartbeats 1200000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (_h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (h11b : 11 ∣ b)
    (he5 : Even (b.factorization 5)) (he11 : Even (b.factorization 11))
    (hE2_nat : (∑ d ∈ (b * q).divisors, d) = 2 * (b * q) + 2)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q) (hgt4 : ¬ (b * q).primeFactors.card ≤ 4) : False := by

  let n := b * q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
  have q5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  have q11 : 11 < q := largest 11 (Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩)
  obtain ⟨xs, coords, five⟩ := primeCoordinates_three odd three_n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega), np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; omega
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
  have single : LastSingle xs := lastSingle_of_max sorted qmem xmax factorQ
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
  have hv5_fac : v5 = b.factorization 5 := by
    have hmem : (5, v5) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hn5 : v5 = n.factorization 5 := (mem_primeCoordinates.mp hmem).2
    rw [hn5]; dsimp only [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simp [q5.ne]
  have sorted1 : xs1.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted).2
  have tail1 : TailFits 7 xs1 := tail.2.2.2.2.2
  obtain _ | ⟨⟨p11, v11⟩, xs2⟩ := xs1
  · simp at len
  have hp11_eq : p11 = 11 := by
    have h11mem : (11, n.factorization 11) ∈ (p11, v11) :: xs2 := by
      have h : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h11b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact h
    rcases List.mem_cons.mp h11mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p11 < 11 := (List.pairwise_cons.mp sorted1).1 _ h
      have hpmem : (p11, v11) ∈ primeCoordinates n := by
        rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpr : p11.Prime := tail1.2.2.1
      have hpdvd : p11 ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      have hpb : p11 ∣ b := by
        rcases hpr.dvd_mul.mp hpdvd with h | h
        · exact h
        · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h; omega
      have h7 : 7 ≤ p11 := tail1.1
      obtain ⟨kp, hkp⟩ := tail1.2.2.2.1
      have : p11 ≠ 7 := fun h => hn7b (h ▸ hpb)
      have : p11 ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
      omega
  subst hp11_eq
  have hv11 : 1 ≤ v11 := tail1.2.2.2.2.1
  have hv11_fac : v11 = b.factorization 11 := by
    have hmem : (11, v11) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hn11 : v11 = n.factorization 11 := (mem_primeCoordinates.mp hmem).2
    rw [hn11]; dsimp only [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simp [q11.ne]
  have tail2 : TailFits 13 xs2 := tail1.2.2.2.2.2
  have len2 : 3 ≤ xs2.length := by simp only [List.length_cons] at len; omega
  have single2 : LastSingle xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons _ _ => exact single
  obtain ⟨ne, sig, half⟩ := cofactor_facts_495 bound odd abundant primitive hn3 hv5 hv11 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have h2_E : 2 ∣ ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) := by
    have h2_div : 2 ∣ divisorSum xs2 := two_dvd_divisorSum_of_lastSingle (by intro h; simp [h] at len2) tail2 single2
    have h2_sig : 2 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]; exact dvd_mul_of_dvd_right h2_div _
    exact Nat.dvd_sub h2_sig (dvd_mul_right 2 (b * q))
  have lu : xs2.length ≤ 12 := by
    by_contra! bad
    have h0 : 495 * pMin 13 13 ≤ b * q := by
      rw [ne]
      have h5p : 5 ≤ 5^v5 := Nat.le_self_pow (by omega) 5
      have h11p : 11 ≤ 11^v11 := Nat.le_self_pow (by omega) 11
      have hm_ge : 495 ≤ 9 * 5^v5 * 11^v11 := by
        have h1 : 45 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 h5p
        calc 495 = 45 * 11 := by decide
          _ ≤ 9 * 5^v5 * 11^v11 := Nat.mul_le_mul h1 h11p
      have hpm : pMin 13 13 ≤ number xs2 := (pMin_mono_length (by decide : 1 ≤ 13) (by omega)).trans (pMin_le tail2)
      exact Nat.mul_le_mul hm_ge hpm
    exact (by decide +kernel : ¬ 495 * pMin 13 13 < 10^21) (h0.trans_lt bound)
  have hprefix : Prefix 13 (9 * 5^v5 * 11^v11) (13 * powerSum 5 v5 * powerSum 11 v11) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h11 := h5.extend (j := v11) (by decide : 5 + 2 ≤ 11) (by decide)
    simpa only [one_mul, show (3 ^ 2 : ℕ) = 9 by decide, show powerSum 3 2 = 13 by decide] using h11
  have hmp : 0 < 9 * 5^v5 * 11^v11 := by positivity
  have hnlt_m : 9 * 5^v5 * 11^v11 * number xs2 < 10^21 := by rwa [← ne]
  have hab_m : 2 * (9 * 5^v5 * 11^v11 * number xs2) < 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum xs2 := by
    rwa [← ne, ← sig]
  have hprim_m : ∀ d ∈ (9 * 5^v5 * 11^v11 * number xs2).properDivisors, d.Deficient := by rwa [← ne]

  obtain ⟨a', ha'⟩ := hv5_fac ▸ he5
  obtain ⟨c', hc'⟩ := hv11_fac ▸ he11
  have hv5_2 : 2 ≤ v5 := by omega
  have hv11_2 : 2 ≤ v11 := by omega
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs2
  · simp at len2
  have hm_lt_cap21 : 9 * 5^v5 * 11^v11 < 1000000000000000000000 :=
    (Nat.le_mul_of_pos_right _ (tail_pos tail2)).trans_lt hnlt_m
  have hm5_lt : 9 * 5 ^ (2 * (1 + (a' - 1))) < 8264462809917355372 := by
    have h11p : 121 ≤ 11^v11 := by rw [show (121 : ℕ) = 11^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv11_2
    have h1 : 9 * 5^v5 * 121 ≤ 9 * 5^v5 * 11^v11 := Nat.mul_le_mul_left _ h11p
    have he5' : 2 * (1 + (a' - 1)) = v5 := by omega
    rw [he5']; omega
  have ha_lt15 : a' - 1 < 15 := by
    by_contra! bad
    have hge : 9 * 5^32 ≤ 9 * 5^(2 * (1 + (a' - 1))) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
    exact (by norm_num : ¬ 9 * 5^32 < 8264462809917355372) (hge.trans_lt hm5_lt)
  have hmid := powLoopEven_sound (p := 5) (cap := 8264462809917355372) (M := 9) (s₀ := 13) (e0 := 1) (r := a' - 1)
    (by decide) ha_lt15 hm5_lt (by decide) (by decide) cert_walk_2
  have he5' : 2 * (1 + (a' - 1)) = v5 := by omega
  rw [he5'] at hmid
  have hc_lt10 : c' - 1 < 10 := by
    by_contra! bad
    have hge : 9 * 11^22 ≤ 9 * 5^v5 * 11^v11 := by
      have h1 : 1 ≤ 5^v5 := Nat.one_le_pow v5 5 (by decide)
      have h2 : 11^22 ≤ 11^v11 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 9 ≤ 9 * 5^v5 := Nat.le_mul_of_pos_right 9 h1
      exact Nat.mul_le_mul h3 h2
    exact (by norm_num : ¬ 9 * 11^22 < 1000000000000000000000) (hge.trans_lt hm_lt_cap21)
  have he11' : 2 * (1 + (c' - 1)) = v11 := by omega
  have hw2 : walk 2 12 3 13 (9 * 5^v5 * 11^v11) (13 * powerSum 5 v5 * powerSum 11 v11) = true := by
    have hres := powLoopEven_sound (p := 11) (cap := 1000000000000000000000) (M := 9 * 5^v5) (s₀ := 13 * powerSum 5 v5) (e0 := 1) (r := c' - 1)
      (by decide) hc_lt10 (by rwa [he11']) (by ring) (by rw [show powerSum 11 (2 * 1) = 133 by decide]) hmid
    rwa [he11'] at hres
  have hs_gt2 : 2 < 13 * powerSum 5 v5 * powerSum 11 v11 := by
    have h5s : 1 ≤ powerSum 5 v5 := sPos (by decide) v5
    have h11s : 1 ≤ powerSum 11 v11 := sPos (by decide) v11
    nlinarith
  have heq : 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum ((t, e) :: ys) =
      2 * (9 * 5^v5 * 11^v11 * number ((t, e) :: ys)) + 2 := by rw [← sig, ← ne]; exact hE2_nat
  have hmin : 3 ≤ ys.length + 1 := by simp only [List.length_cons] at len2; omega
  have hlu : ys.length + 1 ≤ 12 := by simp only [List.length_cons] at lu; omega
  exact walk_sound hw2 hmin (by decide) hmp hs_gt2 (by decide) tail2 single2 hlu hlu hnlt_m heq

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro b q hv3 h5b hne5 h6 hn7b h11b he5 he11 hE2 hb hq _hq3 _hcop largest _n bound odd abundant primitive three_n h4 _E _P _R _G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  have hE2_nat : (∑ d ∈ (b * q).divisors, d) = 2 * (b * q) + 2 := by
    have hsig : (ArithmeticFunction.sigma 1 (b * q) : ℕ) = ∑ d ∈ (b * q).divisors, d := by
      simp [ArithmeticFunction.sigma_apply]
    rw [hsig] at hE2; omega
  exact False.elim (OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b h11b he5 he11 hE2_nat hb hq largest bound odd abundant primitive three_n hgt4)
