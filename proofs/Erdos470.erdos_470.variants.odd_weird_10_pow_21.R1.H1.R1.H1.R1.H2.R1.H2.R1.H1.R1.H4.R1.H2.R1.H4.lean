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


def boot27225 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 78000000000 m || Nat.ble (2*m) s) ||
    (Nat.ble 27225 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 78000000000 m s (boot27225 i (t+2)))

def bootStep27225 (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 78000000000 m s (boot27225 i (t+2))

theorem boot27225_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 27225 m && (Nat.ble (s+144) (2*m) || Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStep27225 i m s) count start = true) :
    boot27225 (i + 1) b m s = true := by
  have hr : testRange b (min (78000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 78000000000 m s (boot27225 i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold boot27225; rw [hpre, hr]; simp

def scanBoot27_11 (m s : ℕ) : Bool :=
  powLoopEven 11 78000000000 (boot27225 8 13) 10 (m * 121) (s * 133) s

def scanWalk22_11 (m s : ℕ) : Bool :=
  powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 10 (m * 121) (s * 133) s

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


def gaps495 : List ℕ := [2, 7, 22]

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

private theorem large_reserve_495 {p B : ℕ} (sc : Scaled32 gaps495 B)
    (hp : p.Prime) (pl : 13 ≤ p) (size : 6 * p ≤ B) (nd : ¬ p ∣ B) : Reserve32 gaps495 B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hn4 : 4 * p ≤ n := by omega
  have hz4 : 4 * p < z := by omega
  have hy0 : 4 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  by_cases hy2 : z / p - 2 ∈ gaps495
  · have hy3_ng : z / p - 3 ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hy2 ⊢; omega
    have hs_ng : z % p + 3 * p ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 3 * p) (by omega) hs_ng
    exact ⟨3, by omega, hy3_ng, T, hT, hnd T hT, eT⟩
  · have hs_ng : z % p + 2 * p ∉ gaps495 := by simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨T, hT, eT⟩ := cov (z % p + 2 * p) (by omega) hs_ng
    exact ⟨2, by omega, hy2, T, hT, hnd T hT, eT⟩

private def seed27225_pl : PLift (seedCheck32 gaps495 27225 22 79 26351 33 [1, 3, 5, 9, 11, 15, 25, 33] [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075] [5, 11]) := ⟨by decide +kernel⟩


theorem boot27225_bound {b m s i : ℕ} (ok : boot27225 i b m s = true) (df : s < 2 * m) (h : m < 78000000000) :
    27225 ≤ m ∧ (s + 144 ≤ 2 * m ∨ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [boot27225] at ok
  | succ i =>
    simp only [boot27225, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem boot27225_extend {b m s i t e : ℕ} (ok : boot27225 i b m s = true) (df : s < 2 * m)
    (h : m < 78000000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < 78000000000) :
    boot27225 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [boot27225] at ok
  | succ i =>
    simp only [boot27225, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 78000000000 / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

theorem width27225 {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m < 78000000000 → boot27225 i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : 27225 ≤ m ∧ 6 * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 27225 ≤ m := by
    by_cases h : m < 78000000000
    · exact (boot27225_bound (ok h) df h).1
    omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < 78000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 6 t1))
    nlinarith only [big, x, nlt]
  rcases (boot27225_bound (ok h) df h).2 with bound | hceil
  · have d : 144 ≤ 2 * m - s := by omega
    nlinarith only [slope', bad, Nat.mul_le_mul_right t d, Nat.mul_le_mul_left (2 * m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 6 * t ≤ 6 * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left 6 cup.le
    omega

theorem scale_tail_27225 {xs : Coordinates} {b m s i : ℕ}
    (sc : Scaled32 gaps495 m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : 78000000000 ≤ m * 9 ^ i) (ok : m < 78000000000 → boot27225 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps495 (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have tlow := bl.trans bt
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width27225 ok df fit len nlt ab
    have bank := large_reserve_495 sc tp tlow w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 78000000000 ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 78000000000 → boot27225 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact boot27225_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def b27_4_bo_1_pl : PLift (testOdd (bootStep27225 7 27225 53599) 35 13 = true) := ⟨by decide +kernel⟩
theorem b27_4_bo_1 : testOdd (bootStep27225 7 27225 53599) 35 13 = true := b27_4_bo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def b27_4_bo_2_pl : PLift (testOdd (bootStep27225 7 27225 53599) 40 83 = true) := ⟨by decide +kernel⟩
theorem b27_4_bo_2 : testOdd (bootStep27225 7 27225 53599) 40 83 = true := b27_4_bo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def b27_4_bo_3_pl : PLift (testOdd (bootStep27225 7 27225 53599) 111 163 = true) := ⟨by decide +kernel⟩
theorem b27_4_bo_3 : testOdd (bootStep27225 7 27225 53599) 111 163 = true := b27_4_bo_3_pl.down
theorem b27_4_bc_4 : testOdd (bootStep27225 7 27225 53599) 75 13 = true := testOdd_split_eq (by decide) (by decide) b27_4_bo_1 b27_4_bo_2
theorem b27_4_bc_5 : testOdd (bootStep27225 7 27225 53599) 186 13 = true := testOdd_split_eq (by decide) (by decide) b27_4_bc_4 b27_4_bo_3
theorem ce_ee_4 : boot27225 8 13 27225 53599 = true := boot27225_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) b27_4_bc_5
theorem ce_eh1_3 : (Nat.ble 78000000000 27225 || (boot27225 8 13) 27225 53599) = true := or_right_true ce_ee_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_5_pl : PLift (powLoopEven 11 78000000000 (boot27225 8 13) 9 3294225 6490315 403 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_5 : powLoopEven 11 78000000000 (boot27225 8 13) 9 3294225 6490315 403 = true := ce_eh2_5_pl.down
theorem ce_ee_2 : powLoopEven 11 78000000000 (boot27225 8 13) 10 27225 53599 403 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_3 ce_eh2_5
theorem ce_eh1_1 : (Nat.ble 644628100 225 || scanBoot27_11 225 403) = true := or_right_true ce_ee_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh1_9_pl : PLift ((Nat.ble 78000000000 680625 || (boot27225 8 13) 680625 1350349) = true) := ⟨by decide +kernel⟩
theorem ce_eh1_9 : (Nat.ble 78000000000 680625 || (boot27225 8 13) 680625 1350349) = true := ce_eh1_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_10_pl : PLift (powLoopEven 11 78000000000 (boot27225 8 13) 9 82355625 163514065 10153 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_10 : powLoopEven 11 78000000000 (boot27225 8 13) 9 82355625 163514065 10153 = true := ce_eh2_10_pl.down
theorem ce_ee_8 : powLoopEven 11 78000000000 (boot27225 8 13) 10 680625 1350349 10153 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_9 ce_eh2_10
theorem ce_eh1_7 : (Nat.ble 644628100 5625 || scanBoot27_11 5625 10153) = true := or_right_true ce_ee_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_11_pl : PLift (powLoopEven 5 644628100 scanBoot27_11 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_11 : powLoopEven 5 644628100 scanBoot27_11 13 140625 253903 13 = true := ce_eh2_11_pl.down
theorem ce_eh2_6 : powLoopEven 5 644628100 scanBoot27_11 14 5625 10153 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_7 ce_eh2_11
theorem cert_boot27225 : powLoopEven 5 644628100 scanBoot27_11 15 225 403 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_1 ce_eh2_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_1_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 2 63 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_1 : testOdd (walkStepPred 22 11 3 27225 53599) 2 63 = true := w22_15_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_6_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 10 1067 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_6 : testOdd (walkStepPred 22 10 2 1824075 3644732) 10 1067 = true := w22_15_wo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_11_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 56143 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_11 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 56143 = true := w22_15_wo_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_12_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 58543 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_12 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 58543 = true := w22_15_wo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_13_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 60943 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_13 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 60943 = true := w22_15_wo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_14_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 63343 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_14 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 63343 = true := w22_15_wo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_15_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 65743 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_15 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 65743 = true := w22_15_wo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_16_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 68143 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_16 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 68143 = true := w22_15_wo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_17_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 70543 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_17 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 70543 = true := w22_15_wo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_18_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 72943 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_18 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 72943 = true := w22_15_wo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_19_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 75343 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_19 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 75343 = true := w22_15_wo_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_20_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 77743 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_20 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 77743 = true := w22_15_wo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_21_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 80143 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_21 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 80143 = true := w22_15_wo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_22_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 82543 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_22 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 82543 = true := w22_15_wo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_23_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 84943 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_23 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 84943 = true := w22_15_wo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_24_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 87343 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_24 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 87343 = true := w22_15_wo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_25_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 89743 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_25 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 89743 = true := w22_15_wo_25_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_26_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 92143 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_26 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 92143 = true := w22_15_wo_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_27_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 94543 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_27 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 94543 = true := w22_15_wo_27_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_28_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 96943 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_28 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 96943 = true := w22_15_wo_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_29_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 99343 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_29 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 99343 = true := w22_15_wo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_30_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 101743 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_30 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 101743 = true := w22_15_wo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_31_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 104143 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_31 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 104143 = true := w22_15_wo_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_32_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 106543 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_32 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 106543 = true := w22_15_wo_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_33_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 108943 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_33 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 1200 108943 = true := w22_15_wo_33_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_34_pl : PLift (testOdd (walkStepPred 22 9 1 1982769525 3965468416) 472 111343 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_34 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 472 111343 = true := w22_15_wo_34_pl.down
theorem w22_15_wc_35 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 2400 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_11 w22_15_wo_12
theorem w22_15_wc_36 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 3600 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_35 w22_15_wo_13
theorem w22_15_wc_37 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 4800 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_36 w22_15_wo_14
theorem w22_15_wc_38 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 6000 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_37 w22_15_wo_15
theorem w22_15_wc_39 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 7200 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_38 w22_15_wo_16
theorem w22_15_wc_40 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 8400 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_39 w22_15_wo_17
theorem w22_15_wc_41 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 9600 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_40 w22_15_wo_18
theorem w22_15_wc_42 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 10800 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_41 w22_15_wo_19
theorem w22_15_wc_43 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 12000 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_42 w22_15_wo_20
theorem w22_15_wc_44 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 13200 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_43 w22_15_wo_21
theorem w22_15_wc_45 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 14400 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_44 w22_15_wo_22
theorem w22_15_wc_46 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 15600 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_45 w22_15_wo_23
theorem w22_15_wc_47 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 16800 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_46 w22_15_wo_24
theorem w22_15_wc_48 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 18000 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_47 w22_15_wo_25
theorem w22_15_wc_49 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 19200 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_48 w22_15_wo_26
theorem w22_15_wc_50 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 20400 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_49 w22_15_wo_27
theorem w22_15_wc_51 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 21600 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_50 w22_15_wo_28
theorem w22_15_wc_52 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 22800 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_51 w22_15_wo_29
theorem w22_15_wc_53 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 24000 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_52 w22_15_wo_30
theorem w22_15_wc_54 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 25200 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_53 w22_15_wo_31
theorem w22_15_wc_55 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 26400 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_54 w22_15_wo_32
theorem w22_15_wc_56 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 27600 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_55 w22_15_wo_33
theorem w22_15_wc_57 : testOdd (walkStepPred 22 9 1 1982769525 3965468416) 28072 56143 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_56 w22_15_wo_34
theorem w22_15_ew_10 : walk 22 10 1 (1087+2) 1982769525 3965468416 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_57
theorem w22_15_wh1_9 : (Nat.ble ((10^21-1)/1087+1) 1982769525 || (walk 22 10 1 (1087+2)) 1982769525 3965468416) = true := or_right_true w22_15_ew_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_58_pl : PLift (powLoop 1087 ((10^21-1)/1087+1) (walk 22 10 1 (1087+2)) 29 1982769525 3965468416 3644732 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_58 : powLoop 1087 ((10^21-1)/1087+1) (walk 22 10 1 (1087+2)) 29 1982769525 3965468416 3644732 = true := w22_15_wh2_58_pl.down
theorem w22_15_wp1087_8 : powLoop 1087 ((10^21-1)/1087+1) (walk 22 10 1 (1087+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_9 w22_15_wh2_58
theorem w22_15_wo_7 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1 1087 = true := testOdd_one (or_right_true w22_15_wp1087_8)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_59_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 2 1089 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_59 : testOdd (walkStepPred 22 10 2 1824075 3644732) 2 1089 = true := w22_15_wo_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_64_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 43749 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_64 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 43749 = true := w22_15_wo_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_65_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 46149 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_65 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 46149 = true := w22_15_wo_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_66_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 48549 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_66 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 48549 = true := w22_15_wo_66_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_67_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 50949 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_67 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 50949 = true := w22_15_wo_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_68_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 53349 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_68 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 53349 = true := w22_15_wo_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_69_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 55749 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_69 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 55749 = true := w22_15_wo_69_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_70_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 58149 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_70 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 58149 = true := w22_15_wo_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_71_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 60549 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_71 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 60549 = true := w22_15_wo_71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_72_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 62949 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_72 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 62949 = true := w22_15_wo_72_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_73_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 65349 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_73 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 65349 = true := w22_15_wo_73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_74_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 67749 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_74 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 67749 = true := w22_15_wo_74_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_75_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 70149 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_75 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 70149 = true := w22_15_wo_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_76_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 72549 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_76 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 72549 = true := w22_15_wo_76_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_77_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 74949 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_77 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 74949 = true := w22_15_wo_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_78_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 77349 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_78 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 77349 = true := w22_15_wo_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_79_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 79749 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_79 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 79749 = true := w22_15_wo_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_80_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 82149 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_80 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 82149 = true := w22_15_wo_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_81_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 84549 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_81 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 1200 84549 = true := w22_15_wo_81_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_82_pl : PLift (testOdd (walkStepPred 22 9 1 1993713975 3987336808) 276 86949 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_82 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 276 86949 = true := w22_15_wo_82_pl.down
theorem w22_15_wc_83 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 2400 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_64 w22_15_wo_65
theorem w22_15_wc_84 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 3600 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_83 w22_15_wo_66
theorem w22_15_wc_85 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 4800 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_84 w22_15_wo_67
theorem w22_15_wc_86 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 6000 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_85 w22_15_wo_68
theorem w22_15_wc_87 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 7200 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_86 w22_15_wo_69
theorem w22_15_wc_88 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 8400 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_87 w22_15_wo_70
theorem w22_15_wc_89 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 9600 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_88 w22_15_wo_71
theorem w22_15_wc_90 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 10800 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_89 w22_15_wo_72
theorem w22_15_wc_91 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 12000 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_90 w22_15_wo_73
theorem w22_15_wc_92 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 13200 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_91 w22_15_wo_74
theorem w22_15_wc_93 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 14400 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_92 w22_15_wo_75
theorem w22_15_wc_94 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 15600 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_93 w22_15_wo_76
theorem w22_15_wc_95 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 16800 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_94 w22_15_wo_77
theorem w22_15_wc_96 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 18000 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_95 w22_15_wo_78
theorem w22_15_wc_97 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 19200 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_96 w22_15_wo_79
theorem w22_15_wc_98 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 20400 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_97 w22_15_wo_80
theorem w22_15_wc_99 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 21600 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_98 w22_15_wo_81
theorem w22_15_wc_100 : testOdd (walkStepPred 22 9 1 1993713975 3987336808) 21876 43749 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_99 w22_15_wo_82
theorem w22_15_ew_63 : walk 22 10 1 (1093+2) 1993713975 3987336808 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_100
theorem w22_15_wh1_62 : (Nat.ble ((10^21-1)/1093+1) 1993713975 || (walk 22 10 1 (1093+2)) 1993713975 3987336808) = true := or_right_true w22_15_ew_63
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_101_pl : PLift (powLoop 1093 ((10^21-1)/1093+1) (walk 22 10 1 (1093+2)) 29 1993713975 3987336808 3644732 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_101 : powLoop 1093 ((10^21-1)/1093+1) (walk 22 10 1 (1093+2)) 29 1993713975 3987336808 3644732 = true := w22_15_wh2_101_pl.down
theorem w22_15_wp1093_61 : powLoop 1093 ((10^21-1)/1093+1) (walk 22 10 1 (1093+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_62 w22_15_wh2_101
theorem w22_15_wo_60 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1 1093 = true := testOdd_one (or_right_true w22_15_wp1093_61)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_102_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 11 1095 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_102 : testOdd (walkStepPred 22 10 2 1824075 3644732) 11 1095 = true := w22_15_wo_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_107_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 23531 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_107 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 23531 = true := w22_15_wo_107_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_108_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 25931 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_108 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 25931 = true := w22_15_wo_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_109_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 28331 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_109 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 28331 = true := w22_15_wo_109_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_110_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 30731 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_110 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 30731 = true := w22_15_wo_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_111_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 33131 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_111 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 33131 = true := w22_15_wo_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_112_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 35531 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_112 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 35531 = true := w22_15_wo_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_113_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 37931 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_113 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 37931 = true := w22_15_wo_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_114_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 40331 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_114 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 40331 = true := w22_15_wo_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_115_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 42731 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_115 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 1200 42731 = true := w22_15_wo_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_116_pl : PLift (testOdd (walkStepPred 22 9 1 2037491775 4074810376) 967 45131 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_116 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 967 45131 = true := w22_15_wo_116_pl.down
theorem w22_15_wc_117 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 2400 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_107 w22_15_wo_108
theorem w22_15_wc_118 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 3600 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_117 w22_15_wo_109
theorem w22_15_wc_119 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 4800 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_118 w22_15_wo_110
theorem w22_15_wc_120 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 6000 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_119 w22_15_wo_111
theorem w22_15_wc_121 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 7200 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_120 w22_15_wo_112
theorem w22_15_wc_122 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 8400 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_121 w22_15_wo_113
theorem w22_15_wc_123 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 9600 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_122 w22_15_wo_114
theorem w22_15_wc_124 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 10800 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_123 w22_15_wo_115
theorem w22_15_wc_125 : testOdd (walkStepPred 22 9 1 2037491775 4074810376) 11767 23531 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_124 w22_15_wo_116
theorem w22_15_ew_106 : walk 22 10 1 (1117+2) 2037491775 4074810376 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_125
theorem w22_15_wh1_105 : (Nat.ble ((10^21-1)/1117+1) 2037491775 || (walk 22 10 1 (1117+2)) 2037491775 4074810376) = true := or_right_true w22_15_ew_106
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_126_pl : PLift (powLoop 1117 ((10^21-1)/1117+1) (walk 22 10 1 (1117+2)) 29 2037491775 4074810376 3644732 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_126 : powLoop 1117 ((10^21-1)/1117+1) (walk 22 10 1 (1117+2)) 29 2037491775 4074810376 3644732 = true := w22_15_wh2_126_pl.down
theorem w22_15_wp1117_104 : powLoop 1117 ((10^21-1)/1117+1) (walk 22 10 1 (1117+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_105 w22_15_wh2_126
theorem w22_15_wo_103 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1 1117 = true := testOdd_one (or_right_true w22_15_wp1117_104)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_127_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 2 1119 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_127 : testOdd (walkStepPred 22 10 2 1824075 3644732) 2 1119 = true := w22_15_wo_127_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_132_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 21153 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_132 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 21153 = true := w22_15_wo_132_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_133_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 23553 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_133 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 23553 = true := w22_15_wo_133_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_134_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 25953 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_134 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 25953 = true := w22_15_wo_134_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_135_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 28353 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_135 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 28353 = true := w22_15_wo_135_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_136_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 30753 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_136 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 30753 = true := w22_15_wo_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_137_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 33153 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_137 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 33153 = true := w22_15_wo_137_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_138_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 35553 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_138 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 35553 = true := w22_15_wo_138_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_139_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 37953 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_139 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 1200 37953 = true := w22_15_wo_139_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_140_pl : PLift (testOdd (walkStepPred 22 9 1 2048436225 4096678768) 977 40353 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_140 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 977 40353 = true := w22_15_wo_140_pl.down
theorem w22_15_wc_141 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 2400 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_132 w22_15_wo_133
theorem w22_15_wc_142 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 3600 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_141 w22_15_wo_134
theorem w22_15_wc_143 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 4800 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_142 w22_15_wo_135
theorem w22_15_wc_144 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 6000 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_143 w22_15_wo_136
theorem w22_15_wc_145 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 7200 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_144 w22_15_wo_137
theorem w22_15_wc_146 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 8400 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_145 w22_15_wo_138
theorem w22_15_wc_147 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 9600 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_146 w22_15_wo_139
theorem w22_15_wc_148 : testOdd (walkStepPred 22 9 1 2048436225 4096678768) 10577 21153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_147 w22_15_wo_140
theorem w22_15_ew_131 : walk 22 10 1 (1123+2) 2048436225 4096678768 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_148
theorem w22_15_wh1_130 : (Nat.ble ((10^21-1)/1123+1) 2048436225 || (walk 22 10 1 (1123+2)) 2048436225 4096678768) = true := or_right_true w22_15_ew_131
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_149_pl : PLift (powLoop 1123 ((10^21-1)/1123+1) (walk 22 10 1 (1123+2)) 29 2048436225 4096678768 3644732 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_149 : powLoop 1123 ((10^21-1)/1123+1) (walk 22 10 1 (1123+2)) 29 2048436225 4096678768 3644732 = true := w22_15_wh2_149_pl.down
theorem w22_15_wp1123_129 : powLoop 1123 ((10^21-1)/1123+1) (walk 22 10 1 (1123+2)) 30 1824075 3644732 3644732 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_130 w22_15_wh2_149
theorem w22_15_wo_128 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1 1123 = true := testOdd_one (or_right_true w22_15_wp1123_129)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_150_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 23 1125 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_150 : testOdd (walkStepPred 22 10 2 1824075 3644732) 23 1125 = true := w22_15_wo_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_151_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1171 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_151 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1171 = true := w22_15_wo_151_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_152_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1201 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_152 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1201 = true := w22_15_wo_152_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_153_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 30 1231 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_153 : testOdd (walkStepPred 22 10 2 1824075 3644732) 30 1231 = true := w22_15_wo_153_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_154_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 6 1291 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_154 : testOdd (walkStepPred 22 10 2 1824075 3644732) 6 1291 = true := w22_15_wo_154_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_155_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1303 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_155 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1303 = true := w22_15_wo_155_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_156_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 48 1327 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_156 : testOdd (walkStepPred 22 10 2 1824075 3644732) 48 1327 = true := w22_15_wo_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_157_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1423 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_157 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1423 = true := w22_15_wo_157_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_158_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1453 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_158 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1453 = true := w22_15_wo_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_159_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 30 1483 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_159 : testOdd (walkStepPred 22 10 2 1824075 3644732) 30 1483 = true := w22_15_wo_159_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_160_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1543 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_160 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1543 = true := w22_15_wo_160_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_161_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1567 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_161 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1567 = true := w22_15_wo_161_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_162_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1597 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_162 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1597 = true := w22_15_wo_162_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_163_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1621 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_163 : testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1621 = true := w22_15_wo_163_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_164_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1627 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_164 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1627 = true := w22_15_wo_164_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_165_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1657 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_165 : testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1657 = true := w22_15_wo_165_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_166_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 30 1663 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_166 : testOdd (walkStepPred 22 10 2 1824075 3644732) 30 1663 = true := w22_15_wo_166_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_167_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1723 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_167 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1723 = true := w22_15_wo_167_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_168_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1747 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_168 : testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1747 = true := w22_15_wo_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_169_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1753 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_169 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1753 = true := w22_15_wo_169_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_170_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1777 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_170 : testOdd (walkStepPred 22 10 2 1824075 3644732) 3 1777 = true := w22_15_wo_170_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_171_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 9 1783 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_171 : testOdd (walkStepPred 22 10 2 1824075 3644732) 9 1783 = true := w22_15_wo_171_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_172_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1801 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_172 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 1801 = true := w22_15_wo_172_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_173_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 18 1831 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_173 : testOdd (walkStepPred 22 10 2 1824075 3644732) 18 1831 = true := w22_15_wo_173_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_174_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 33 1867 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_174 : testOdd (walkStepPred 22 10 2 1824075 3644732) 33 1867 = true := w22_15_wo_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_175_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 27 1933 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_175 : testOdd (walkStepPred 22 10 2 1824075 3644732) 27 1933 = true := w22_15_wo_175_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_176_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1987 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_176 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 1987 = true := w22_15_wo_176_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_177_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 21 2011 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_177 : testOdd (walkStepPred 22 10 2 1824075 3644732) 21 2011 = true := w22_15_wo_177_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_178_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 30 2053 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_178 : testOdd (walkStepPred 22 10 2 1824075 3644732) 30 2053 = true := w22_15_wo_178_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_179_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 2113 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_179 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 2113 = true := w22_15_wo_179_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_180_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 33 2137 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_180 : testOdd (walkStepPred 22 10 2 1824075 3644732) 33 2137 = true := w22_15_wo_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_181_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 24 2203 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_181 : testOdd (walkStepPred 22 10 2 1824075 3644732) 24 2203 = true := w22_15_wo_181_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_182_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2251 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_182 : testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2251 = true := w22_15_wo_182_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_183_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 12 2287 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_183 : testOdd (walkStepPred 22 10 2 1824075 3644732) 12 2287 = true := w22_15_wo_183_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_184_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2311 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_184 : testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2311 = true := w22_15_wo_184_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_185_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 15 2347 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_185 : testOdd (walkStepPred 22 10 2 1824075 3644732) 15 2347 = true := w22_15_wo_185_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_186_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 30 2377 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_186 : testOdd (walkStepPred 22 10 2 1824075 3644732) 30 2377 = true := w22_15_wo_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_187_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2437 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_187 : testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2437 = true := w22_15_wo_187_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_188_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 24 2473 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_188 : testOdd (walkStepPred 22 10 2 1824075 3644732) 24 2473 = true := w22_15_wo_188_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_189_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 36 2521 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_189 : testOdd (walkStepPred 22 10 2 1824075 3644732) 36 2521 = true := w22_15_wo_189_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_190_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 39 2593 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_190 : testOdd (walkStepPred 22 10 2 1824075 3644732) 39 2593 = true := w22_15_wo_190_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_191_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2671 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_191 : testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2671 = true := w22_15_wo_191_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_192_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 30 2707 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_192 : testOdd (walkStepPred 22 10 2 1824075 3644732) 30 2707 = true := w22_15_wo_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_193_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2767 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_193 : testOdd (walkStepPred 22 10 2 1824075 3644732) 18 2767 = true := w22_15_wo_193_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_194_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 27 2803 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_194 : testOdd (walkStepPred 22 10 2 1824075 3644732) 27 2803 = true := w22_15_wo_194_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_195_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 57 2857 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_195 : testOdd (walkStepPred 22 10 2 1824075 3644732) 57 2857 = true := w22_15_wo_195_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_196_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 48 2971 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_196 : testOdd (walkStepPred 22 10 2 1824075 3644732) 48 2971 = true := w22_15_wo_196_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_197_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 75 3067 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_197 : testOdd (walkStepPred 22 10 2 1824075 3644732) 75 3067 = true := w22_15_wo_197_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_198_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 48 3217 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_198 : testOdd (walkStepPred 22 10 2 1824075 3644732) 48 3217 = true := w22_15_wo_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_199_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 60 3313 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_199 : testOdd (walkStepPred 22 10 2 1824075 3644732) 60 3313 = true := w22_15_wo_199_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_200_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 69 3433 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_200 : testOdd (walkStepPred 22 10 2 1824075 3644732) 69 3433 = true := w22_15_wo_200_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_201_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 63 3571 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_201 : testOdd (walkStepPred 22 10 2 1824075 3644732) 63 3571 = true := w22_15_wo_201_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_202_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 177 3697 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_202 : testOdd (walkStepPred 22 10 2 1824075 3644732) 177 3697 = true := w22_15_wo_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_203_pl : PLift (testOdd (walkStepPred 22 10 2 1824075 3644732) 111 4051 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_203 : testOdd (walkStepPred 22 10 2 1824075 3644732) 111 4051 = true := w22_15_wo_203_pl.down
theorem w22_15_wc_204 : testOdd (walkStepPred 22 10 2 1824075 3644732) 11 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_6 w22_15_wo_7
theorem w22_15_wc_205 : testOdd (walkStepPred 22 10 2 1824075 3644732) 13 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_204 w22_15_wo_59
theorem w22_15_wc_206 : testOdd (walkStepPred 22 10 2 1824075 3644732) 14 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_205 w22_15_wo_60
theorem w22_15_wc_207 : testOdd (walkStepPred 22 10 2 1824075 3644732) 25 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_206 w22_15_wo_102
theorem w22_15_wc_208 : testOdd (walkStepPred 22 10 2 1824075 3644732) 26 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_207 w22_15_wo_103
theorem w22_15_wc_209 : testOdd (walkStepPred 22 10 2 1824075 3644732) 28 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_208 w22_15_wo_127
theorem w22_15_wc_210 : testOdd (walkStepPred 22 10 2 1824075 3644732) 29 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_209 w22_15_wo_128
theorem w22_15_wc_211 : testOdd (walkStepPred 22 10 2 1824075 3644732) 52 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_210 w22_15_wo_150
theorem w22_15_wc_212 : testOdd (walkStepPred 22 10 2 1824075 3644732) 67 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_211 w22_15_wo_151
theorem w22_15_wc_213 : testOdd (walkStepPred 22 10 2 1824075 3644732) 82 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_212 w22_15_wo_152
theorem w22_15_wc_214 : testOdd (walkStepPred 22 10 2 1824075 3644732) 112 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_213 w22_15_wo_153
theorem w22_15_wc_215 : testOdd (walkStepPred 22 10 2 1824075 3644732) 118 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_214 w22_15_wo_154
theorem w22_15_wc_216 : testOdd (walkStepPred 22 10 2 1824075 3644732) 130 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_215 w22_15_wo_155
theorem w22_15_wc_217 : testOdd (walkStepPred 22 10 2 1824075 3644732) 178 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_216 w22_15_wo_156
theorem w22_15_wc_218 : testOdd (walkStepPred 22 10 2 1824075 3644732) 193 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_217 w22_15_wo_157
theorem w22_15_wc_219 : testOdd (walkStepPred 22 10 2 1824075 3644732) 208 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_218 w22_15_wo_158
theorem w22_15_wc_220 : testOdd (walkStepPred 22 10 2 1824075 3644732) 238 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_219 w22_15_wo_159
theorem w22_15_wc_221 : testOdd (walkStepPred 22 10 2 1824075 3644732) 250 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_220 w22_15_wo_160
theorem w22_15_wc_222 : testOdd (walkStepPred 22 10 2 1824075 3644732) 265 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_221 w22_15_wo_161
theorem w22_15_wc_223 : testOdd (walkStepPred 22 10 2 1824075 3644732) 277 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_222 w22_15_wo_162
theorem w22_15_wc_224 : testOdd (walkStepPred 22 10 2 1824075 3644732) 280 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_223 w22_15_wo_163
theorem w22_15_wc_225 : testOdd (walkStepPred 22 10 2 1824075 3644732) 295 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_224 w22_15_wo_164
theorem w22_15_wc_226 : testOdd (walkStepPred 22 10 2 1824075 3644732) 298 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_225 w22_15_wo_165
theorem w22_15_wc_227 : testOdd (walkStepPred 22 10 2 1824075 3644732) 328 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_226 w22_15_wo_166
theorem w22_15_wc_228 : testOdd (walkStepPred 22 10 2 1824075 3644732) 340 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_227 w22_15_wo_167
theorem w22_15_wc_229 : testOdd (walkStepPred 22 10 2 1824075 3644732) 343 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_228 w22_15_wo_168
theorem w22_15_wc_230 : testOdd (walkStepPred 22 10 2 1824075 3644732) 355 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_229 w22_15_wo_169
theorem w22_15_wc_231 : testOdd (walkStepPred 22 10 2 1824075 3644732) 358 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_230 w22_15_wo_170
theorem w22_15_wc_232 : testOdd (walkStepPred 22 10 2 1824075 3644732) 367 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_231 w22_15_wo_171
theorem w22_15_wc_233 : testOdd (walkStepPred 22 10 2 1824075 3644732) 382 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_232 w22_15_wo_172
theorem w22_15_wc_234 : testOdd (walkStepPred 22 10 2 1824075 3644732) 400 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_233 w22_15_wo_173
theorem w22_15_wc_235 : testOdd (walkStepPred 22 10 2 1824075 3644732) 433 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_234 w22_15_wo_174
theorem w22_15_wc_236 : testOdd (walkStepPred 22 10 2 1824075 3644732) 460 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_235 w22_15_wo_175
theorem w22_15_wc_237 : testOdd (walkStepPred 22 10 2 1824075 3644732) 472 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_236 w22_15_wo_176
theorem w22_15_wc_238 : testOdd (walkStepPred 22 10 2 1824075 3644732) 493 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_237 w22_15_wo_177
theorem w22_15_wc_239 : testOdd (walkStepPred 22 10 2 1824075 3644732) 523 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_238 w22_15_wo_178
theorem w22_15_wc_240 : testOdd (walkStepPred 22 10 2 1824075 3644732) 535 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_239 w22_15_wo_179
theorem w22_15_wc_241 : testOdd (walkStepPred 22 10 2 1824075 3644732) 568 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_240 w22_15_wo_180
theorem w22_15_wc_242 : testOdd (walkStepPred 22 10 2 1824075 3644732) 592 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_241 w22_15_wo_181
theorem w22_15_wc_243 : testOdd (walkStepPred 22 10 2 1824075 3644732) 610 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_242 w22_15_wo_182
theorem w22_15_wc_244 : testOdd (walkStepPred 22 10 2 1824075 3644732) 622 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_243 w22_15_wo_183
theorem w22_15_wc_245 : testOdd (walkStepPred 22 10 2 1824075 3644732) 640 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_244 w22_15_wo_184
theorem w22_15_wc_246 : testOdd (walkStepPred 22 10 2 1824075 3644732) 655 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_245 w22_15_wo_185
theorem w22_15_wc_247 : testOdd (walkStepPred 22 10 2 1824075 3644732) 685 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_246 w22_15_wo_186
theorem w22_15_wc_248 : testOdd (walkStepPred 22 10 2 1824075 3644732) 703 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_247 w22_15_wo_187
theorem w22_15_wc_249 : testOdd (walkStepPred 22 10 2 1824075 3644732) 727 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_248 w22_15_wo_188
theorem w22_15_wc_250 : testOdd (walkStepPred 22 10 2 1824075 3644732) 763 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_249 w22_15_wo_189
theorem w22_15_wc_251 : testOdd (walkStepPred 22 10 2 1824075 3644732) 802 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_250 w22_15_wo_190
theorem w22_15_wc_252 : testOdd (walkStepPred 22 10 2 1824075 3644732) 820 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_251 w22_15_wo_191
theorem w22_15_wc_253 : testOdd (walkStepPred 22 10 2 1824075 3644732) 850 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_252 w22_15_wo_192
theorem w22_15_wc_254 : testOdd (walkStepPred 22 10 2 1824075 3644732) 868 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_253 w22_15_wo_193
theorem w22_15_wc_255 : testOdd (walkStepPred 22 10 2 1824075 3644732) 895 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_254 w22_15_wo_194
theorem w22_15_wc_256 : testOdd (walkStepPred 22 10 2 1824075 3644732) 952 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_255 w22_15_wo_195
theorem w22_15_wc_257 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1000 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_256 w22_15_wo_196
theorem w22_15_wc_258 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1075 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_257 w22_15_wo_197
theorem w22_15_wc_259 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1123 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_258 w22_15_wo_198
theorem w22_15_wc_260 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1183 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_259 w22_15_wo_199
theorem w22_15_wc_261 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1252 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_260 w22_15_wo_200
theorem w22_15_wc_262 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1315 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_261 w22_15_wo_201
theorem w22_15_wc_263 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1492 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_262 w22_15_wo_202
theorem w22_15_wc_264 : testOdd (walkStepPred 22 10 2 1824075 3644732) 1603 1067 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_263 w22_15_wo_203
theorem w22_15_ew_5 : walk 22 11 2 (67+2) 1824075 3644732 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_264
theorem w22_15_wh1_4 : (Nat.ble ((10^21-1)/67+1) 1824075 || (walk 22 11 2 (67+2)) 1824075 3644732) = true := or_right_true w22_15_ew_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_265_pl : PLift (powLoop 67 ((10^21-1)/67+1) (walk 22 11 2 (67+2)) 29 1824075 3644732 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_265 : powLoop 67 ((10^21-1)/67+1) (walk 22 11 2 (67+2)) 29 1824075 3644732 53599 = true := w22_15_wh2_265_pl.down
theorem w22_15_wp67_3 : powLoop 67 ((10^21-1)/67+1) (walk 22 11 2 (67+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_4 w22_15_wh2_265
theorem w22_15_wo_2 : testOdd (walkStepPred 22 11 3 27225 53599) 1 67 = true := testOdd_one (or_right_true w22_15_wp67_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_266_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 2 69 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_266 : testOdd (walkStepPred 22 11 3 27225 53599) 2 69 = true := w22_15_wo_266_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_271_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 28 467 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_271 : testOdd (walkStepPred 22 10 2 1987425 3966326) 28 467 = true := w22_15_wo_271_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_272_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 9 523 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_272 : testOdd (walkStepPred 22 10 2 1987425 3966326) 9 523 = true := w22_15_wo_272_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_273_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 3 541 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_273 : testOdd (walkStepPred 22 10 2 1987425 3966326) 3 541 = true := w22_15_wo_273_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_274_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 12 547 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_274 : testOdd (walkStepPred 22 10 2 1987425 3966326) 12 547 = true := w22_15_wo_274_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_275_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 3 571 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_275 : testOdd (walkStepPred 22 10 2 1987425 3966326) 3 571 = true := w22_15_wo_275_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_276_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 15 577 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_276 : testOdd (walkStepPred 22 10 2 1987425 3966326) 15 577 = true := w22_15_wo_276_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_277_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 3 607 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_277 : testOdd (walkStepPred 22 10 2 1987425 3966326) 3 607 = true := w22_15_wo_277_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_278_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 15 613 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_278 : testOdd (walkStepPred 22 10 2 1987425 3966326) 15 613 = true := w22_15_wo_278_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_279_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 15 643 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_279 : testOdd (walkStepPred 22 10 2 1987425 3966326) 15 643 = true := w22_15_wo_279_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_280_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 30 673 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_280 : testOdd (walkStepPred 22 10 2 1987425 3966326) 30 673 = true := w22_15_wo_280_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_281_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 27 733 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_281 : testOdd (walkStepPred 22 10 2 1987425 3966326) 27 733 = true := w22_15_wo_281_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_282_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 33 787 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_282 : testOdd (walkStepPred 22 10 2 1987425 3966326) 33 787 = true := w22_15_wo_282_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_283_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 42 853 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_283 : testOdd (walkStepPred 22 10 2 1987425 3966326) 42 853 = true := w22_15_wo_283_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_284_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 57 937 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_284 : testOdd (walkStepPred 22 10 2 1987425 3966326) 57 937 = true := w22_15_wo_284_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_285_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 36 1051 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_285 : testOdd (walkStepPred 22 10 2 1987425 3966326) 36 1051 = true := w22_15_wo_285_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_286_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 84 1123 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_286 : testOdd (walkStepPred 22 10 2 1987425 3966326) 84 1123 = true := w22_15_wo_286_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_287_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 96 1291 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_287 : testOdd (walkStepPred 22 10 2 1987425 3966326) 96 1291 = true := w22_15_wo_287_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_288_pl : PLift (testOdd (walkStepPred 22 10 2 1987425 3966326) 193 1483 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_288 : testOdd (walkStepPred 22 10 2 1987425 3966326) 193 1483 = true := w22_15_wo_288_pl.down
theorem w22_15_wc_289 : testOdd (walkStepPred 22 10 2 1987425 3966326) 37 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_271 w22_15_wo_272
theorem w22_15_wc_290 : testOdd (walkStepPred 22 10 2 1987425 3966326) 40 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_289 w22_15_wo_273
theorem w22_15_wc_291 : testOdd (walkStepPred 22 10 2 1987425 3966326) 52 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_290 w22_15_wo_274
theorem w22_15_wc_292 : testOdd (walkStepPred 22 10 2 1987425 3966326) 55 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_291 w22_15_wo_275
theorem w22_15_wc_293 : testOdd (walkStepPred 22 10 2 1987425 3966326) 70 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_292 w22_15_wo_276
theorem w22_15_wc_294 : testOdd (walkStepPred 22 10 2 1987425 3966326) 73 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_293 w22_15_wo_277
theorem w22_15_wc_295 : testOdd (walkStepPred 22 10 2 1987425 3966326) 88 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_294 w22_15_wo_278
theorem w22_15_wc_296 : testOdd (walkStepPred 22 10 2 1987425 3966326) 103 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_295 w22_15_wo_279
theorem w22_15_wc_297 : testOdd (walkStepPred 22 10 2 1987425 3966326) 133 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_296 w22_15_wo_280
theorem w22_15_wc_298 : testOdd (walkStepPred 22 10 2 1987425 3966326) 160 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_297 w22_15_wo_281
theorem w22_15_wc_299 : testOdd (walkStepPred 22 10 2 1987425 3966326) 193 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_298 w22_15_wo_282
theorem w22_15_wc_300 : testOdd (walkStepPred 22 10 2 1987425 3966326) 235 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_299 w22_15_wo_283
theorem w22_15_wc_301 : testOdd (walkStepPred 22 10 2 1987425 3966326) 292 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_300 w22_15_wo_284
theorem w22_15_wc_302 : testOdd (walkStepPred 22 10 2 1987425 3966326) 328 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_301 w22_15_wo_285
theorem w22_15_wc_303 : testOdd (walkStepPred 22 10 2 1987425 3966326) 412 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_302 w22_15_wo_286
theorem w22_15_wc_304 : testOdd (walkStepPred 22 10 2 1987425 3966326) 508 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_303 w22_15_wo_287
theorem w22_15_wc_305 : testOdd (walkStepPred 22 10 2 1987425 3966326) 701 467 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_304 w22_15_wo_288
theorem w22_15_ew_270 : walk 22 11 2 (73+2) 1987425 3966326 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_305
theorem w22_15_wh1_269 : (Nat.ble ((10^21-1)/73+1) 1987425 || (walk 22 11 2 (73+2)) 1987425 3966326) = true := or_right_true w22_15_ew_270
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_306_pl : PLift (powLoop 73 ((10^21-1)/73+1) (walk 22 11 2 (73+2)) 29 1987425 3966326 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_306 : powLoop 73 ((10^21-1)/73+1) (walk 22 11 2 (73+2)) 29 1987425 3966326 53599 = true := w22_15_wh2_306_pl.down
theorem w22_15_wp73_268 : powLoop 73 ((10^21-1)/73+1) (walk 22 11 2 (73+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_269 w22_15_wh2_306
theorem w22_15_wo_267 : testOdd (walkStepPred 22 11 3 27225 53599) 1 73 = true := testOdd_one (or_right_true w22_15_wp73_268)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_307_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 7 75 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_307 : testOdd (walkStepPred 22 11 3 27225 53599) 7 75 = true := w22_15_wo_307_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_308_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 4 89 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_308 : testOdd (walkStepPred 22 11 3 27225 53599) 4 89 = true := w22_15_wo_308_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_313_pl : PLift (testOdd (walkStepPred 22 10 2 2640825 5252702) 47 183 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_313 : testOdd (walkStepPred 22 10 2 2640825 5252702) 47 183 = true := w22_15_wo_313_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_314_pl : PLift (testOdd (walkStepPred 22 10 2 2640825 5252702) 40 277 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_314 : testOdd (walkStepPred 22 10 2 2640825 5252702) 40 277 = true := w22_15_wo_314_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_315_pl : PLift (testOdd (walkStepPred 22 10 2 2640825 5252702) 53 357 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_315 : testOdd (walkStepPred 22 10 2 2640825 5252702) 53 357 = true := w22_15_wo_315_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_316_pl : PLift (testOdd (walkStepPred 22 10 2 2640825 5252702) 75 463 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_316 : testOdd (walkStepPred 22 10 2 2640825 5252702) 75 463 = true := w22_15_wo_316_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_317_pl : PLift (testOdd (walkStepPred 22 10 2 2640825 5252702) 151 613 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_317 : testOdd (walkStepPred 22 10 2 2640825 5252702) 151 613 = true := w22_15_wo_317_pl.down
theorem w22_15_wc_318 : testOdd (walkStepPred 22 10 2 2640825 5252702) 87 183 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_313 w22_15_wo_314
theorem w22_15_wc_319 : testOdd (walkStepPred 22 10 2 2640825 5252702) 140 183 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_318 w22_15_wo_315
theorem w22_15_wc_320 : testOdd (walkStepPred 22 10 2 2640825 5252702) 215 183 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_319 w22_15_wo_316
theorem w22_15_wc_321 : testOdd (walkStepPred 22 10 2 2640825 5252702) 366 183 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_320 w22_15_wo_317
theorem w22_15_ew_312 : walk 22 11 2 (97+2) 2640825 5252702 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_321
theorem w22_15_wh1_311 : (Nat.ble ((10^21-1)/97+1) 2640825 || (walk 22 11 2 (97+2)) 2640825 5252702) = true := or_right_true w22_15_ew_312
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_322_pl : PLift (powLoop 97 ((10^21-1)/97+1) (walk 22 11 2 (97+2)) 29 2640825 5252702 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_322 : powLoop 97 ((10^21-1)/97+1) (walk 22 11 2 (97+2)) 29 2640825 5252702 53599 = true := w22_15_wh2_322_pl.down
theorem w22_15_wp97_310 : powLoop 97 ((10^21-1)/97+1) (walk 22 11 2 (97+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_311 w22_15_wh2_322
theorem w22_15_wo_309 : testOdd (walkStepPred 22 11 3 27225 53599) 1 97 = true := testOdd_one (or_right_true w22_15_wp97_310)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_323_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 2 99 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_323 : testOdd (walkStepPred 22 11 3 27225 53599) 2 99 = true := w22_15_wo_323_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_328_pl : PLift (testOdd (walkStepPred 22 10 2 2804175 5574296) 29 165 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_328 : testOdd (walkStepPred 22 10 2 2804175 5574296) 29 165 = true := w22_15_wo_328_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_333_pl : PLift (testOdd (walkStepPred 22 9 1 625331025 1248642304) 237 619 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_333 : testOdd (walkStepPred 22 9 1 625331025 1248642304) 237 619 = true := w22_15_wo_333_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_334_pl : PLift (testOdd (walkStepPred 22 9 1 625331025 1248642304) 384 1093 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_334 : testOdd (walkStepPred 22 9 1 625331025 1248642304) 384 1093 = true := w22_15_wo_334_pl.down
theorem w22_15_wc_335 : testOdd (walkStepPred 22 9 1 625331025 1248642304) 621 619 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_333 w22_15_wo_334
theorem w22_15_ew_332 : walk 22 10 1 (223+2) 625331025 1248642304 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_335
theorem w22_15_wh1_331 : (Nat.ble ((10^21-1)/223+1) 625331025 || (walk 22 10 1 (223+2)) 625331025 1248642304) = true := or_right_true w22_15_ew_332
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_336_pl : PLift (powLoop 223 ((10^21-1)/223+1) (walk 22 10 1 (223+2)) 29 625331025 1248642304 5574296 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_336 : powLoop 223 ((10^21-1)/223+1) (walk 22 10 1 (223+2)) 29 625331025 1248642304 5574296 = true := w22_15_wh2_336_pl.down
theorem w22_15_wp223_330 : powLoop 223 ((10^21-1)/223+1) (walk 22 10 1 (223+2)) 30 2804175 5574296 5574296 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_331 w22_15_wh2_336
theorem w22_15_wo_329 : testOdd (walkStepPred 22 10 2 2804175 5574296) 1 223 = true := testOdd_one (or_right_true w22_15_wp223_330)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_337_pl : PLift (testOdd (walkStepPred 22 10 2 2804175 5574296) 56 225 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_337 : testOdd (walkStepPred 22 10 2 2804175 5574296) 56 225 = true := w22_15_wo_337_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_338_pl : PLift (testOdd (walkStepPred 22 10 2 2804175 5574296) 60 337 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_338 : testOdd (walkStepPred 22 10 2 2804175 5574296) 60 337 = true := w22_15_wo_338_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_339_pl : PLift (testOdd (walkStepPred 22 10 2 2804175 5574296) 93 457 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_339 : testOdd (walkStepPred 22 10 2 2804175 5574296) 93 457 = true := w22_15_wo_339_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_340_pl : PLift (testOdd (walkStepPred 22 10 2 2804175 5574296) 91 643 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_340 : testOdd (walkStepPred 22 10 2 2804175 5574296) 91 643 = true := w22_15_wo_340_pl.down
theorem w22_15_wc_341 : testOdd (walkStepPred 22 10 2 2804175 5574296) 30 165 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_328 w22_15_wo_329
theorem w22_15_wc_342 : testOdd (walkStepPred 22 10 2 2804175 5574296) 86 165 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_341 w22_15_wo_337
theorem w22_15_wc_343 : testOdd (walkStepPred 22 10 2 2804175 5574296) 146 165 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_342 w22_15_wo_338
theorem w22_15_wc_344 : testOdd (walkStepPred 22 10 2 2804175 5574296) 239 165 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_343 w22_15_wo_339
theorem w22_15_wc_345 : testOdd (walkStepPred 22 10 2 2804175 5574296) 330 165 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_344 w22_15_wo_340
theorem w22_15_ew_327 : walk 22 11 2 (103+2) 2804175 5574296 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_345
theorem w22_15_wh1_326 : (Nat.ble ((10^21-1)/103+1) 2804175 || (walk 22 11 2 (103+2)) 2804175 5574296) = true := or_right_true w22_15_ew_327
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_346_pl : PLift (powLoop 103 ((10^21-1)/103+1) (walk 22 11 2 (103+2)) 29 2804175 5574296 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_346 : powLoop 103 ((10^21-1)/103+1) (walk 22 11 2 (103+2)) 29 2804175 5574296 53599 = true := w22_15_wh2_346_pl.down
theorem w22_15_wp103_325 : powLoop 103 ((10^21-1)/103+1) (walk 22 11 2 (103+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_326 w22_15_wh2_346
theorem w22_15_wo_324 : testOdd (walkStepPred 22 11 3 27225 53599) 1 103 = true := testOdd_one (or_right_true w22_15_wp103_325)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_347_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 11 105 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_347 : testOdd (walkStepPred 22 11 3 27225 53599) 11 105 = true := w22_15_wo_347_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_352_pl : PLift (testOdd (walkStepPred 22 10 2 3457575 6860672) 32 129 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_352 : testOdd (walkStepPred 22 10 2 3457575 6860672) 32 129 = true := w22_15_wo_352_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_353_pl : PLift (testOdd (walkStepPred 22 10 2 3457575 6860672) 45 193 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_353 : testOdd (walkStepPred 22 10 2 3457575 6860672) 45 193 = true := w22_15_wo_353_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_354_pl : PLift (testOdd (walkStepPred 22 10 2 3457575 6860672) 75 283 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_354 : testOdd (walkStepPred 22 10 2 3457575 6860672) 75 283 = true := w22_15_wo_354_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_355_pl : PLift (testOdd (walkStepPred 22 10 2 3457575 6860672) 101 433 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_355 : testOdd (walkStepPred 22 10 2 3457575 6860672) 101 433 = true := w22_15_wo_355_pl.down
theorem w22_15_wc_356 : testOdd (walkStepPred 22 10 2 3457575 6860672) 77 129 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_352 w22_15_wo_353
theorem w22_15_wc_357 : testOdd (walkStepPred 22 10 2 3457575 6860672) 152 129 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_356 w22_15_wo_354
theorem w22_15_wc_358 : testOdd (walkStepPred 22 10 2 3457575 6860672) 253 129 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_357 w22_15_wo_355
theorem w22_15_ew_351 : walk 22 11 2 (127+2) 3457575 6860672 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_358
theorem w22_15_wh1_350 : (Nat.ble ((10^21-1)/127+1) 3457575 || (walk 22 11 2 (127+2)) 3457575 6860672) = true := or_right_true w22_15_ew_351
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_359_pl : PLift (powLoop 127 ((10^21-1)/127+1) (walk 22 11 2 (127+2)) 29 3457575 6860672 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_359 : powLoop 127 ((10^21-1)/127+1) (walk 22 11 2 (127+2)) 29 3457575 6860672 53599 = true := w22_15_wh2_359_pl.down
theorem w22_15_wp127_349 : powLoop 127 ((10^21-1)/127+1) (walk 22 11 2 (127+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_350 w22_15_wh2_359
theorem w22_15_wo_348 : testOdd (walkStepPred 22 11 3 27225 53599) 1 127 = true := testOdd_one (or_right_true w22_15_wp127_349)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_360_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 11 129 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_360 : testOdd (walkStepPred 22 11 3 27225 53599) 11 129 = true := w22_15_wo_360_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_365_pl : PLift (testOdd (walkStepPred 22 10 2 4110975 8147048) 35 153 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_365 : testOdd (walkStepPred 22 10 2 4110975 8147048) 35 153 = true := w22_15_wo_365_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_366_pl : PLift (testOdd (walkStepPred 22 10 2 4110975 8147048) 99 223 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_366 : testOdd (walkStepPred 22 10 2 4110975 8147048) 99 223 = true := w22_15_wo_366_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_367_pl : PLift (testOdd (walkStepPred 22 10 2 4110975 8147048) 65 421 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_367 : testOdd (walkStepPred 22 10 2 4110975 8147048) 65 421 = true := w22_15_wo_367_pl.down
theorem w22_15_wc_368 : testOdd (walkStepPred 22 10 2 4110975 8147048) 134 153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_365 w22_15_wo_366
theorem w22_15_wc_369 : testOdd (walkStepPred 22 10 2 4110975 8147048) 199 153 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_368 w22_15_wo_367
theorem w22_15_ew_364 : walk 22 11 2 (151+2) 4110975 8147048 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_369
theorem w22_15_wh1_363 : (Nat.ble ((10^21-1)/151+1) 4110975 || (walk 22 11 2 (151+2)) 4110975 8147048) = true := or_right_true w22_15_ew_364
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_370_pl : PLift (powLoop 151 ((10^21-1)/151+1) (walk 22 11 2 (151+2)) 29 4110975 8147048 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_370 : powLoop 151 ((10^21-1)/151+1) (walk 22 11 2 (151+2)) 29 4110975 8147048 53599 = true := w22_15_wh2_370_pl.down
theorem w22_15_wp151_362 : powLoop 151 ((10^21-1)/151+1) (walk 22 11 2 (151+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_363 w22_15_wh2_370
theorem w22_15_wo_361 : testOdd (walkStepPred 22 11 3 27225 53599) 1 151 = true := testOdd_one (or_right_true w22_15_wp151_362)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_371_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 2 153 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_371 : testOdd (walkStepPred 22 11 3 27225 53599) 2 153 = true := w22_15_wo_371_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_376_pl : PLift (testOdd (walkStepPred 22 10 2 4274325 8468642) 32 159 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_376 : testOdd (walkStepPred 22 10 2 4274325 8468642) 32 159 = true := w22_15_wo_376_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_377_pl : PLift (testOdd (walkStepPred 22 10 2 4274325 8468642) 108 223 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_377 : testOdd (walkStepPred 22 10 2 4274325 8468642) 108 223 = true := w22_15_wo_377_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_378_pl : PLift (testOdd (walkStepPred 22 10 2 4274325 8468642) 48 439 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_378 : testOdd (walkStepPred 22 10 2 4274325 8468642) 48 439 = true := w22_15_wo_378_pl.down
theorem w22_15_wc_379 : testOdd (walkStepPred 22 10 2 4274325 8468642) 140 159 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_376 w22_15_wo_377
theorem w22_15_wc_380 : testOdd (walkStepPred 22 10 2 4274325 8468642) 188 159 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_379 w22_15_wo_378
theorem w22_15_ew_375 : walk 22 11 2 (157+2) 4274325 8468642 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_380
theorem w22_15_wh1_374 : (Nat.ble ((10^21-1)/157+1) 4274325 || (walk 22 11 2 (157+2)) 4274325 8468642) = true := or_right_true w22_15_ew_375
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_381_pl : PLift (powLoop 157 ((10^21-1)/157+1) (walk 22 11 2 (157+2)) 29 4274325 8468642 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_381 : powLoop 157 ((10^21-1)/157+1) (walk 22 11 2 (157+2)) 29 4274325 8468642 53599 = true := w22_15_wh2_381_pl.down
theorem w22_15_wp157_373 : powLoop 157 ((10^21-1)/157+1) (walk 22 11 2 (157+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_374 w22_15_wh2_381
theorem w22_15_wo_372 : testOdd (walkStepPred 22 11 3 27225 53599) 1 157 = true := testOdd_one (or_right_true w22_15_wp157_373)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_382_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 2 159 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_382 : testOdd (walkStepPred 22 11 3 27225 53599) 2 159 = true := w22_15_wo_382_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_387_pl : PLift (testOdd (walkStepPred 22 10 2 4437675 8790236) 71 165 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_387 : testOdd (walkStepPred 22 10 2 4437675 8790236) 71 165 = true := w22_15_wo_387_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_388_pl : PLift (testOdd (walkStepPred 22 10 2 4437675 8790236) 109 307 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_388 : testOdd (walkStepPred 22 10 2 4437675 8790236) 109 307 = true := w22_15_wo_388_pl.down
theorem w22_15_wc_389 : testOdd (walkStepPred 22 10 2 4437675 8790236) 180 165 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_387 w22_15_wo_388
theorem w22_15_ew_386 : walk 22 11 2 (163+2) 4437675 8790236 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_389
theorem w22_15_wh1_385 : (Nat.ble ((10^21-1)/163+1) 4437675 || (walk 22 11 2 (163+2)) 4437675 8790236) = true := or_right_true w22_15_ew_386
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_390_pl : PLift (powLoop 163 ((10^21-1)/163+1) (walk 22 11 2 (163+2)) 29 4437675 8790236 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_390 : powLoop 163 ((10^21-1)/163+1) (walk 22 11 2 (163+2)) 29 4437675 8790236 53599 = true := w22_15_wh2_390_pl.down
theorem w22_15_wp163_384 : powLoop 163 ((10^21-1)/163+1) (walk 22 11 2 (163+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_385 w22_15_wh2_390
theorem w22_15_wo_383 : testOdd (walkStepPred 22 11 3 27225 53599) 1 163 = true := testOdd_one (or_right_true w22_15_wp163_384)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_391_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 8 165 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_391 : testOdd (walkStepPred 22 11 3 27225 53599) 8 165 = true := w22_15_wo_391_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_396_pl : PLift (testOdd (walkStepPred 22 10 2 4927725 9755018) 113 183 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_396 : testOdd (walkStepPred 22 10 2 4927725 9755018) 113 183 = true := w22_15_wo_396_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_397_pl : PLift (testOdd (walkStepPred 22 10 2 4927725 9755018) 43 409 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_397 : testOdd (walkStepPred 22 10 2 4927725 9755018) 43 409 = true := w22_15_wo_397_pl.down
theorem w22_15_wc_398 : testOdd (walkStepPred 22 10 2 4927725 9755018) 156 183 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_396 w22_15_wo_397
theorem w22_15_ew_395 : walk 22 11 2 (181+2) 4927725 9755018 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_398
theorem w22_15_wh1_394 : (Nat.ble ((10^21-1)/181+1) 4927725 || (walk 22 11 2 (181+2)) 4927725 9755018) = true := or_right_true w22_15_ew_395
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wh2_399_pl : PLift (powLoop 181 ((10^21-1)/181+1) (walk 22 11 2 (181+2)) 29 4927725 9755018 53599 = true) := ⟨by decide +kernel⟩
theorem w22_15_wh2_399 : powLoop 181 ((10^21-1)/181+1) (walk 22 11 2 (181+2)) 29 4927725 9755018 53599 = true := w22_15_wh2_399_pl.down
theorem w22_15_wp181_393 : powLoop 181 ((10^21-1)/181+1) (walk 22 11 2 (181+2)) 30 27225 53599 53599 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_15_wh1_394 w22_15_wh2_399
theorem w22_15_wo_392 : testOdd (walkStepPred 22 11 3 27225 53599) 1 181 = true := testOdd_one (or_right_true w22_15_wp181_393)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_400_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 14 183 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_400 : testOdd (walkStepPred 22 11 3 27225 53599) 14 183 = true := w22_15_wo_400_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_401_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 6 211 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_401 : testOdd (walkStepPred 22 11 3 27225 53599) 6 211 = true := w22_15_wo_401_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_402_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 27 223 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_402 : testOdd (walkStepPred 22 11 3 27225 53599) 27 223 = true := w22_15_wo_402_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_15_wo_403_pl : PLift (testOdd (walkStepPred 22 11 3 27225 53599) 54 277 = true) := ⟨by decide +kernel⟩
theorem w22_15_wo_403 : testOdd (walkStepPred 22 11 3 27225 53599) 54 277 = true := w22_15_wo_403_pl.down
theorem w22_15_wc_404 : testOdd (walkStepPred 22 11 3 27225 53599) 3 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wo_1 w22_15_wo_2
theorem w22_15_wc_405 : testOdd (walkStepPred 22 11 3 27225 53599) 5 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_404 w22_15_wo_266
theorem w22_15_wc_406 : testOdd (walkStepPred 22 11 3 27225 53599) 6 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_405 w22_15_wo_267
theorem w22_15_wc_407 : testOdd (walkStepPred 22 11 3 27225 53599) 13 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_406 w22_15_wo_307
theorem w22_15_wc_408 : testOdd (walkStepPred 22 11 3 27225 53599) 17 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_407 w22_15_wo_308
theorem w22_15_wc_409 : testOdd (walkStepPred 22 11 3 27225 53599) 18 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_408 w22_15_wo_309
theorem w22_15_wc_410 : testOdd (walkStepPred 22 11 3 27225 53599) 20 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_409 w22_15_wo_323
theorem w22_15_wc_411 : testOdd (walkStepPred 22 11 3 27225 53599) 21 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_410 w22_15_wo_324
theorem w22_15_wc_412 : testOdd (walkStepPred 22 11 3 27225 53599) 32 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_411 w22_15_wo_347
theorem w22_15_wc_413 : testOdd (walkStepPred 22 11 3 27225 53599) 33 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_412 w22_15_wo_348
theorem w22_15_wc_414 : testOdd (walkStepPred 22 11 3 27225 53599) 44 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_413 w22_15_wo_360
theorem w22_15_wc_415 : testOdd (walkStepPred 22 11 3 27225 53599) 45 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_414 w22_15_wo_361
theorem w22_15_wc_416 : testOdd (walkStepPred 22 11 3 27225 53599) 47 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_415 w22_15_wo_371
theorem w22_15_wc_417 : testOdd (walkStepPred 22 11 3 27225 53599) 48 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_416 w22_15_wo_372
theorem w22_15_wc_418 : testOdd (walkStepPred 22 11 3 27225 53599) 50 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_417 w22_15_wo_382
theorem w22_15_wc_419 : testOdd (walkStepPred 22 11 3 27225 53599) 51 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_418 w22_15_wo_383
theorem w22_15_wc_420 : testOdd (walkStepPred 22 11 3 27225 53599) 59 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_419 w22_15_wo_391
theorem w22_15_wc_421 : testOdd (walkStepPred 22 11 3 27225 53599) 60 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_420 w22_15_wo_392
theorem w22_15_wc_422 : testOdd (walkStepPred 22 11 3 27225 53599) 74 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_421 w22_15_wo_400
theorem w22_15_wc_423 : testOdd (walkStepPred 22 11 3 27225 53599) 80 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_422 w22_15_wo_401
theorem w22_15_wc_424 : testOdd (walkStepPred 22 11 3 27225 53599) 107 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_423 w22_15_wo_402
theorem w22_15_wc_425 : testOdd (walkStepPred 22 11 3 27225 53599) 161 63 = true := testOdd_split_eq (by decide) (by decide) w22_15_wc_424 w22_15_wo_403
theorem ce_ee_15 : walk 22 12 3 13 27225 53599 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_15_wc_425
theorem ce_eh1_14 : (Nat.ble 1000000000000000000000 27225 || (walk 22 12 3 13) 27225 53599) = true := or_right_true ce_ee_15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_16_pl : PLift (powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 9 3294225 6490315 403 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_16 : powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 9 3294225 6490315 403 = true := ce_eh2_16_pl.down
theorem ce_ee_13 : powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 10 27225 53599 403 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_14 ce_eh2_16
theorem ce_eh1_12 : (Nat.ble 8264462809917355372 225 || scanWalk22_11 225 403) = true := or_right_true ce_ee_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_1_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 1 125 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_1 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 125 = true := w22_21_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_6_pl : PLift (testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 5073 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_6 : testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 5073 = true := w22_21_wo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_7_pl : PLift (testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 7473 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_7 : testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 7473 = true := w22_21_wo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_8_pl : PLift (testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 9873 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_8 : testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 9873 = true := w22_21_wo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_9_pl : PLift (testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 12273 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_9 : testOdd (walkStepPred 22 10 2 86439375 172844672) 1200 12273 = true := w22_21_wo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_10_pl : PLift (testOdd (walkStepPred 22 10 2 86439375 172844672) 275 14673 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_10 : testOdd (walkStepPred 22 10 2 86439375 172844672) 275 14673 = true := w22_21_wo_10_pl.down
theorem w22_21_wc_11 : testOdd (walkStepPred 22 10 2 86439375 172844672) 2400 5073 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_6 w22_21_wo_7
theorem w22_21_wc_12 : testOdd (walkStepPred 22 10 2 86439375 172844672) 3600 5073 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_11 w22_21_wo_8
theorem w22_21_wc_13 : testOdd (walkStepPred 22 10 2 86439375 172844672) 4800 5073 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_12 w22_21_wo_9
theorem w22_21_wc_14 : testOdd (walkStepPred 22 10 2 86439375 172844672) 5075 5073 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_13 w22_21_wo_10
theorem w22_21_ew_5 : walk 22 11 2 (127+2) 86439375 172844672 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_14
theorem w22_21_wh1_4 : (Nat.ble ((10^21-1)/127+1) 86439375 || (walk 22 11 2 (127+2)) 86439375 172844672) = true := or_right_true w22_21_ew_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_15_pl : PLift (powLoop 127 ((10^21-1)/127+1) (walk 22 11 2 (127+2)) 29 86439375 172844672 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_15 : powLoop 127 ((10^21-1)/127+1) (walk 22 11 2 (127+2)) 29 86439375 172844672 1350349 = true := w22_21_wh2_15_pl.down
theorem w22_21_wp127_3 : powLoop 127 ((10^21-1)/127+1) (walk 22 11 2 (127+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_4 w22_21_wh2_15
theorem w22_21_wo_2 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 127 = true := testOdd_one (or_right_true w22_21_wp127_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_16_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 11 129 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_16 : testOdd (walkStepPred 22 11 3 680625 1350349) 11 129 = true := w22_21_wo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_21_pl : PLift (testOdd (walkStepPred 22 10 2 102774375 205253048) 19 695 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_21 : testOdd (walkStepPred 22 10 2 102774375 205253048) 19 695 = true := w22_21_wo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_22_pl : PLift (testOdd (walkStepPred 22 10 2 102774375 205253048) 9 733 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_22 : testOdd (walkStepPred 22 10 2 102774375 205253048) 9 733 = true := w22_21_wo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_23_pl : PLift (testOdd (walkStepPred 22 10 2 102774375 205253048) 98 751 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_23 : testOdd (walkStepPred 22 10 2 102774375 205253048) 98 751 = true := w22_21_wo_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_24_pl : PLift (testOdd (walkStepPred 22 10 2 102774375 205253048) 571 947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_24 : testOdd (walkStepPred 22 10 2 102774375 205253048) 571 947 = true := w22_21_wo_24_pl.down
theorem w22_21_wc_25 : testOdd (walkStepPred 22 10 2 102774375 205253048) 28 695 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_21 w22_21_wo_22
theorem w22_21_wc_26 : testOdd (walkStepPred 22 10 2 102774375 205253048) 126 695 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_25 w22_21_wo_23
theorem w22_21_wc_27 : testOdd (walkStepPred 22 10 2 102774375 205253048) 697 695 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_26 w22_21_wo_24
theorem w22_21_ew_20 : walk 22 11 2 (151+2) 102774375 205253048 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_27
theorem w22_21_wh1_19 : (Nat.ble ((10^21-1)/151+1) 102774375 || (walk 22 11 2 (151+2)) 102774375 205253048) = true := or_right_true w22_21_ew_20
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_28_pl : PLift (powLoop 151 ((10^21-1)/151+1) (walk 22 11 2 (151+2)) 29 102774375 205253048 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_28 : powLoop 151 ((10^21-1)/151+1) (walk 22 11 2 (151+2)) 29 102774375 205253048 1350349 = true := w22_21_wh2_28_pl.down
theorem w22_21_wp151_18 : powLoop 151 ((10^21-1)/151+1) (walk 22 11 2 (151+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_19 w22_21_wh2_28
theorem w22_21_wo_17 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 151 = true := testOdd_one (or_right_true w22_21_wp151_18)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_29_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 2 153 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_29 : testOdd (walkStepPred 22 11 3 680625 1350349) 2 153 = true := w22_21_wo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_34_pl : PLift (testOdd (walkStepPred 22 10 2 106858125 213355142) 5 591 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_34 : testOdd (walkStepPred 22 10 2 106858125 213355142) 5 591 = true := w22_21_wo_34_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_39_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 34991 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_39 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 34991 = true := w22_21_wo_39_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_40_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 37391 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_40 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 37391 = true := w22_21_wo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_41_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 39791 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_41 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 39791 = true := w22_21_wo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_42_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 42191 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_42 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 42191 = true := w22_21_wo_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_43_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 44591 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_43 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 44591 = true := w22_21_wo_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_44_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 46991 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_44 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 46991 = true := w22_21_wo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_45_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 49391 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_45 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 49391 = true := w22_21_wo_45_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_46_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 51791 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_46 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 51791 = true := w22_21_wo_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_47_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 54191 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_47 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 54191 = true := w22_21_wo_47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_48_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 56591 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_48 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 56591 = true := w22_21_wo_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_49_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 58991 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_49 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 58991 = true := w22_21_wo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_50_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 61391 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_50 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 61391 = true := w22_21_wo_50_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_51_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 63791 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_51 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 63791 = true := w22_21_wo_51_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_52_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 66191 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_52 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 1200 66191 = true := w22_21_wo_52_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_53_pl : PLift (testOdd (walkStepPred 22 9 1 64221733125 128439795484) 696 68591 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_53 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 696 68591 = true := w22_21_wo_53_pl.down
theorem w22_21_wc_54 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 2400 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_39 w22_21_wo_40
theorem w22_21_wc_55 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 3600 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_54 w22_21_wo_41
theorem w22_21_wc_56 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 4800 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_55 w22_21_wo_42
theorem w22_21_wc_57 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 6000 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_56 w22_21_wo_43
theorem w22_21_wc_58 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 7200 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_57 w22_21_wo_44
theorem w22_21_wc_59 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 8400 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_58 w22_21_wo_45
theorem w22_21_wc_60 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 9600 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_59 w22_21_wo_46
theorem w22_21_wc_61 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 10800 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_60 w22_21_wo_47
theorem w22_21_wc_62 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 12000 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_61 w22_21_wo_48
theorem w22_21_wc_63 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 13200 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_62 w22_21_wo_49
theorem w22_21_wc_64 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 14400 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_63 w22_21_wo_50
theorem w22_21_wc_65 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 15600 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_64 w22_21_wo_51
theorem w22_21_wc_66 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 16800 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_65 w22_21_wo_52
theorem w22_21_wc_67 : testOdd (walkStepPred 22 9 1 64221733125 128439795484) 17496 34991 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_66 w22_21_wo_53
theorem w22_21_ew_38 : walk 22 10 1 (601+2) 64221733125 128439795484 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_67
theorem w22_21_wh1_37 : (Nat.ble ((10^21-1)/601+1) 64221733125 || (walk 22 10 1 (601+2)) 64221733125 128439795484) = true := or_right_true w22_21_ew_38
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_68_pl : PLift (powLoop 601 ((10^21-1)/601+1) (walk 22 10 1 (601+2)) 29 64221733125 128439795484 213355142 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_68 : powLoop 601 ((10^21-1)/601+1) (walk 22 10 1 (601+2)) 29 64221733125 128439795484 213355142 = true := w22_21_wh2_68_pl.down
theorem w22_21_wp601_36 : powLoop 601 ((10^21-1)/601+1) (walk 22 10 1 (601+2)) 30 106858125 213355142 213355142 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_37 w22_21_wh2_68
theorem w22_21_wo_35 : testOdd (walkStepPred 22 10 2 106858125 213355142) 1 601 = true := testOdd_one (or_right_true w22_21_wp601_36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_69_pl : PLift (testOdd (walkStepPred 22 10 2 106858125 213355142) 92 603 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_69 : testOdd (walkStepPred 22 10 2 106858125 213355142) 92 603 = true := w22_21_wo_69_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_70_pl : PLift (testOdd (walkStepPred 22 10 2 106858125 213355142) 168 787 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_70 : testOdd (walkStepPred 22 10 2 106858125 213355142) 168 787 = true := w22_21_wo_70_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_71_pl : PLift (testOdd (walkStepPred 22 10 2 106858125 213355142) 327 1123 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_71 : testOdd (walkStepPred 22 10 2 106858125 213355142) 327 1123 = true := w22_21_wo_71_pl.down
theorem w22_21_wc_72 : testOdd (walkStepPred 22 10 2 106858125 213355142) 6 591 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_34 w22_21_wo_35
theorem w22_21_wc_73 : testOdd (walkStepPred 22 10 2 106858125 213355142) 98 591 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_72 w22_21_wo_69
theorem w22_21_wc_74 : testOdd (walkStepPred 22 10 2 106858125 213355142) 266 591 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_73 w22_21_wo_70
theorem w22_21_wc_75 : testOdd (walkStepPred 22 10 2 106858125 213355142) 593 591 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_74 w22_21_wo_71
theorem w22_21_ew_33 : walk 22 11 2 (157+2) 106858125 213355142 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_75
theorem w22_21_wh1_32 : (Nat.ble ((10^21-1)/157+1) 106858125 || (walk 22 11 2 (157+2)) 106858125 213355142) = true := or_right_true w22_21_ew_33
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_76_pl : PLift (powLoop 157 ((10^21-1)/157+1) (walk 22 11 2 (157+2)) 29 106858125 213355142 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_76 : powLoop 157 ((10^21-1)/157+1) (walk 22 11 2 (157+2)) 29 106858125 213355142 1350349 = true := w22_21_wh2_76_pl.down
theorem w22_21_wp157_31 : powLoop 157 ((10^21-1)/157+1) (walk 22 11 2 (157+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_32 w22_21_wh2_76
theorem w22_21_wo_30 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 157 = true := testOdd_one (or_right_true w22_21_wp157_31)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_77_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 2 159 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_77 : testOdd (walkStepPred 22 11 3 680625 1350349) 2 159 = true := w22_21_wo_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_82_pl : PLift (testOdd (walkStepPred 22 10 2 110941875 221457236) 40 521 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_82 : testOdd (walkStepPred 22 10 2 110941875 221457236) 40 521 = true := w22_21_wo_82_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_83_pl : PLift (testOdd (walkStepPred 22 10 2 110941875 221457236) 63 601 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_83 : testOdd (walkStepPred 22 10 2 110941875 221457236) 63 601 = true := w22_21_wo_83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_84_pl : PLift (testOdd (walkStepPred 22 10 2 110941875 221457236) 120 727 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_84 : testOdd (walkStepPred 22 10 2 110941875 221457236) 120 727 = true := w22_21_wo_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_85_pl : PLift (testOdd (walkStepPred 22 10 2 110941875 221457236) 282 967 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_85 : testOdd (walkStepPred 22 10 2 110941875 221457236) 282 967 = true := w22_21_wo_85_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_86_pl : PLift (testOdd (walkStepPred 22 10 2 110941875 221457236) 277 1531 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_86 : testOdd (walkStepPred 22 10 2 110941875 221457236) 277 1531 = true := w22_21_wo_86_pl.down
theorem w22_21_wc_87 : testOdd (walkStepPred 22 10 2 110941875 221457236) 103 521 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_82 w22_21_wo_83
theorem w22_21_wc_88 : testOdd (walkStepPred 22 10 2 110941875 221457236) 223 521 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_87 w22_21_wo_84
theorem w22_21_wc_89 : testOdd (walkStepPred 22 10 2 110941875 221457236) 505 521 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_88 w22_21_wo_85
theorem w22_21_wc_90 : testOdd (walkStepPred 22 10 2 110941875 221457236) 782 521 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_89 w22_21_wo_86
theorem w22_21_ew_81 : walk 22 11 2 (163+2) 110941875 221457236 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_90
theorem w22_21_wh1_80 : (Nat.ble ((10^21-1)/163+1) 110941875 || (walk 22 11 2 (163+2)) 110941875 221457236) = true := or_right_true w22_21_ew_81
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_91_pl : PLift (powLoop 163 ((10^21-1)/163+1) (walk 22 11 2 (163+2)) 29 110941875 221457236 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_91 : powLoop 163 ((10^21-1)/163+1) (walk 22 11 2 (163+2)) 29 110941875 221457236 1350349 = true := w22_21_wh2_91_pl.down
theorem w22_21_wp163_79 : powLoop 163 ((10^21-1)/163+1) (walk 22 11 2 (163+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_80 w22_21_wh2_91
theorem w22_21_wo_78 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 163 = true := testOdd_one (or_right_true w22_21_wp163_79)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_92_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 8 165 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_92 : testOdd (walkStepPred 22 11 3 680625 1350349) 8 165 = true := w22_21_wo_92_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_97_pl : PLift (testOdd (walkStepPred 22 10 2 123193125 245763518) 1 395 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_97 : testOdd (walkStepPred 22 10 2 123193125 245763518) 1 395 = true := w22_21_wo_97_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_102_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 66947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_102 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 66947 = true := w22_21_wo_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_103_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 69347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_103 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 69347 = true := w22_21_wo_103_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_104_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 71747 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_104 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 71747 = true := w22_21_wo_104_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_105_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 74147 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_105 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 74147 = true := w22_21_wo_105_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_106_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 76547 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_106 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 76547 = true := w22_21_wo_106_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_107_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 78947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_107 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 78947 = true := w22_21_wo_107_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_108_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 81347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_108 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 81347 = true := w22_21_wo_108_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_109_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 83747 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_109 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 83747 = true := w22_21_wo_109_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_110_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 86147 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_110 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 86147 = true := w22_21_wo_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_111_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 88547 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_111 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 88547 = true := w22_21_wo_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_112_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 90947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_112 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 90947 = true := w22_21_wo_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_113_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 93347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_113 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 93347 = true := w22_21_wo_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_114_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 95747 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_114 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 95747 = true := w22_21_wo_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_115_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 98147 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_115 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 98147 = true := w22_21_wo_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_116_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 100547 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_116 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 100547 = true := w22_21_wo_116_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_117_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 102947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_117 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 102947 = true := w22_21_wo_117_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_118_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 105347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_118 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 105347 = true := w22_21_wo_118_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_119_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 107747 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_119 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 107747 = true := w22_21_wo_119_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_120_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 110147 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_120 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 110147 = true := w22_21_wo_120_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_121_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 112547 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_121 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 112547 = true := w22_21_wo_121_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_122_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 114947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_122 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 114947 = true := w22_21_wo_122_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_123_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 117347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_123 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 117347 = true := w22_21_wo_123_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_124_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 119747 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_124 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 119747 = true := w22_21_wo_124_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_125_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 122147 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_125 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 122147 = true := w22_21_wo_125_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_126_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 124547 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_126 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 124547 = true := w22_21_wo_126_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_127_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 126947 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_127 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 126947 = true := w22_21_wo_127_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_128_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 129347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_128 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1200 129347 = true := w22_21_wo_128_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_129_pl : PLift (testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1075 131747 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_129 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 1075 131747 = true := w22_21_wo_129_pl.down
theorem w22_21_wc_130 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 2400 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_102 w22_21_wo_103
theorem w22_21_wc_131 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 3600 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_130 w22_21_wo_104
theorem w22_21_wc_132 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 4800 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_131 w22_21_wo_105
theorem w22_21_wc_133 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 6000 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_132 w22_21_wo_106
theorem w22_21_wc_134 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 7200 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_133 w22_21_wo_107
theorem w22_21_wc_135 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 8400 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_134 w22_21_wo_108
theorem w22_21_wc_136 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 9600 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_135 w22_21_wo_109
theorem w22_21_wc_137 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 10800 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_136 w22_21_wo_110
theorem w22_21_wc_138 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 12000 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_137 w22_21_wo_111
theorem w22_21_wc_139 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 13200 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_138 w22_21_wo_112
theorem w22_21_wc_140 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 14400 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_139 w22_21_wo_113
theorem w22_21_wc_141 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 15600 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_140 w22_21_wo_114
theorem w22_21_wc_142 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 16800 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_141 w22_21_wo_115
theorem w22_21_wc_143 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 18000 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_142 w22_21_wo_116
theorem w22_21_wc_144 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 19200 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_143 w22_21_wo_117
theorem w22_21_wc_145 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 20400 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_144 w22_21_wo_118
theorem w22_21_wc_146 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 21600 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_145 w22_21_wo_119
theorem w22_21_wc_147 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 22800 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_146 w22_21_wo_120
theorem w22_21_wc_148 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 24000 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_147 w22_21_wo_121
theorem w22_21_wc_149 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 25200 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_148 w22_21_wo_122
theorem w22_21_wc_150 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 26400 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_149 w22_21_wo_123
theorem w22_21_wc_151 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 27600 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_150 w22_21_wo_124
theorem w22_21_wc_152 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 28800 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_151 w22_21_wo_125
theorem w22_21_wc_153 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 30000 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_152 w22_21_wo_126
theorem w22_21_wc_154 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 31200 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_153 w22_21_wo_127
theorem w22_21_wc_155 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 32400 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_154 w22_21_wo_128
theorem w22_21_wc_156 : testOdd (walkStepPred 22 9 1 48907670625 97813880164) 33475 66947 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_155 w22_21_wo_129
theorem w22_21_ew_101 : walk 22 10 1 (397+2) 48907670625 97813880164 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_156
theorem w22_21_wh1_100 : (Nat.ble ((10^21-1)/397+1) 48907670625 || (walk 22 10 1 (397+2)) 48907670625 97813880164) = true := or_right_true w22_21_ew_101
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_157_pl : PLift (powLoop 397 ((10^21-1)/397+1) (walk 22 10 1 (397+2)) 29 48907670625 97813880164 245763518 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_157 : powLoop 397 ((10^21-1)/397+1) (walk 22 10 1 (397+2)) 29 48907670625 97813880164 245763518 = true := w22_21_wh2_157_pl.down
theorem w22_21_wp397_99 : powLoop 397 ((10^21-1)/397+1) (walk 22 10 1 (397+2)) 30 123193125 245763518 245763518 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_100 w22_21_wh2_157
theorem w22_21_wo_98 : testOdd (walkStepPred 22 10 2 123193125 245763518) 1 397 = true := testOdd_one (or_right_true w22_21_wp397_99)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_158_pl : PLift (testOdd (walkStepPred 22 10 2 123193125 245763518) 44 399 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_158 : testOdd (walkStepPred 22 10 2 123193125 245763518) 44 399 = true := w22_21_wo_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_159_pl : PLift (testOdd (walkStepPred 22 10 2 123193125 245763518) 63 487 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_159 : testOdd (walkStepPred 22 10 2 123193125 245763518) 63 487 = true := w22_21_wo_159_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_160_pl : PLift (testOdd (walkStepPred 22 10 2 123193125 245763518) 120 613 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_160 : testOdd (walkStepPred 22 10 2 123193125 245763518) 120 613 = true := w22_21_wo_160_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_161_pl : PLift (testOdd (walkStepPred 22 10 2 123193125 245763518) 366 853 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_161 : testOdd (walkStepPred 22 10 2 123193125 245763518) 366 853 = true := w22_21_wo_161_pl.down
theorem w22_21_wc_162 : testOdd (walkStepPred 22 10 2 123193125 245763518) 2 395 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_97 w22_21_wo_98
theorem w22_21_wc_163 : testOdd (walkStepPred 22 10 2 123193125 245763518) 46 395 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_162 w22_21_wo_158
theorem w22_21_wc_164 : testOdd (walkStepPred 22 10 2 123193125 245763518) 109 395 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_163 w22_21_wo_159
theorem w22_21_wc_165 : testOdd (walkStepPred 22 10 2 123193125 245763518) 229 395 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_164 w22_21_wo_160
theorem w22_21_wc_166 : testOdd (walkStepPred 22 10 2 123193125 245763518) 595 395 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_165 w22_21_wo_161
theorem w22_21_ew_96 : walk 22 11 2 (181+2) 123193125 245763518 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_166
theorem w22_21_wh1_95 : (Nat.ble ((10^21-1)/181+1) 123193125 || (walk 22 11 2 (181+2)) 123193125 245763518) = true := or_right_true w22_21_ew_96
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_167_pl : PLift (powLoop 181 ((10^21-1)/181+1) (walk 22 11 2 (181+2)) 29 123193125 245763518 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_167 : powLoop 181 ((10^21-1)/181+1) (walk 22 11 2 (181+2)) 29 123193125 245763518 1350349 = true := w22_21_wh2_167_pl.down
theorem w22_21_wp181_94 : powLoop 181 ((10^21-1)/181+1) (walk 22 11 2 (181+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_95 w22_21_wh2_167
theorem w22_21_wo_93 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 181 = true := testOdd_one (or_right_true w22_21_wp181_94)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_168_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 5 183 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_168 : testOdd (walkStepPred 22 11 3 680625 1350349) 5 183 = true := w22_21_wo_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_173_pl : PLift (testOdd (walkStepPred 22 10 2 131360625 261967706) 57 349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_173 : testOdd (walkStepPred 22 10 2 131360625 261967706) 57 349 = true := w22_21_wo_173_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_174_pl : PLift (testOdd (walkStepPred 22 10 2 131360625 261967706) 105 463 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_174 : testOdd (walkStepPred 22 10 2 131360625 261967706) 105 463 = true := w22_21_wo_174_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_175_pl : PLift (testOdd (walkStepPred 22 10 2 131360625 261967706) 362 673 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_175 : testOdd (walkStepPred 22 10 2 131360625 261967706) 362 673 = true := w22_21_wo_175_pl.down
theorem w22_21_wc_176 : testOdd (walkStepPred 22 10 2 131360625 261967706) 162 349 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_173 w22_21_wo_174
theorem w22_21_wc_177 : testOdd (walkStepPred 22 10 2 131360625 261967706) 524 349 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_176 w22_21_wo_175
theorem w22_21_ew_172 : walk 22 11 2 (193+2) 131360625 261967706 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_177
theorem w22_21_wh1_171 : (Nat.ble ((10^21-1)/193+1) 131360625 || (walk 22 11 2 (193+2)) 131360625 261967706) = true := or_right_true w22_21_ew_172
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_178_pl : PLift (powLoop 193 ((10^21-1)/193+1) (walk 22 11 2 (193+2)) 29 131360625 261967706 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_178 : powLoop 193 ((10^21-1)/193+1) (walk 22 11 2 (193+2)) 29 131360625 261967706 1350349 = true := w22_21_wh2_178_pl.down
theorem w22_21_wp193_170 : powLoop 193 ((10^21-1)/193+1) (walk 22 11 2 (193+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_171 w22_21_wh2_178
theorem w22_21_wo_169 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 193 = true := testOdd_one (or_right_true w22_21_wp193_170)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_179_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 8 195 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_179 : testOdd (walkStepPred 22 11 3 680625 1350349) 8 195 = true := w22_21_wo_179_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_184_pl : PLift (testOdd (walkStepPred 22 10 2 143611875 286273988) 47 303 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_184 : testOdd (walkStepPred 22 10 2 143611875 286273988) 47 303 = true := w22_21_wo_184_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_185_pl : PLift (testOdd (walkStepPred 22 10 2 143611875 286273988) 45 397 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_185 : testOdd (walkStepPred 22 10 2 143611875 286273988) 45 397 = true := w22_21_wo_185_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_186_pl : PLift (testOdd (walkStepPred 22 10 2 143611875 286273988) 78 487 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_186 : testOdd (walkStepPred 22 10 2 143611875 286273988) 78 487 = true := w22_21_wo_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_187_pl : PLift (testOdd (walkStepPred 22 10 2 143611875 286273988) 285 643 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_187 : testOdd (walkStepPred 22 10 2 143611875 286273988) 285 643 = true := w22_21_wo_187_pl.down
theorem w22_21_wc_188 : testOdd (walkStepPred 22 10 2 143611875 286273988) 92 303 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_184 w22_21_wo_185
theorem w22_21_wc_189 : testOdd (walkStepPred 22 10 2 143611875 286273988) 170 303 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_188 w22_21_wo_186
theorem w22_21_wc_190 : testOdd (walkStepPred 22 10 2 143611875 286273988) 455 303 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_189 w22_21_wo_187
theorem w22_21_ew_183 : walk 22 11 2 (211+2) 143611875 286273988 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_190
theorem w22_21_wh1_182 : (Nat.ble ((10^21-1)/211+1) 143611875 || (walk 22 11 2 (211+2)) 143611875 286273988) = true := or_right_true w22_21_ew_183
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_191_pl : PLift (powLoop 211 ((10^21-1)/211+1) (walk 22 11 2 (211+2)) 29 143611875 286273988 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_191 : powLoop 211 ((10^21-1)/211+1) (walk 22 11 2 (211+2)) 29 143611875 286273988 1350349 = true := w22_21_wh2_191_pl.down
theorem w22_21_wp211_181 : powLoop 211 ((10^21-1)/211+1) (walk 22 11 2 (211+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_182 w22_21_wh2_191
theorem w22_21_wo_180 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 211 = true := testOdd_one (or_right_true w22_21_wp211_181)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_192_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 5 213 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_192 : testOdd (walkStepPred 22 11 3 680625 1350349) 5 213 = true := w22_21_wo_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_197_pl : PLift (testOdd (walkStepPred 22 10 2 151779375 302478176) 1 281 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_197 : testOdd (walkStepPred 22 10 2 151779375 302478176) 1 281 = true := w22_21_wo_197_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_202_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 25843 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_202 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 25843 = true := w22_21_wo_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_203_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 28243 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_203 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 28243 = true := w22_21_wo_203_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_204_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 30643 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_204 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 30643 = true := w22_21_wo_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_205_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 33043 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_205 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 33043 = true := w22_21_wo_205_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_206_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 35443 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_206 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 35443 = true := w22_21_wo_206_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_207_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 37843 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_207 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 37843 = true := w22_21_wo_207_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_208_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 40243 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_208 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 40243 = true := w22_21_wo_208_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_209_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 42643 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_209 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 42643 = true := w22_21_wo_209_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_210_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 45043 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_210 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 45043 = true := w22_21_wo_210_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_211_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 47443 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_211 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 1200 47443 = true := w22_21_wo_211_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_212_pl : PLift (testOdd (walkStepPred 22 9 1 42953563125 85903801984) 922 49843 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_212 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 922 49843 = true := w22_21_wo_212_pl.down
theorem w22_21_wc_213 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 2400 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_202 w22_21_wo_203
theorem w22_21_wc_214 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 3600 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_213 w22_21_wo_204
theorem w22_21_wc_215 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 4800 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_214 w22_21_wo_205
theorem w22_21_wc_216 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 6000 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_215 w22_21_wo_206
theorem w22_21_wc_217 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 7200 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_216 w22_21_wo_207
theorem w22_21_wc_218 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 8400 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_217 w22_21_wo_208
theorem w22_21_wc_219 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 9600 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_218 w22_21_wo_209
theorem w22_21_wc_220 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 10800 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_219 w22_21_wo_210
theorem w22_21_wc_221 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 12000 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_220 w22_21_wo_211
theorem w22_21_wc_222 : testOdd (walkStepPred 22 9 1 42953563125 85903801984) 12922 25843 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_221 w22_21_wo_212
theorem w22_21_ew_201 : walk 22 10 1 (283+2) 42953563125 85903801984 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_222
theorem w22_21_wh1_200 : (Nat.ble ((10^21-1)/283+1) 42953563125 || (walk 22 10 1 (283+2)) 42953563125 85903801984) = true := or_right_true w22_21_ew_201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_223_pl : PLift (powLoop 283 ((10^21-1)/283+1) (walk 22 10 1 (283+2)) 29 42953563125 85903801984 302478176 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_223 : powLoop 283 ((10^21-1)/283+1) (walk 22 10 1 (283+2)) 29 42953563125 85903801984 302478176 = true := w22_21_wh2_223_pl.down
theorem w22_21_wp283_199 : powLoop 283 ((10^21-1)/283+1) (walk 22 10 1 (283+2)) 30 151779375 302478176 302478176 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_200 w22_21_wh2_223
theorem w22_21_wo_198 : testOdd (walkStepPred 22 10 2 151779375 302478176) 1 283 = true := testOdd_one (or_right_true w22_21_wp283_199)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_224_pl : PLift (testOdd (walkStepPred 22 10 2 151779375 302478176) 101 285 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_224 : testOdd (walkStepPred 22 10 2 151779375 302478176) 101 285 = true := w22_21_wo_224_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_225_pl : PLift (testOdd (walkStepPred 22 10 2 151779375 302478176) 150 487 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_225 : testOdd (walkStepPred 22 10 2 151779375 302478176) 150 487 = true := w22_21_wo_225_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_226_pl : PLift (testOdd (walkStepPred 22 10 2 151779375 302478176) 169 787 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_226 : testOdd (walkStepPred 22 10 2 151779375 302478176) 169 787 = true := w22_21_wo_226_pl.down
theorem w22_21_wc_227 : testOdd (walkStepPred 22 10 2 151779375 302478176) 2 281 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_197 w22_21_wo_198
theorem w22_21_wc_228 : testOdd (walkStepPred 22 10 2 151779375 302478176) 103 281 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_227 w22_21_wo_224
theorem w22_21_wc_229 : testOdd (walkStepPred 22 10 2 151779375 302478176) 253 281 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_228 w22_21_wo_225
theorem w22_21_wc_230 : testOdd (walkStepPred 22 10 2 151779375 302478176) 422 281 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_229 w22_21_wo_226
theorem w22_21_ew_196 : walk 22 11 2 (223+2) 151779375 302478176 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_230
theorem w22_21_wh1_195 : (Nat.ble ((10^21-1)/223+1) 151779375 || (walk 22 11 2 (223+2)) 151779375 302478176) = true := or_right_true w22_21_ew_196
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_231_pl : PLift (powLoop 223 ((10^21-1)/223+1) (walk 22 11 2 (223+2)) 29 151779375 302478176 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_231 : powLoop 223 ((10^21-1)/223+1) (walk 22 11 2 (223+2)) 29 151779375 302478176 1350349 = true := w22_21_wh2_231_pl.down
theorem w22_21_wp223_194 : powLoop 223 ((10^21-1)/223+1) (walk 22 11 2 (223+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_195 w22_21_wh2_231
theorem w22_21_wo_193 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 223 = true := testOdd_one (or_right_true w22_21_wp223_194)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_232_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 23 225 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_232 : testOdd (walkStepPred 22 11 3 680625 1350349) 23 225 = true := w22_21_wo_232_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_237_pl : PLift (testOdd (walkStepPred 22 10 2 184449375 367294928) 32 273 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_237 : testOdd (walkStepPred 22 10 2 184449375 367294928) 32 273 = true := w22_21_wo_237_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_238_pl : PLift (testOdd (walkStepPred 22 10 2 184449375 367294928) 133 337 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_238 : testOdd (walkStepPred 22 10 2 184449375 367294928) 133 337 = true := w22_21_wo_238_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_239_pl : PLift (testOdd (walkStepPred 22 10 2 184449375 367294928) 161 603 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_239 : testOdd (walkStepPred 22 10 2 184449375 367294928) 161 603 = true := w22_21_wo_239_pl.down
theorem w22_21_wc_240 : testOdd (walkStepPred 22 10 2 184449375 367294928) 165 273 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_237 w22_21_wo_238
theorem w22_21_wc_241 : testOdd (walkStepPred 22 10 2 184449375 367294928) 326 273 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_240 w22_21_wo_239
theorem w22_21_ew_236 : walk 22 11 2 (271+2) 184449375 367294928 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_241
theorem w22_21_wh1_235 : (Nat.ble ((10^21-1)/271+1) 184449375 || (walk 22 11 2 (271+2)) 184449375 367294928) = true := or_right_true w22_21_ew_236
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_242_pl : PLift (powLoop 271 ((10^21-1)/271+1) (walk 22 11 2 (271+2)) 29 184449375 367294928 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_242 : powLoop 271 ((10^21-1)/271+1) (walk 22 11 2 (271+2)) 29 184449375 367294928 1350349 = true := w22_21_wh2_242_pl.down
theorem w22_21_wp271_234 : powLoop 271 ((10^21-1)/271+1) (walk 22 11 2 (271+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_235 w22_21_wh2_242
theorem w22_21_wo_233 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 271 = true := testOdd_one (or_right_true w22_21_wp271_234)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_243_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 2 273 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_243 : testOdd (walkStepPred 22 11 3 680625 1350349) 2 273 = true := w22_21_wo_243_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_248_pl : PLift (testOdd (walkStepPred 22 10 2 188533125 375397022) 160 279 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_248 : testOdd (walkStepPred 22 10 2 188533125 375397022) 160 279 = true := w22_21_wo_248_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_249_pl : PLift (testOdd (walkStepPred 22 10 2 188533125 375397022) 153 599 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_249 : testOdd (walkStepPred 22 10 2 188533125 375397022) 153 599 = true := w22_21_wo_249_pl.down
theorem w22_21_wc_250 : testOdd (walkStepPred 22 10 2 188533125 375397022) 313 279 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_248 w22_21_wo_249
theorem w22_21_ew_247 : walk 22 11 2 (277+2) 188533125 375397022 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_250
theorem w22_21_wh1_246 : (Nat.ble ((10^21-1)/277+1) 188533125 || (walk 22 11 2 (277+2)) 188533125 375397022) = true := or_right_true w22_21_ew_247
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wh2_251_pl : PLift (powLoop 277 ((10^21-1)/277+1) (walk 22 11 2 (277+2)) 29 188533125 375397022 1350349 = true) := ⟨by decide +kernel⟩
theorem w22_21_wh2_251 : powLoop 277 ((10^21-1)/277+1) (walk 22 11 2 (277+2)) 29 188533125 375397022 1350349 = true := w22_21_wh2_251_pl.down
theorem w22_21_wp277_245 : powLoop 277 ((10^21-1)/277+1) (walk 22 11 2 (277+2)) 30 680625 1350349 1350349 = true := powLoop_split_eq (by decide) (by decide) (by decide) w22_21_wh1_246 w22_21_wh2_251
theorem w22_21_wo_244 : testOdd (walkStepPred 22 11 3 680625 1350349) 1 277 = true := testOdd_one (or_right_true w22_21_wp277_245)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_252_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 17 279 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_252 : testOdd (walkStepPred 22 11 3 680625 1350349) 17 279 = true := w22_21_wo_252_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_253_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 9 313 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_253 : testOdd (walkStepPred 22 11 3 680625 1350349) 9 313 = true := w22_21_wo_253_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_254_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 8 331 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_254 : testOdd (walkStepPred 22 11 3 680625 1350349) 8 331 = true := w22_21_wo_254_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_255_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 97 347 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_255 : testOdd (walkStepPred 22 11 3 680625 1350349) 97 347 = true := w22_21_wo_255_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_21_wo_256_pl : PLift (testOdd (walkStepPred 22 11 3 680625 1350349) 42 541 = true) := ⟨by decide +kernel⟩
theorem w22_21_wo_256 : testOdd (walkStepPred 22 11 3 680625 1350349) 42 541 = true := w22_21_wo_256_pl.down
theorem w22_21_wc_257 : testOdd (walkStepPred 22 11 3 680625 1350349) 2 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wo_1 w22_21_wo_2
theorem w22_21_wc_258 : testOdd (walkStepPred 22 11 3 680625 1350349) 13 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_257 w22_21_wo_16
theorem w22_21_wc_259 : testOdd (walkStepPred 22 11 3 680625 1350349) 14 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_258 w22_21_wo_17
theorem w22_21_wc_260 : testOdd (walkStepPred 22 11 3 680625 1350349) 16 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_259 w22_21_wo_29
theorem w22_21_wc_261 : testOdd (walkStepPred 22 11 3 680625 1350349) 17 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_260 w22_21_wo_30
theorem w22_21_wc_262 : testOdd (walkStepPred 22 11 3 680625 1350349) 19 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_261 w22_21_wo_77
theorem w22_21_wc_263 : testOdd (walkStepPred 22 11 3 680625 1350349) 20 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_262 w22_21_wo_78
theorem w22_21_wc_264 : testOdd (walkStepPred 22 11 3 680625 1350349) 28 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_263 w22_21_wo_92
theorem w22_21_wc_265 : testOdd (walkStepPred 22 11 3 680625 1350349) 29 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_264 w22_21_wo_93
theorem w22_21_wc_266 : testOdd (walkStepPred 22 11 3 680625 1350349) 34 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_265 w22_21_wo_168
theorem w22_21_wc_267 : testOdd (walkStepPred 22 11 3 680625 1350349) 35 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_266 w22_21_wo_169
theorem w22_21_wc_268 : testOdd (walkStepPred 22 11 3 680625 1350349) 43 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_267 w22_21_wo_179
theorem w22_21_wc_269 : testOdd (walkStepPred 22 11 3 680625 1350349) 44 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_268 w22_21_wo_180
theorem w22_21_wc_270 : testOdd (walkStepPred 22 11 3 680625 1350349) 49 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_269 w22_21_wo_192
theorem w22_21_wc_271 : testOdd (walkStepPred 22 11 3 680625 1350349) 50 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_270 w22_21_wo_193
theorem w22_21_wc_272 : testOdd (walkStepPred 22 11 3 680625 1350349) 73 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_271 w22_21_wo_232
theorem w22_21_wc_273 : testOdd (walkStepPred 22 11 3 680625 1350349) 74 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_272 w22_21_wo_233
theorem w22_21_wc_274 : testOdd (walkStepPred 22 11 3 680625 1350349) 76 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_273 w22_21_wo_243
theorem w22_21_wc_275 : testOdd (walkStepPred 22 11 3 680625 1350349) 77 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_274 w22_21_wo_244
theorem w22_21_wc_276 : testOdd (walkStepPred 22 11 3 680625 1350349) 94 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_275 w22_21_wo_252
theorem w22_21_wc_277 : testOdd (walkStepPred 22 11 3 680625 1350349) 103 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_276 w22_21_wo_253
theorem w22_21_wc_278 : testOdd (walkStepPred 22 11 3 680625 1350349) 111 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_277 w22_21_wo_254
theorem w22_21_wc_279 : testOdd (walkStepPred 22 11 3 680625 1350349) 208 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_278 w22_21_wo_255
theorem w22_21_wc_280 : testOdd (walkStepPred 22 11 3 680625 1350349) 250 125 = true := testOdd_split_eq (by decide) (by decide) w22_21_wc_279 w22_21_wo_256
theorem ce_ee_21 : walk 22 12 3 13 680625 1350349 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_21_wc_280
theorem ce_eh1_20 : (Nat.ble 1000000000000000000000 680625 || (walk 22 12 3 13) 680625 1350349) = true := or_right_true ce_ee_21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_22_pl : PLift (powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 9 82355625 163514065 10153 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_22 : powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 9 82355625 163514065 10153 = true := ce_eh2_22_pl.down
theorem ce_ee_19 : powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 10 680625 1350349 10153 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_20 ce_eh2_22
theorem ce_eh1_18 : (Nat.ble 8264462809917355372 5625 || scanWalk22_11 5625 10153) = true := or_right_true ce_ee_19
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_27_wo_1_pl : PLift (testOdd (walkStepPred 22 11 3 17015625 33769099) 47 129 = true) := ⟨by decide +kernel⟩
theorem w22_27_wo_1 : testOdd (walkStepPred 22 11 3 17015625 33769099) 47 129 = true := w22_27_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_27_wo_2_pl : PLift (testOdd (walkStepPred 22 11 3 17015625 33769099) 87 223 = true) := ⟨by decide +kernel⟩
theorem w22_27_wo_2 : testOdd (walkStepPred 22 11 3 17015625 33769099) 87 223 = true := w22_27_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w22_27_wo_3_pl : PLift (testOdd (walkStepPred 22 11 3 17015625 33769099) 127 397 = true) := ⟨by decide +kernel⟩
theorem w22_27_wo_3 : testOdd (walkStepPred 22 11 3 17015625 33769099) 127 397 = true := w22_27_wo_3_pl.down
theorem w22_27_wc_4 : testOdd (walkStepPred 22 11 3 17015625 33769099) 134 129 = true := testOdd_split_eq (by decide) (by decide) w22_27_wo_1 w22_27_wo_2
theorem w22_27_wc_5 : testOdd (walkStepPred 22 11 3 17015625 33769099) 261 129 = true := testOdd_split_eq (by decide) (by decide) w22_27_wc_4 w22_27_wo_3
theorem ce_ee_27 : walk 22 12 3 13 17015625 33769099 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) w22_27_wc_5
theorem ce_eh1_26 : (Nat.ble 1000000000000000000000 17015625 || (walk 22 12 3 13) 17015625 33769099) = true := or_right_true ce_ee_27
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_28_pl : PLift (powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 9 2058890625 4089107815 253903 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_28 : powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 9 2058890625 4089107815 253903 = true := ce_eh2_28_pl.down
theorem ce_ee_25 : powLoopEven 11 1000000000000000000000 (walk 22 12 3 13) 10 17015625 33769099 253903 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_26 ce_eh2_28
theorem ce_eh1_24 : (Nat.ble 8264462809917355372 140625 || scanWalk22_11 140625 253903) = true := or_right_true ce_ee_25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ce_eh2_29_pl : PLift (powLoopEven 5 8264462809917355372 scanWalk22_11 12 3515625 6347653 13 = true) := ⟨by decide +kernel⟩
theorem ce_eh2_29 : powLoopEven 5 8264462809917355372 scanWalk22_11 12 3515625 6347653 13 = true := ce_eh2_29_pl.down
theorem ce_eh2_23 : powLoopEven 5 8264462809917355372 scanWalk22_11 13 140625 253903 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_24 ce_eh2_29
theorem ce_eh2_17 : powLoopEven 5 8264462809917355372 scanWalk22_11 14 5625 10153 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_18 ce_eh2_23
theorem cert_walk_22 : powLoopEven 5 8264462809917355372 scanWalk22_11 15 225 403 13 = true := powLoopEven_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) ce_eh1_12 ce_eh2_17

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
    (hEne2_nat : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ≠ 2)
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
  obtain ⟨hcov, hle, hbk⟩ := seed_to_cov seed27225_pl.down
  have hbase : Scaled32 gaps495 27225 := ⟨26351, hle, hcov⟩
  have hgb : ∀ z ∈ gaps495, z ≤ 22 := by decide
  have s5 := lift_powers32 (dvd_refl _) (by decide) hbase Nat.prime_five
    (small_reserve_gen hgb Nat.prime_five (hbk 5 (by decide)) (by decide)) (v5 - 2)
  have s11 := lift_powers32 (dvd_mul_right 27225 (5^(v5 - 2))) (Nat.mul_pos (by decide) (by positivity)) s5
    (by decide : Nat.Prime 11) (small_reserve_gen hgb (by decide) (hbk 11 (by decide)) (by decide)) (v11 - 2)
  have hsc0 : Scaled32 gaps495 (9 * 5^v5 * 11^v11) := by
    have e5 : 5^v5 = 25 * 5^(v5 - 2) := by rw [show (25 : ℕ) = 5^2 by decide, ← pow_add, show 2 + (v5 - 2) = v5 by omega]
    have e11 : 11^v11 = 121 * 11^(v11 - 2) := by rw [show (121 : ℕ) = 11^2 by decide, ← pow_add, show 2 + (v11 - 2) = v11 by omega]
    rw [e5, e11]; convert s11 using 1; ring
  have hfuel : 78000000000 ≤ 9 * 5^v5 * 11^v11 * 9^8 := by
    have h5p : 25 ≤ 5^v5 := by rw [show (25 : ℕ) = 5^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv5_2
    have h11p : 121 ≤ 11^v11 := by rw [show (121 : ℕ) = 11^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv11_2
    have h1 : 27225 ≤ 9 * 5^v5 * 11^v11 := by
      calc 27225 = 9 * 25 * 121 := by decide
        _ ≤ 9 * 5^v5 * 11^v11 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5p) h11p
    nlinarith [show (27225 * 9^8 : ℕ) ≥ 78000000000 by decide]
  have hok_boot : 9 * 5^v5 * 11^v11 < 78000000000 → boot27225 8 13 (9 * 5^v5 * 11^v11) (13 * powerSum 5 v5 * powerSum 11 v11) = true := by
    intro hlt
    have hm5_lt : 9 * 5 ^ (2 * (1 + (a' - 1))) < 644628100 := by
      have h11p : 121 ≤ 11^v11 := by rw [show (121 : ℕ) = 11^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv11_2
      have h1 : 9 * 5^v5 * 121 ≤ 9 * 5^v5 * 11^v11 := Nat.mul_le_mul_left _ h11p
      have he5' : 2 * (1 + (a' - 1)) = v5 := by omega
      rw [he5']; omega
    have ha_lt15 : a' - 1 < 15 := by
      by_contra! bad
      have hge : 9 * 5^32 ≤ 9 * 5^(2 * (1 + (a' - 1))) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
      exact (by norm_num : ¬ 9 * 5^32 < 644628100) (hge.trans_lt hm5_lt)
    have hmid := powLoopEven_sound (p := 5) (cap := 644628100) (M := 9) (s₀ := 13) (e0 := 1) (r := a' - 1)
      (by decide) ha_lt15 hm5_lt (by decide) (by decide) cert_boot27225
    have he5' : 2 * (1 + (a' - 1)) = v5 := by omega
    rw [he5'] at hmid
    have hc_lt10 : c' - 1 < 10 := by
      by_contra! bad
      have hge : 9 * 11^22 ≤ 9 * 5^v5 * 11^v11 := by
        have h1 : 1 ≤ 5^v5 := Nat.one_le_pow v5 5 (by decide)
        have h2 : 11^22 ≤ 11^v11 := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 9 ≤ 9 * 5^v5 := Nat.le_mul_of_pos_right 9 h1
        exact Nat.mul_le_mul h3 h2
      exact (by norm_num : ¬ 9 * 11^22 < 78000000000) (hge.trans_lt hlt)
    have he11' : 2 * (1 + (c' - 1)) = v11 := by omega
    have hres := powLoopEven_sound (p := 11) (cap := 78000000000) (M := 9 * 5^v5) (s₀ := 13 * powerSum 5 v5) (e0 := 1) (r := c' - 1)
      (by decide) hc_lt10 (by rwa [he11']) (by ring) (by rw [show powerSum 11 (2 * 1) = 133 by decide]) hmid
    rwa [he11'] at hres
  obtain ⟨u, hu, hcov_n⟩ := scale_tail_27225 hsc0 hmp hprefix le_rfl tail2 lu hfuel hok_boot hnlt_m hab_m hprim_m
  rw [← ne] at hu hcov_n
  by_cases hg : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ∈ gaps495
  · have hE22 : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) = 22 := by
      simp only [gaps495, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases h2_E with ⟨k2, hk2⟩; omega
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
      (by decide) ha_lt15 hm5_lt (by decide) (by decide) cert_walk_22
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
    have hw22 : walk 22 12 3 13 (9 * 5^v5 * 11^v11) (13 * powerSum 5 v5 * powerSum 11 v11) = true := by
      have hres := powLoopEven_sound (p := 11) (cap := 1000000000000000000000) (M := 9 * 5^v5) (s₀ := 13 * powerSum 5 v5) (e0 := 1) (r := c' - 1)
        (by decide) hc_lt10 (by rwa [he11']) (by ring) (by rw [show powerSum 11 (2 * 1) = 133 by decide]) hmid
      rwa [he11'] at hres
    have hs_gt22 : 22 < 13 * powerSum 5 v5 * powerSum 11 v11 := by
      have h5s : 1 ≤ powerSum 5 v5 := sPos (by decide) v5
      have h11s : 1 ≤ powerSum 11 v11 := sPos (by decide) v11
      have h5g : 5 < powerSum 5 v5 := by
        have hps : ∀ k, 2 ≤ k → powerSum 5 2 ≤ powerSum 5 k := by
          intro k hk; induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_lt_of_le hk with heq | hlt
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        have := hps v5 hv5_2
        have : powerSum 5 2 = 31 := by decide
        omega
      nlinarith
    have heq : 13 * powerSum 5 v5 * powerSum 11 v11 * divisorSum ((t, e) :: ys) =
        2 * (9 * 5^v5 * 11^v11 * number ((t, e) :: ys)) + 22 := by rw [← sig, ← ne]; omega
    have hmin : 3 ≤ ys.length + 1 := by simp only [List.length_cons] at len2; omega
    have hlu : ys.length + 1 ≤ 12 := by simp only [List.length_cons] at lu; omega
    exact False.elim (walk_sound hw22 hmin (by decide) hmp hs_gt22 (by decide) tail2 single2 hlu hlu hnlt_m heq)
  · exact hcov_n _ (by omega) hg

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro b q hv3 h5b hne5 h6 hn7b h11b he5 he11 hEne2 hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  have hEne2_nat : (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) ≠ 2 := by
    have hsig : (ArithmeticFunction.sigma 1 (b * q) : ℕ) = ∑ d ∈ (b * q).divisors, d := by
      simp [ArithmeticFunction.sigma_apply]
    have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
    intro h; apply hEne2; rw [hsig]; omega
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b h11b he5 he11 hEne2_nat hb hq largest bound odd abundant primitive three_n hgt4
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
