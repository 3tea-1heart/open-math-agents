import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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



def bootGen (minM mult capB : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble capB m || Nat.ble (2*m) s) ||
    (Nat.ble minM m && (Nat.ble (s + 24 * mult) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m) &&
     testRange b (min (capB/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t capB m s (bootGen minM mult capB i (t+2)))

def bootStepGen (minM mult capB i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t capB m s (bootGen minM mult capB i (t+2))

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

def powLoop2 (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k + 1, m, s, s₀ =>
    Nat.ble cap m || (f m s && powLoop2 p cap f k (m * (p * p)) (s * (p * p) + s₀ * (p + 1)) s₀)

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

theorem powLoop2_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * (p * p) = m1) (hs : s * (p * p) + s₀ * (p + 1) = s1)
    (h1 : (Nat.ble cap m || f m s) = true)
    (h2 : powLoop2 p cap f k m1 s1 s₀ = true) :
    powLoop2 p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs
  rw [powLoop2]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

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

theorem bootGen_from_testOdd {minM mult capB i b m s count start : ℕ}
    (hpre : (Nat.ble minM m && (Nat.ble (s + 24 * mult) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (capB/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepGen minM mult capB i m s) count start = true) :
    bootGen minM mult capB (i + 1) b m s = true := by
  have hr : testRange b (min (capB/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t capB m s (bootGen minM mult capB i (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold bootGen; rw [hpre, hr]; simp

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k minRem m s) count start = true) :
    walk z (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold walk step; dsimp only; rw [hhead, hr]; simp

def scanBoot_p17 (m s : ℕ) : Bool := powers 17 71000000000 m s (bootGen 3825 5 71000000000 8 19)
def scanWalkE_p17_2 (m s : ℕ) : Bool := powers 17 1000000000000000000000 m s (walk 2 12 3 19)
def scanBoot_p19 (m s : ℕ) : Bool := powers 19 71000000000 m s (bootGen 4275 5 71000000000 8 21)
def scanWalkE_p19_2 (m s : ℕ) : Bool := powers 19 1000000000000000000000 m s (walk 2 12 4 21)
def scanBoot_p23 (m s : ℕ) : Bool := powers 23 71000000000 m s (bootGen 5175 5 71000000000 8 25)
def scanWalkE_p23_2 (m s : ℕ) : Bool := powers 23 1000000000000000000000 m s (walk 2 12 4 25)
def scanWalkE_p23_22 (m s : ℕ) : Bool := powers 23 1000000000000000000000 m s (walk 22 12 4 25)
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



theorem powLoop2_sound {p cap k M s₀ e0 r m0 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 0 < p) (hr : r < k) (ub : M * p ^ (e0 + 2 * r) < cap)
    (hm0 : M * p ^ e0 = m0) (hs1 : s₀ * powerSum p e0 = s1)
    (ok : powLoop2 p cap f k m0 s1 s₀ = true) :
    f (M * p ^ (e0 + 2 * r)) (s₀ * powerSum p (e0 + 2 * r)) = true := by
  subst hm0; subst hs1
  induction k generalizing e0 r with
  | zero => omega
  | succ k ih =>
    simp only [powLoop2, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have hle : M * p ^ e0 ≤ M * p ^ (e0 + 2 * r) :=
      Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp (by omega))
    have hok := ok.resolve_left (by omega)
    rcases r with _ | r
    · simpa only [Nat.mul_zero, Nat.add_zero] using hok.1
    · have hm_step : M * p ^ e0 * (p * p) = M * p ^ (e0 + 2) := by rw [pow_add]; ring
      have hs_step : s₀ * powerSum p e0 * (p * p) + s₀ * (p + 1) = s₀ * powerSum p (e0 + 2) := by
        rw [show e0 + 2 = (e0 + 1) + 1 by omega, powerSum_succ_mul, powerSum_succ_mul]; ring
      have harg : e0 + 2 + 2 * r = e0 + 2 * (r + 1) := by omega
      have hok2 := hok.2
      rw [hm_step, hs_step] at hok2
      have hres := ih (e0 := e0 + 2) (r := r) (by omega) (by rwa [harg]) hok2
      rwa [harg] at hres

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
          rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]; ring
        rw [hm_eq, hs_eq] at hres; exact hres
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
          simp only [Nat.add_sub_cancel]; rw [powerSum_succ_mul p r, pow_succ]; ring
    have he1 : e - 1 + 1 = e := by omega
    calc s * (p + 1) * p ^ (e - 1) + s * powerSum p (e - 1 - 1)
        = s * ((p + 1) * p ^ (e - 1) + powerSum p (e - 1 - 1)) := by ring
      _ = s * powerSum p (e - 1 + 1) := by rw [hkey (e - 1) h1]
      _ = s * powerSum p e := by rw [he1]
  rw [hm_eq, hs_eq] at hres; exact hres

theorem powerSum_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum_succ_mul, add_mul, one_mul, pow_succ]
    have h1 : p * powerSum p e * (p - 1) = p * (powerSum p e * (p - 1)) := by ring
    have h2 : p * (powerSum p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have : powerSum p e * (p - 1) + 1 ≤ p * p ^ e := ih
      nlinarith
    have h3 : p * (p * p ^ e) = p * (p ^ e * p) := by ring
    omega

theorem tailFits_mono {a b : ℕ} {xs : Coordinates} (hab : a ≤ b) (h : TailFits b xs) : TailFits a xs := by
  cases xs with
  | nil => trivial
  | cons x rest => exact ⟨hab.trans h.1, h.2⟩

theorem tail_ratio_bound {B : ℕ} (hB : 2 ≤ B) {xs : Coordinates} (fit : TailFits B xs) :
    divisorSum xs * (B - 1) ^ xs.length ≤ number xs * B ^ xs.length := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hBq, _, hqp, _, _, tl⟩ := fit
    have hq2 : 2 ≤ q := hqp.two_le
    have hstep : powerSum q e * (B - 1) ≤ q ^ e * B := by
      have hlt := powerSum_mul_pred_lt hq2 e
      have hcross : (B - 1) * q ≤ B * (q - 1) := by
        have h1 : B * (q - 1) + B = B * q := by
          rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right B (by omega))
        have h2 : (B - 1) * q + q = B * q := by
          rw [Nat.mul_sub_right_distrib, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left q (by omega))
        omega
      have hmul : powerSum q e * ((B - 1) * q) ≤ powerSum q e * (B * (q - 1)) := Nat.mul_le_mul_left _ hcross
      have hmul2 : powerSum q e * (B * (q - 1)) = B * (powerSum q e * (q - 1)) := by ring
      have hmul3 : B * (powerSum q e * (q - 1)) ≤ B * (q * q ^ e) := Nat.mul_le_mul_left B hlt.le
      have hmul4 : powerSum q e * (B - 1) * q ≤ q ^ e * B * q := by nlinarith
      exact Nat.le_of_mul_le_mul_right hmul4 (by omega)
    have htl := ih (tailFits_mono (by omega : B ≤ q + 2) tl)
    have hds : divisorSum ((q, e) :: xs) = powerSum q e * divisorSum xs := rfl
    rw [hds, number_cons, List.length_cons, pow_succ, pow_succ]
    calc powerSum q e * divisorSum xs * ((B - 1) ^ xs.length * (B - 1))
        = (powerSum q e * (B - 1)) * (divisorSum xs * (B - 1) ^ xs.length) := by ring
      _ ≤ (q ^ e * B) * (number xs * B ^ xs.length) := Nat.mul_le_mul hstep htl
      _ = q ^ e * number xs * (B ^ xs.length * B) := by ring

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
  ∀ p ∈ prs, bankOK32 ((L ++ D).take 16) base p

private instance (gaps : List ℕ) (base g k n last : ℕ) (L D prs : List ℕ) :
    Decidable (seedCheck32 gaps base g k n last L D prs) := by
  unfold seedCheck32; infer_instance

private theorem seed_to_cov {gaps : List ℕ} {base g k n last : ℕ} {L D prs : List ℕ}
    (h : seedCheck32 gaps base g k n last L D prs) :
    (∀ z ∈ gaps, z ≤ g) ∧ Covers32 gaps base.properDivisors n ∧ 2 * base ≤ 3 * n ∧ ∀ p ∈ prs, bankOK32 ((L ++ D).take 16) base p := by
  obtain ⟨gb, nod, ld, cov, gr, le, bk⟩ := h
  refine ⟨gb, enlarge32 gb (fun d hd => by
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

def noRun (gaps : List ℕ) (r : ℕ) : Bool :=
  gaps.all fun x => (List.range (r + 1)).any fun j => decide (j ≤ x ∧ x - j ∉ gaps)

private theorem large_reserve_run {gaps : List ℕ} {g v_lo r_len mult p B : ℕ}
    (sc : Scaled32 gaps B) (hgb : ∀ z ∈ gaps, z ≤ g) (hnr : noRun gaps r_len = true)
    (hp : p.Prime) (hvlo : g < v_lo * p) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (size : mult * p ≤ B) (nd : ¬ p ∣ B) : Reserve32 gaps B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hnp : (v_lo + r_len + 1) * p ≤ n := by nlinarith
  have hzp : (v_lo + r_len + 1) * p < z := by nlinarith
  have hdiv : v_lo + r_len + 1 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr hzp.le
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  let y := z / p - v_lo
  have hy_ge : r_len ≤ y := by dsimp only [y]; omega
  have hex : ∃ j ≤ r_len, y - j ∉ gaps := by
    by_cases hy : y ∈ gaps
    · have hall := List.all_eq_true.mp hnr y hy
      obtain ⟨j, hj_mem, hj_ok⟩ := List.any_eq_true.mp hall
      simp only [List.mem_range, decide_eq_true_eq] at hj_mem hj_ok
      exact ⟨j, by omega, hj_ok.2⟩
    · exact ⟨0, Nat.zero_le _, by simpa using hy⟩
  obtain ⟨j, hj_le, hyj_ng⟩ := hex
  have hv_le : v_lo + j ≤ z / p := by omega
  have hsub_eq : z / p - (v_lo + j) = y - j := by dsimp only [y]; omega
  have hs_ng : z % p + (v_lo + j) * p ∉ gaps := by
    intro hg
    have := hgb _ hg
    have : v_lo * p ≤ (v_lo + j) * p := Nat.mul_le_mul_right p (Nat.le_add_right v_lo j)
    omega
  have hs_le : z % p + (v_lo + j) * p ≤ n := by
    have : (v_lo + j) * p + p ≤ (v_lo + r_len + 1) * p := by
      have h1 : v_lo + j + 1 ≤ v_lo + r_len + 1 := by omega
      calc (v_lo + j) * p + p = (v_lo + j + 1) * p := by ring
        _ ≤ (v_lo + r_len + 1) * p := Nat.mul_le_mul_right p h1
    omega
  obtain ⟨T, hT, eT⟩ := cov (z % p + (v_lo + j) * p) hs_le hs_ng
  exact ⟨v_lo + j, hv_le, hsub_eq ▸ hyj_ng, T, hT, hnd T hT, eT⟩

theorem bootGen_bound {minM mult capB b m s i : ℕ} (ok : bootGen minM mult capB i b m s = true) (df : s < 2 * m) (h : m < capB) :
    minM ≤ m ∧ (s + 24 * mult ≤ 2 * m ∨ mult * ceiling m (s / (2 * m - s) + 1 + 1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootGen] at ok
  | succ i =>
    simp only [bootGen, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootGen_extend {minM mult capB b m s i t e : ℕ} (ok : bootGen minM mult capB i b m s = true) (df : s < 2 * m)
    (h : m < capB) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (hcap_le : capB ≤ 10^21) (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) 12) (le : m * t ^ e < capB) :
    bootGen minM mult capB (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [bootGen] at ok
  | succ i =>
    simp only [bootGen, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ capB / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp hcap_le le (v.resolve_left nt)

theorem widthGen {minM mult capB m s t e b i : ℕ} {xs : Coordinates}
    (hmult_pos : 0 < mult) (hcap : mult * 10^21 ≤ capB * capB) (hminM : minM ≤ capB)
    (ok : m < capB → bootGen minM mult capB i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ 12) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : minM ≤ m ∧ mult * t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < capB
    · exact (bootGen_bound (ok h) df h).1
    · omega
  refine ⟨low, ?_⟩
  by_contra! bad
  have h : m < capB := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have h1 : capB ≤ mult * number ((t, e) :: xs) :=
      big.trans (bad.le.trans (Nat.mul_le_mul_left mult t1))
    have h2 : capB * capB ≤ m * (mult * number ((t, e) :: xs)) := Nat.mul_le_mul big h1
    have h3 : m * (mult * number ((t, e) :: xs)) = mult * (m * number ((t, e) :: xs)) := by ring
    have h4 : mult * (m * number ((t, e) :: xs)) < mult * 10^21 := Nat.mul_lt_mul_of_pos_left nlt hmult_pos
    omega
  rcases (bootGen_bound (ok h) df h).2 with bound | hceil
  · have d : 24 * mult ≤ 2 * m - s := by omega
    have hdt : 24 * mult * t ≤ t * (2 * m - s) := by
      rw [mul_comm t]; exact Nat.mul_le_mul_right t d
    have h2m : 2 * m * (xs.length + 1) ≤ 2 * m * 12 := Nat.mul_le_mul_left (2 * m) len
    nlinarith only [slope', bad, hdt, h2m]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s / (2 * m - s) + 1 + 1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail_gen {gaps : List ℕ} {g v_lo r_len minM mult capB : ℕ} {xs : Coordinates} {b m s i : ℕ}
    (hgb : ∀ z ∈ gaps, z ≤ g) (hnr : noRun gaps r_len = true)
    (hvlo : g < v_lo * b) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (hcap : mult * 10^21 ≤ capB * capB) (hcap_le : capB ≤ 10^21) (hminM : minM ≤ capB)
    (sc : Scaled32 gaps m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 12)
    (fuel : capB ≤ m * 9 ^ i) (ok : m < capB → bootGen minM mult capB i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : Scaled32 gaps (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := widthGen (by omega) hcap hminM ok df fit len nlt ab
    have hvlo_t : g < v_lo * t := lt_of_lt_of_le hvlo (Nat.mul_le_mul_left v_lo bt)
    have bank := large_reserve_run sc hgb hnr tp hvlo_t hmult w.2 (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers32 (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : capB ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < capB → bootGen minM mult capB (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootGen_extend (ok h) df h mp bt tp ep (by omega) hcap_le ceilingLim sm
    have hvlo_next : g < v_lo * (t + 2) := lt_of_lt_of_le hvlo_t (Nat.mul_le_mul_left v_lo (by omega))
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih hvlo_next st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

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

theorem cofactor_facts_45 {n v5 : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) (_hv5 : 1 ≤ v5) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: xs) :
    n = 9 * 5^v5 * number xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, v5) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 9 * 5^v5 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * number xs) = 9 * 5 ^ v5 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 5 v5 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 v5 * divisorSum xs) =
      ∑ d ∈ (3^2 * (5^v5 * number xs)).divisors, d at h
    have hn' : 3^2 * (5^v5 * number xs) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide] at h
    linarith [show 13 * (powerSum 5 v5 * divisorSum xs) = 13 * powerSum 5 v5 * divisorSum xs by ring]
  let M := number ((5, v5) :: xs)
  let S := divisorSum ((5, v5) :: xs)
  have hM_eq : M = 5^v5 * number xs := by dsimp [M, number_cons]
  have hS_eq : S = powerSum 5 v5 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons]
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, v5) :: xs)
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

private def gaps_p17 : List ℕ := [2, 7, 11]
private def seed_p17_pl : PLift (seedCheck32 gaps_p17 3825 11 38 3417 17 [1, 3, 5, 9, 15, 17] [25, 45, 51, 75, 85, 153, 225, 255, 425, 765, 1275] [5, 17]) := ⟨by decide +kernel⟩
private def norun_p17_pl : PLift (noRun gaps_p17 1 = true) := ⟨by decide +kernel⟩
private def gaps_p19 : List ℕ := [2, 7, 11]
private def seed_p19_pl : PLift (seedCheck32 gaps_p19 4275 11 65 3773 25 [1, 3, 5, 9, 15, 19, 25] [45, 57, 75, 95, 171, 225, 285, 475, 855, 1425] [5, 19]) := ⟨by decide +kernel⟩
private def norun_p19_pl : PLift (noRun gaps_p19 1 = true) := ⟨by decide +kernel⟩
private def gaps_p23 : List ℕ := [2, 7, 11, 22]
private def seed_p23_pl : PLift (seedCheck32 gaps_p23 5175 22 103 4474 45 [1, 3, 5, 9, 15, 23, 25, 45] [69, 75, 115, 207, 225, 345, 575, 1035, 1725] [5, 23]) := ⟨by decide +kernel⟩
private def norun_p23_pl : PLift (noRun gaps_p23 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_9_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 293 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_9 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 293 21 = true := bg_o_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_10_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 60 607 = true) := ⟨by decide +kernel⟩
theorem bg_o_10 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 60 607 = true := bg_o_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_11_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 521 727 = true) := ⟨by decide +kernel⟩
theorem bg_o_11 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 521 727 = true := bg_o_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_12_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 194 1769 = true) := ⟨by decide +kernel⟩
theorem bg_o_12 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 194 1769 = true := bg_o_12_pl.down
theorem bg_c_13 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 353 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_9 bg_o_10
theorem bg_c_14 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 874 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_13 bg_o_11
theorem bg_c_15 : testOdd (bootStepGen 3825 5 71000000000 6 72675 145080) 1068 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_14 bg_o_12
theorem bg_eb_8 : bootGen 3825 5 71000000000 7 21 72675 145080 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_15
theorem bg_h1_7 : (Nat.ble 71000000000 72675 || (bootGen 3825 5 71000000000 7 (19+2)) 72675 145080) = true := or_right_true bg_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_16_pl : PLift (powLoop 19 71000000000 (bootGen 3825 5 71000000000 7 (19+2)) 29 72675 145080 7254 = true) := ⟨by decide +kernel⟩
theorem bg_h2_16 : powLoop 19 71000000000 (bootGen 3825 5 71000000000 7 (19+2)) 29 72675 145080 7254 = true := bg_h2_16_pl.down
theorem bg_p19_6 : powLoop 19 71000000000 (bootGen 3825 5 71000000000 7 (19+2)) 30 3825 7254 7254 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_7 bg_h2_16
theorem bg_o_5 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 19 = true := testOdd_one (or_right_true bg_p19_6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_17_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_17 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 21 = true := bg_o_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_22_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 41 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_22 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 41 25 = true := bg_o_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_23_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 25 107 = true) := ⟨by decide +kernel⟩
theorem bg_o_23 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 25 107 = true := bg_o_23_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_24_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 90 157 = true) := ⟨by decide +kernel⟩
theorem bg_o_24 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 90 157 = true := bg_o_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_25_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 69 337 = true) := ⟨by decide +kernel⟩
theorem bg_o_25 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 69 337 = true := bg_o_25_pl.down
theorem bg_c_26 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 66 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_22 bg_o_23
theorem bg_c_27 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 156 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_26 bg_o_24
theorem bg_c_28 : testOdd (bootStepGen 3825 5 71000000000 6 87975 174096) 225 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_27 bg_o_25
theorem bg_eb_21 : bootGen 3825 5 71000000000 7 25 87975 174096 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_28
theorem bg_h1_20 : (Nat.ble 71000000000 87975 || (bootGen 3825 5 71000000000 7 (23+2)) 87975 174096) = true := or_right_true bg_eb_21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_29_pl : PLift (powLoop 23 71000000000 (bootGen 3825 5 71000000000 7 (23+2)) 29 87975 174096 7254 = true) := ⟨by decide +kernel⟩
theorem bg_h2_29 : powLoop 23 71000000000 (bootGen 3825 5 71000000000 7 (23+2)) 29 87975 174096 7254 = true := bg_h2_29_pl.down
theorem bg_p23_19 : powLoop 23 71000000000 (bootGen 3825 5 71000000000 7 (23+2)) 30 3825 7254 7254 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_20 bg_h2_29
theorem bg_o_18 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 23 = true := testOdd_one (or_right_true bg_p23_19)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_30_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_30 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 25 = true := bg_o_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_35_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 110925 217620) 30 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_35 : testOdd (bootStepGen 3825 5 71000000000 6 110925 217620) 30 31 = true := bg_o_35_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_36_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 110925 217620) 114 91 = true) := ⟨by decide +kernel⟩
theorem bg_o_36 : testOdd (bootStepGen 3825 5 71000000000 6 110925 217620) 114 91 = true := bg_o_36_pl.down
theorem bg_c_37 : testOdd (bootStepGen 3825 5 71000000000 6 110925 217620) 144 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_35 bg_o_36
theorem bg_eb_34 : bootGen 3825 5 71000000000 7 31 110925 217620 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_37
theorem bg_h1_33 : (Nat.ble 71000000000 110925 || (bootGen 3825 5 71000000000 7 (29+2)) 110925 217620) = true := or_right_true bg_eb_34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_38_pl : PLift (powLoop 29 71000000000 (bootGen 3825 5 71000000000 7 (29+2)) 29 110925 217620 7254 = true) := ⟨by decide +kernel⟩
theorem bg_h2_38 : powLoop 29 71000000000 (bootGen 3825 5 71000000000 7 (29+2)) 29 110925 217620 7254 = true := bg_h2_38_pl.down
theorem bg_p29_32 : powLoop 29 71000000000 (bootGen 3825 5 71000000000 7 (29+2)) 30 3825 7254 7254 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_33 bg_h2_38
theorem bg_o_31 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 29 = true := testOdd_one (or_right_true bg_p29_32)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_43_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 118575 232128) 15 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_43 : testOdd (bootStepGen 3825 5 71000000000 6 118575 232128) 15 33 = true := bg_o_43_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_44_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 118575 232128) 113 63 = true) := ⟨by decide +kernel⟩
theorem bg_o_44 : testOdd (bootStepGen 3825 5 71000000000 6 118575 232128) 113 63 = true := bg_o_44_pl.down
theorem bg_c_45 : testOdd (bootStepGen 3825 5 71000000000 6 118575 232128) 128 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_43 bg_o_44
theorem bg_eb_42 : bootGen 3825 5 71000000000 7 33 118575 232128 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_45
theorem bg_h1_41 : (Nat.ble 71000000000 118575 || (bootGen 3825 5 71000000000 7 (31+2)) 118575 232128) = true := or_right_true bg_eb_42
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_46_pl : PLift (powLoop 31 71000000000 (bootGen 3825 5 71000000000 7 (31+2)) 29 118575 232128 7254 = true) := ⟨by decide +kernel⟩
theorem bg_h2_46 : powLoop 31 71000000000 (bootGen 3825 5 71000000000 7 (31+2)) 29 118575 232128 7254 = true := bg_h2_46_pl.down
theorem bg_p31_40 : powLoop 31 71000000000 (bootGen 3825 5 71000000000 7 (31+2)) 30 3825 7254 7254 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_41 bg_h2_46
theorem bg_o_39 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 31 = true := testOdd_one (or_right_true bg_p31_40)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_47_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_47 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 33 = true := bg_o_47_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_52_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 141525 275652) 62 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_52 : testOdd (bootStepGen 3825 5 71000000000 6 141525 275652) 62 39 = true := bg_o_52_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_53_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 141525 275652) 36 163 = true) := ⟨by decide +kernel⟩
theorem bg_o_53 : testOdd (bootStepGen 3825 5 71000000000 6 141525 275652) 36 163 = true := bg_o_53_pl.down
theorem bg_c_54 : testOdd (bootStepGen 3825 5 71000000000 6 141525 275652) 98 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_52 bg_o_53
theorem bg_eb_51 : bootGen 3825 5 71000000000 7 39 141525 275652 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_54
theorem bg_h1_50 : (Nat.ble 71000000000 141525 || (bootGen 3825 5 71000000000 7 (37+2)) 141525 275652) = true := or_right_true bg_eb_51
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_55_pl : PLift (powLoop 37 71000000000 (bootGen 3825 5 71000000000 7 (37+2)) 29 141525 275652 7254 = true) := ⟨by decide +kernel⟩
theorem bg_h2_55 : powLoop 37 71000000000 (bootGen 3825 5 71000000000 7 (37+2)) 29 141525 275652 7254 = true := bg_h2_55_pl.down
theorem bg_p37_49 : powLoop 37 71000000000 (bootGen 3825 5 71000000000 7 (37+2)) 30 3825 7254 7254 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_50 bg_h2_55
theorem bg_o_48 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 1 37 = true := testOdd_one (or_right_true bg_p37_49)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_56_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_56 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 39 = true := bg_o_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_57_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_57 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 43 = true := bg_o_57_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_58_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 3 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_58 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 3 47 = true := bg_o_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_59_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 7 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_59 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 7 53 = true := bg_o_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_60_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 11 67 = true) := ⟨by decide +kernel⟩
theorem bg_o_60 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 11 67 = true := bg_o_60_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_61_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 36 89 = true) := ⟨by decide +kernel⟩
theorem bg_o_61 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 36 89 = true := bg_o_61_pl.down
theorem bg_c_62 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 2 19 = true := testOdd_split_eq (by decide) (by decide) bg_o_5 bg_o_17
theorem bg_c_63 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 3 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_62 bg_o_18
theorem bg_c_64 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 5 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_63 bg_o_30
theorem bg_c_65 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 6 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_64 bg_o_31
theorem bg_c_66 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 7 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_65 bg_o_39
theorem bg_c_67 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 9 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_66 bg_o_47
theorem bg_c_68 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 10 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_67 bg_o_48
theorem bg_c_69 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 12 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_68 bg_o_56
theorem bg_c_70 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 14 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_69 bg_o_57
theorem bg_c_71 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 17 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_70 bg_o_58
theorem bg_c_72 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 24 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_71 bg_o_59
theorem bg_c_73 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 35 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_72 bg_o_60
theorem bg_c_74 : testOdd (bootStepGen 3825 5 71000000000 7 3825 7254) 71 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_73 bg_o_61
theorem pl_eb_4 : bootGen 3825 5 71000000000 8 19 3825 7254 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_74
theorem pl_h1_3 : (Nat.ble 71000000000 3825 || (bootGen 3825 5 71000000000 8 19) 3825 7254) = true := or_right_true pl_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_78_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 6 19 = true) := ⟨by decide +kernel⟩
theorem bg_o_78 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 6 19 = true := bg_o_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_79_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 3 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_79 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 3 31 = true := bg_o_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_80_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 2 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_80 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 2 37 = true := bg_o_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_81_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 1 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_81 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 1 41 = true := bg_o_81_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_82_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 3 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_82 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 3 43 = true := bg_o_82_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_83_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 9 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_83 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 9 49 = true := bg_o_83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_84_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 40 67 = true) := ⟨by decide +kernel⟩
theorem bg_o_84 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 40 67 = true := bg_o_84_pl.down
theorem bg_c_85 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 9 19 = true := testOdd_split_eq (by decide) (by decide) bg_o_78 bg_o_79
theorem bg_c_86 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 11 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_85 bg_o_80
theorem bg_c_87 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 12 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_86 bg_o_81
theorem bg_c_88 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 15 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_87 bg_o_82
theorem bg_c_89 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 24 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_88 bg_o_83
theorem bg_c_90 : testOdd (bootStepGen 3825 5 71000000000 7 65025 123721) 64 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_89 bg_o_84
theorem pl_eb_77 : bootGen 3825 5 71000000000 8 19 65025 123721 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_90
theorem pl_h1_76 : (Nat.ble 71000000000 65025 || (bootGen 3825 5 71000000000 8 19) 65025 123721) = true := or_right_true pl_eb_77
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_91_pl : PLift (powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 28 65025 123721 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_91 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 28 65025 123721 403 = true := pl_h2_91_pl.down
theorem pl_h2_75 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 29 3825 7254 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_76 pl_h2_91
theorem pl_eb_2 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_3 pl_h2_75
theorem pl_h1_1 : (Nat.ble 71000000000 225 || scanBoot_p17 225 403) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_97_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 5 19 = true) := ⟨by decide +kernel⟩
theorem bg_o_97 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 5 19 = true := bg_o_97_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_102_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 554625 1095120) 53 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_102 : testOdd (bootStepGen 3825 5 71000000000 6 554625 1095120) 53 31 = true := bg_o_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_103_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 554625 1095120) 129 137 = true) := ⟨by decide +kernel⟩
theorem bg_o_103 : testOdd (bootStepGen 3825 5 71000000000 6 554625 1095120) 129 137 = true := bg_o_103_pl.down
theorem bg_c_104 : testOdd (bootStepGen 3825 5 71000000000 6 554625 1095120) 182 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_102 bg_o_103
theorem bg_eb_101 : bootGen 3825 5 71000000000 7 31 554625 1095120 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_104
theorem bg_h1_100 : (Nat.ble 71000000000 554625 || (bootGen 3825 5 71000000000 7 (29+2)) 554625 1095120) = true := or_right_true bg_eb_101
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_105_pl : PLift (powLoop 29 71000000000 (bootGen 3825 5 71000000000 7 (29+2)) 29 554625 1095120 36504 = true) := ⟨by decide +kernel⟩
theorem bg_h2_105 : powLoop 29 71000000000 (bootGen 3825 5 71000000000 7 (29+2)) 29 554625 1095120 36504 = true := bg_h2_105_pl.down
theorem bg_p29_99 : powLoop 29 71000000000 (bootGen 3825 5 71000000000 7 (29+2)) 30 19125 36504 36504 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_100 bg_h2_105
theorem bg_o_98 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 29 = true := testOdd_one (or_right_true bg_p29_99)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_110_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 592875 1168128) 38 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_110 : testOdd (bootStepGen 3825 5 71000000000 6 592875 1168128) 38 33 = true := bg_o_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_111_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 592875 1168128) 150 109 = true) := ⟨by decide +kernel⟩
theorem bg_o_111 : testOdd (bootStepGen 3825 5 71000000000 6 592875 1168128) 150 109 = true := bg_o_111_pl.down
theorem bg_c_112 : testOdd (bootStepGen 3825 5 71000000000 6 592875 1168128) 188 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_110 bg_o_111
theorem bg_eb_109 : bootGen 3825 5 71000000000 7 33 592875 1168128 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_112
theorem bg_h1_108 : (Nat.ble 71000000000 592875 || (bootGen 3825 5 71000000000 7 (31+2)) 592875 1168128) = true := or_right_true bg_eb_109
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_113_pl : PLift (powLoop 31 71000000000 (bootGen 3825 5 71000000000 7 (31+2)) 29 592875 1168128 36504 = true) := ⟨by decide +kernel⟩
theorem bg_h2_113 : powLoop 31 71000000000 (bootGen 3825 5 71000000000 7 (31+2)) 29 592875 1168128 36504 = true := bg_h2_113_pl.down
theorem bg_p31_107 : powLoop 31 71000000000 (bootGen 3825 5 71000000000 7 (31+2)) 30 19125 36504 36504 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_108 bg_h2_113
theorem bg_o_106 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 31 = true := testOdd_one (or_right_true bg_p31_107)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_114_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 2 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_114 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 2 33 = true := bg_o_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_119_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 707625 1387152) 70 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_119 : testOdd (bootStepGen 3825 5 71000000000 6 707625 1387152) 70 39 = true := bg_o_119_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_120_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 707625 1387152) 64 179 = true) := ⟨by decide +kernel⟩
theorem bg_o_120 : testOdd (bootStepGen 3825 5 71000000000 6 707625 1387152) 64 179 = true := bg_o_120_pl.down
theorem bg_c_121 : testOdd (bootStepGen 3825 5 71000000000 6 707625 1387152) 134 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_119 bg_o_120
theorem bg_eb_118 : bootGen 3825 5 71000000000 7 39 707625 1387152 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_121
theorem bg_h1_117 : (Nat.ble 71000000000 707625 || (bootGen 3825 5 71000000000 7 (37+2)) 707625 1387152) = true := or_right_true bg_eb_118
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_122_pl : PLift (powLoop 37 71000000000 (bootGen 3825 5 71000000000 7 (37+2)) 29 707625 1387152 36504 = true) := ⟨by decide +kernel⟩
theorem bg_h2_122 : powLoop 37 71000000000 (bootGen 3825 5 71000000000 7 (37+2)) 29 707625 1387152 36504 = true := bg_h2_122_pl.down
theorem bg_p37_116 : powLoop 37 71000000000 (bootGen 3825 5 71000000000 7 (37+2)) 30 19125 36504 36504 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_117 bg_h2_122
theorem bg_o_115 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 37 = true := testOdd_one (or_right_true bg_p37_116)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_123_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_123 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 39 = true := bg_o_123_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_128_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 784125 1533168) 74 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_128 : testOdd (bootStepGen 3825 5 71000000000 6 784125 1533168) 74 43 = true := bg_o_128_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_129_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 6 784125 1533168) 40 191 = true) := ⟨by decide +kernel⟩
theorem bg_o_129 : testOdd (bootStepGen 3825 5 71000000000 6 784125 1533168) 40 191 = true := bg_o_129_pl.down
theorem bg_c_130 : testOdd (bootStepGen 3825 5 71000000000 6 784125 1533168) 114 43 = true := testOdd_split_eq (by decide) (by decide) bg_o_128 bg_o_129
theorem bg_eb_127 : bootGen 3825 5 71000000000 7 43 784125 1533168 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_130
theorem bg_h1_126 : (Nat.ble 71000000000 784125 || (bootGen 3825 5 71000000000 7 (41+2)) 784125 1533168) = true := or_right_true bg_eb_127
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_131_pl : PLift (powLoop 41 71000000000 (bootGen 3825 5 71000000000 7 (41+2)) 29 784125 1533168 36504 = true) := ⟨by decide +kernel⟩
theorem bg_h2_131 : powLoop 41 71000000000 (bootGen 3825 5 71000000000 7 (41+2)) 29 784125 1533168 36504 = true := bg_h2_131_pl.down
theorem bg_p41_125 : powLoop 41 71000000000 (bootGen 3825 5 71000000000 7 (41+2)) 30 19125 36504 36504 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_126 bg_h2_131
theorem bg_o_124 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 41 = true := testOdd_one (or_right_true bg_p41_125)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_132_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 2 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_132 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 2 43 = true := bg_o_132_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_133_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_133 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 1 47 = true := bg_o_133_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_134_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 2 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_134 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 2 49 = true := bg_o_134_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_135_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 4 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_135 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 4 53 = true := bg_o_135_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_136_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 8 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_136 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 8 61 = true := bg_o_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_137_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 39 77 = true) := ⟨by decide +kernel⟩
theorem bg_o_137 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 39 77 = true := bg_o_137_pl.down
theorem bg_c_138 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 6 19 = true := testOdd_split_eq (by decide) (by decide) bg_o_97 bg_o_98
theorem bg_c_139 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 7 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_138 bg_o_106
theorem bg_c_140 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 9 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_139 bg_o_114
theorem bg_c_141 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 10 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_140 bg_o_115
theorem bg_c_142 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 11 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_141 bg_o_123
theorem bg_c_143 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 12 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_142 bg_o_124
theorem bg_c_144 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 14 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_143 bg_o_132
theorem bg_c_145 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 15 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_144 bg_o_133
theorem bg_c_146 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 17 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_145 bg_o_134
theorem bg_c_147 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 21 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_146 bg_o_135
theorem bg_c_148 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 29 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_147 bg_o_136
theorem bg_c_149 : testOdd (bootStepGen 3825 5 71000000000 7 19125 36504) 68 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_148 bg_o_137
theorem pl_eb_96 : bootGen 3825 5 71000000000 8 19 19125 36504 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_149
theorem pl_h1_95 : (Nat.ble 71000000000 19125 || (bootGen 3825 5 71000000000 8 19) 19125 36504) = true := or_right_true pl_eb_96
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_151_pl : PLift ((Nat.ble 71000000000 325125 || (bootGen 3825 5 71000000000 8 19) 325125 622596) = true) := ⟨by decide +kernel⟩
theorem pl_h1_151 : (Nat.ble 71000000000 325125 || (bootGen 3825 5 71000000000 8 19) 325125 622596) = true := pl_h1_151_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_152_pl : PLift (powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 28 325125 622596 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_152 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 28 325125 622596 2028 = true := pl_h2_152_pl.down
theorem pl_h2_150 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 29 19125 36504 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_151 pl_h2_152
theorem pl_eb_94 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_95 pl_h2_150
theorem pl_h1_93 : (Nat.ble 71000000000 1125 || scanBoot_p17 1125 2028) = true := or_right_true pl_eb_94
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_158_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 9 19 = true) := ⟨by decide +kernel⟩
theorem bg_o_158 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 9 19 = true := bg_o_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_159_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 5 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_159 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 5 37 = true := bg_o_159_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_160_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 15 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_160 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 15 47 = true := bg_o_160_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_161_pl : PLift (testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 42 77 = true) := ⟨by decide +kernel⟩
theorem bg_o_161 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 42 77 = true := bg_o_161_pl.down
theorem bg_c_162 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 14 19 = true := testOdd_split_eq (by decide) (by decide) bg_o_158 bg_o_159
theorem bg_c_163 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 29 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_162 bg_o_160
theorem bg_c_164 : testOdd (bootStepGen 3825 5 71000000000 7 95625 182754) 71 19 = true := testOdd_split_eq (by decide) (by decide) bg_c_163 bg_o_161
theorem pl_eb_157 : bootGen 3825 5 71000000000 8 19 95625 182754 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_164
theorem pl_h1_156 : (Nat.ble 71000000000 95625 || (bootGen 3825 5 71000000000 8 19) 95625 182754) = true := or_right_true pl_eb_157
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_165_pl : PLift (powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 29 95625 182754 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_165 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 29 95625 182754 10153 = true := pl_h2_165_pl.down
theorem pl_eb_155 : powLoop 17 71000000000 (bootGen 3825 5 71000000000 8 19) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_156 pl_h2_165
theorem pl_h1_154 : (Nat.ble 71000000000 5625 || scanBoot_p17 5625 10153) = true := or_right_true pl_eb_155
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_167_pl : PLift ((Nat.ble 71000000000 28125 || scanBoot_p17 28125 50778) = true) := ⟨by decide +kernel⟩
theorem pl_h1_167 : (Nat.ble 71000000000 28125 || scanBoot_p17 28125 50778) = true := pl_h1_167_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_168_pl : PLift (powLoop 5 71000000000 scanBoot_p17 10 28125 50778 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_168 : powLoop 5 71000000000 scanBoot_p17 10 28125 50778 13 = true := pl_h2_168_pl.down
theorem pl_h2_166 : powLoop 5 71000000000 scanBoot_p17 11 5625 10153 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_167 pl_h2_168
theorem pl_h2_153 : powLoop 5 71000000000 scanBoot_p17 12 1125 2028 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_154 pl_h2_166
theorem pl_h2_92 : powLoop 5 71000000000 scanBoot_p17 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_93 pl_h2_153
theorem cert_boot_p17 : powLoop 5 71000000000 scanBoot_p17 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_92
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_171_pl : PLift ((Nat.ble 1000000000000000000000 3825 || (walk 2 12 3 19) 3825 7254) = true) := ⟨by decide +kernel⟩
theorem pl_h1_171 : (Nat.ble 1000000000000000000000 3825 || (walk 2 12 3 19) 3825 7254) = true := pl_h1_171_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_175_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 1 21 = true) := ⟨by decide +kernel⟩
theorem wk_wo_175 : testOdd (walkStepPred 2 11 3 65025 123721) 1 21 = true := wk_wo_175_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_178_pl : PLift ((Nat.ble ((10^21-1)/23+1) 1495575 || (walk 2 11 2 (23+2)) 1495575 2969304) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_178 : (Nat.ble ((10^21-1)/23+1) 1495575 || (walk 2 11 2 (23+2)) 1495575 2969304) = true := wk_wh1_178_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_186_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 93147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_186 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 93147 = true := wk_wo_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_187_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 95547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_187 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 95547 = true := wk_wo_187_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_188_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 97947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_188 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 97947 = true := wk_wo_188_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_189_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 100347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_189 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 100347 = true := wk_wo_189_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_190_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 102747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_190 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 102747 = true := wk_wo_190_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_191_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 105147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_191 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 105147 = true := wk_wo_191_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_192_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 107547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_192 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 107547 = true := wk_wo_192_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_193_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 109947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_193 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 109947 = true := wk_wo_193_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_194_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 112347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_194 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 112347 = true := wk_wo_194_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_195_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 114747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_195 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 114747 = true := wk_wo_195_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_196_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 117147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_196 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 117147 = true := wk_wo_196_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_197_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 119547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_197 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 119547 = true := wk_wo_197_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_198_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 121947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_198 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 121947 = true := wk_wo_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_199_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 124347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_199 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 124347 = true := wk_wo_199_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_200_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 126747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_200 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 126747 = true := wk_wo_200_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_201_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 129147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_201 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 129147 = true := wk_wo_201_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_202_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 131547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_202 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 131547 = true := wk_wo_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_203_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 133947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_203 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 133947 = true := wk_wo_203_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_204_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 136347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_204 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 136347 = true := wk_wo_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_205_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 138747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_205 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 138747 = true := wk_wo_205_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_206_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 141147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_206 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 141147 = true := wk_wo_206_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_207_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 143547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_207 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 143547 = true := wk_wo_207_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_208_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 145947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_208 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 145947 = true := wk_wo_208_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_209_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 148347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_209 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 148347 = true := wk_wo_209_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_210_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 150747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_210 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 150747 = true := wk_wo_210_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_211_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 153147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_211 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 153147 = true := wk_wo_211_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_212_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 155547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_212 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 155547 = true := wk_wo_212_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_213_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 157947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_213 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 157947 = true := wk_wo_213_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_214_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 160347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_214 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 160347 = true := wk_wo_214_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_215_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 162747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_215 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 162747 = true := wk_wo_215_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_216_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 165147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_216 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 165147 = true := wk_wo_216_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_217_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 167547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_217 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 167547 = true := wk_wo_217_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_218_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 169947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_218 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 169947 = true := wk_wo_218_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_219_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 172347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_219 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 172347 = true := wk_wo_219_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_220_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 174747 = true) := ⟨by decide +kernel⟩
theorem wk_wo_220 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 174747 = true := wk_wo_220_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_221_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 177147 = true) := ⟨by decide +kernel⟩
theorem wk_wo_221 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 177147 = true := wk_wo_221_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_222_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 179547 = true) := ⟨by decide +kernel⟩
theorem wk_wo_222 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 179547 = true := wk_wo_222_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_223_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 181947 = true) := ⟨by decide +kernel⟩
theorem wk_wo_223 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 1200 181947 = true := wk_wo_223_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_224_pl : PLift (testOdd (walkStepPred 2 9 1 6226078725 12452023766) 974 184347 = true) := ⟨by decide +kernel⟩
theorem wk_wo_224 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 974 184347 = true := wk_wo_224_pl.down
theorem wk_wc_225 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 2400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wo_186 wk_wo_187
theorem wk_wc_226 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 3600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_225 wk_wo_188
theorem wk_wc_227 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 4800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_226 wk_wo_189
theorem wk_wc_228 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 6000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_227 wk_wo_190
theorem wk_wc_229 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 7200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_228 wk_wo_191
theorem wk_wc_230 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 8400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_229 wk_wo_192
theorem wk_wc_231 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 9600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_230 wk_wo_193
theorem wk_wc_232 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 10800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_231 wk_wo_194
theorem wk_wc_233 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 12000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_232 wk_wo_195
theorem wk_wc_234 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 13200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_233 wk_wo_196
theorem wk_wc_235 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 14400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_234 wk_wo_197
theorem wk_wc_236 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 15600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_235 wk_wo_198
theorem wk_wc_237 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 16800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_236 wk_wo_199
theorem wk_wc_238 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 18000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_237 wk_wo_200
theorem wk_wc_239 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 19200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_238 wk_wo_201
theorem wk_wc_240 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 20400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_239 wk_wo_202
theorem wk_wc_241 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 21600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_240 wk_wo_203
theorem wk_wc_242 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 22800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_241 wk_wo_204
theorem wk_wc_243 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 24000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_242 wk_wo_205
theorem wk_wc_244 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 25200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_243 wk_wo_206
theorem wk_wc_245 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 26400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_244 wk_wo_207
theorem wk_wc_246 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 27600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_245 wk_wo_208
theorem wk_wc_247 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 28800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_246 wk_wo_209
theorem wk_wc_248 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 30000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_247 wk_wo_210
theorem wk_wc_249 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 31200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_248 wk_wo_211
theorem wk_wc_250 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 32400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_249 wk_wo_212
theorem wk_wc_251 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 33600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_250 wk_wo_213
theorem wk_wc_252 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 34800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_251 wk_wo_214
theorem wk_wc_253 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 36000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_252 wk_wo_215
theorem wk_wc_254 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 37200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_253 wk_wo_216
theorem wk_wc_255 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 38400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_254 wk_wo_217
theorem wk_wc_256 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 39600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_255 wk_wo_218
theorem wk_wc_257 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 40800 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_256 wk_wo_219
theorem wk_wc_258 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 42000 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_257 wk_wo_220
theorem wk_wc_259 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 43200 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_258 wk_wo_221
theorem wk_wc_260 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 44400 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_259 wk_wo_222
theorem wk_wc_261 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 45600 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_260 wk_wo_223
theorem wk_wc_262 : testOdd (walkStepPred 2 9 1 6226078725 12452023766) 46574 93147 = true := testOdd_split_eq (by decide) (by decide) wk_wc_261 wk_wo_224
theorem wk_ew_185 : walk 2 10 1 (181+2) 6226078725 12452023766 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_262
theorem wk_wh1_184 : (Nat.ble ((10^21-1)/181+1) 6226078725 || (walk 2 10 1 (181+2)) 6226078725 12452023766) = true := or_right_true wk_ew_185
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_263_pl : PLift (powLoop 181 ((10^21-1)/181+1) (walk 2 10 1 (181+2)) 29 6226078725 12452023766 68417713 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_263 : powLoop 181 ((10^21-1)/181+1) (walk 2 10 1 (181+2)) 29 6226078725 12452023766 68417713 = true := wk_wh2_263_pl.down
theorem wk_wp181_183 : powLoop 181 ((10^21-1)/181+1) (walk 2 10 1 (181+2)) 30 34398225 68417713 68417713 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_184 wk_wh2_263
theorem wk_wo_182 : testOdd (walkStepPred 2 10 2 34398225 68417713) 1 181 = true := testOdd_one (or_right_true wk_wp181_183)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_264_pl : PLift (testOdd (walkStepPred 2 10 2 34398225 68417713) 29 183 = true) := ⟨by decide +kernel⟩
theorem wk_wo_264 : testOdd (walkStepPred 2 10 2 34398225 68417713) 29 183 = true := wk_wo_264_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_265_pl : PLift (testOdd (walkStepPred 2 10 2 34398225 68417713) 90 241 = true) := ⟨by decide +kernel⟩
theorem wk_wo_265 : testOdd (walkStepPred 2 10 2 34398225 68417713) 90 241 = true := wk_wo_265_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_266_pl : PLift (testOdd (walkStepPred 2 10 2 34398225 68417713) 154 421 = true) := ⟨by decide +kernel⟩
theorem wk_wo_266 : testOdd (walkStepPred 2 10 2 34398225 68417713) 154 421 = true := wk_wo_266_pl.down
theorem wk_wc_267 : testOdd (walkStepPred 2 10 2 34398225 68417713) 30 181 = true := testOdd_split_eq (by decide) (by decide) wk_wo_182 wk_wo_264
theorem wk_wc_268 : testOdd (walkStepPred 2 10 2 34398225 68417713) 120 181 = true := testOdd_split_eq (by decide) (by decide) wk_wc_267 wk_wo_265
theorem wk_wc_269 : testOdd (walkStepPred 2 10 2 34398225 68417713) 274 181 = true := testOdd_split_eq (by decide) (by decide) wk_wc_268 wk_wo_266
theorem wk_ew_181 : walk 2 11 2 (23+2) 34398225 68417713 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_269
theorem wk_wh1_180 : (Nat.ble ((10^21-1)/23+1) 34398225 || (walk 2 11 2 (23+2)) 34398225 68417713) = true := or_right_true wk_ew_181
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_270_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 2 11 2 (23+2)) 28 34398225 68417713 123721 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_270 : powLoop 23 ((10^21-1)/23+1) (walk 2 11 2 (23+2)) 28 34398225 68417713 123721 = true := wk_wh2_270_pl.down
theorem wk_wh2_179 : powLoop 23 ((10^21-1)/23+1) (walk 2 11 2 (23+2)) 29 1495575 2969304 123721 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_180 wk_wh2_270
theorem wk_wp23_177 : powLoop 23 ((10^21-1)/23+1) (walk 2 11 2 (23+2)) 30 65025 123721 123721 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_178 wk_wh2_179
theorem wk_wo_176 : testOdd (walkStepPred 2 11 3 65025 123721) 1 23 = true := testOdd_one (or_right_true wk_wp23_177)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_271_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 2 25 = true) := ⟨by decide +kernel⟩
theorem wk_wo_271 : testOdd (walkStepPred 2 11 3 65025 123721) 2 25 = true := wk_wo_271_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_274_pl : PLift ((Nat.ble ((10^21-1)/29+1) 1885725 || (walk 2 11 2 (29+2)) 1885725 3711630) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_274 : (Nat.ble ((10^21-1)/29+1) 1885725 || (walk 2 11 2 (29+2)) 1885725 3711630) = true := wk_wh1_274_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_278_pl : PLift (testOdd (walkStepPred 2 10 2 54686025 107760991) 72 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_278 : testOdd (walkStepPred 2 10 2 54686025 107760991) 72 67 = true := wk_wo_278_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_279_pl : PLift (testOdd (walkStepPred 2 10 2 54686025 107760991) 65 211 = true) := ⟨by decide +kernel⟩
theorem wk_wo_279 : testOdd (walkStepPred 2 10 2 54686025 107760991) 65 211 = true := wk_wo_279_pl.down
theorem wk_wc_280 : testOdd (walkStepPred 2 10 2 54686025 107760991) 137 67 = true := testOdd_split_eq (by decide) (by decide) wk_wo_278 wk_wo_279
theorem wk_ew_277 : walk 2 11 2 (29+2) 54686025 107760991 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_280
theorem wk_wh1_276 : (Nat.ble ((10^21-1)/29+1) 54686025 || (walk 2 11 2 (29+2)) 54686025 107760991) = true := or_right_true wk_ew_277
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_281_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 2 11 2 (29+2)) 28 54686025 107760991 123721 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_281 : powLoop 29 ((10^21-1)/29+1) (walk 2 11 2 (29+2)) 28 54686025 107760991 123721 = true := wk_wh2_281_pl.down
theorem wk_wh2_275 : powLoop 29 ((10^21-1)/29+1) (walk 2 11 2 (29+2)) 29 1885725 3711630 123721 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_276 wk_wh2_281
theorem wk_wp29_273 : powLoop 29 ((10^21-1)/29+1) (walk 2 11 2 (29+2)) 30 65025 123721 123721 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_274 wk_wh2_275
theorem wk_wo_272 : testOdd (walkStepPred 2 11 3 65025 123721) 1 29 = true := testOdd_one (or_right_true wk_wp29_273)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_282_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 3 31 = true) := ⟨by decide +kernel⟩
theorem wk_wo_282 : testOdd (walkStepPred 2 11 3 65025 123721) 3 31 = true := wk_wo_282_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_287_pl : PLift (testOdd (walkStepPred 2 10 2 2405925 4701398) 8 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_287 : testOdd (walkStepPred 2 10 2 2405925 4701398) 8 43 = true := wk_wo_287_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_288_pl : PLift (testOdd (walkStepPred 2 10 2 2405925 4701398) 1 59 = true) := ⟨by decide +kernel⟩
theorem wk_wo_288 : testOdd (walkStepPred 2 10 2 2405925 4701398) 1 59 = true := wk_wo_288_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_293_pl : PLift (testOdd (walkStepPred 2 9 1 146761425 291486676) 84 145 = true) := ⟨by decide +kernel⟩
theorem wk_wo_293 : testOdd (walkStepPred 2 9 1 146761425 291486676) 84 145 = true := wk_wo_293_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_294_pl : PLift (testOdd (walkStepPred 2 9 1 146761425 291486676) 134 313 = true) := ⟨by decide +kernel⟩
theorem wk_wo_294 : testOdd (walkStepPred 2 9 1 146761425 291486676) 134 313 = true := wk_wo_294_pl.down
theorem wk_wc_295 : testOdd (walkStepPred 2 9 1 146761425 291486676) 218 145 = true := testOdd_split_eq (by decide) (by decide) wk_wo_293 wk_wo_294
theorem wk_ew_292 : walk 2 10 1 (61+2) 146761425 291486676 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_295
theorem wk_wh1_291 : (Nat.ble ((10^21-1)/61+1) 146761425 || (walk 2 10 1 (61+2)) 146761425 291486676) = true := or_right_true wk_ew_292
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_296_pl : PLift (powLoop 61 ((10^21-1)/61+1) (walk 2 10 1 (61+2)) 29 146761425 291486676 4701398 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_296 : powLoop 61 ((10^21-1)/61+1) (walk 2 10 1 (61+2)) 29 146761425 291486676 4701398 = true := wk_wh2_296_pl.down
theorem wk_wp61_290 : powLoop 61 ((10^21-1)/61+1) (walk 2 10 1 (61+2)) 30 2405925 4701398 4701398 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_291 wk_wh2_296
theorem wk_wo_289 : testOdd (walkStepPred 2 10 2 2405925 4701398) 1 61 = true := testOdd_one (or_right_true wk_wp61_290)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_297_pl : PLift (testOdd (walkStepPred 2 10 2 2405925 4701398) 101 63 = true) := ⟨by decide +kernel⟩
theorem wk_wo_297 : testOdd (walkStepPred 2 10 2 2405925 4701398) 101 63 = true := wk_wo_297_pl.down
theorem wk_wc_298 : testOdd (walkStepPred 2 10 2 2405925 4701398) 9 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_287 wk_wo_288
theorem wk_wc_299 : testOdd (walkStepPred 2 10 2 2405925 4701398) 10 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_298 wk_wo_289
theorem wk_wc_300 : testOdd (walkStepPred 2 10 2 2405925 4701398) 111 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_299 wk_wo_297
theorem wk_ew_286 : walk 2 11 2 (37+2) 2405925 4701398 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_300
theorem wk_wh1_285 : (Nat.ble ((10^21-1)/37+1) 2405925 || (walk 2 11 2 (37+2)) 2405925 4701398) = true := or_right_true wk_ew_286
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_301_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 2 11 2 (37+2)) 29 2405925 4701398 123721 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_301 : powLoop 37 ((10^21-1)/37+1) (walk 2 11 2 (37+2)) 29 2405925 4701398 123721 = true := wk_wh2_301_pl.down
theorem wk_wp37_284 : powLoop 37 ((10^21-1)/37+1) (walk 2 11 2 (37+2)) 30 65025 123721 123721 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_285 wk_wh2_301
theorem wk_wo_283 : testOdd (walkStepPred 2 11 3 65025 123721) 1 37 = true := testOdd_one (or_right_true wk_wp37_284)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_302_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 2 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_302 : testOdd (walkStepPred 2 11 3 65025 123721) 2 39 = true := wk_wo_302_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_307_pl : PLift (testOdd (walkStepPred 2 10 2 2796075 5443724) 8 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_307 : testOdd (walkStepPred 2 10 2 2796075 5443724) 8 45 = true := wk_wo_307_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_308_pl : PLift (testOdd (walkStepPred 2 10 2 2796075 5443724) 6 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_308 : testOdd (walkStepPred 2 10 2 2796075 5443724) 6 61 = true := wk_wo_308_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_309_pl : PLift (testOdd (walkStepPred 2 10 2 2796075 5443724) 29 73 = true) := ⟨by decide +kernel⟩
theorem wk_wo_309 : testOdd (walkStepPred 2 10 2 2796075 5443724) 29 73 = true := wk_wo_309_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_310_pl : PLift (testOdd (walkStepPred 2 10 2 2796075 5443724) 49 131 = true) := ⟨by decide +kernel⟩
theorem wk_wo_310 : testOdd (walkStepPred 2 10 2 2796075 5443724) 49 131 = true := wk_wo_310_pl.down
theorem wk_wc_311 : testOdd (walkStepPred 2 10 2 2796075 5443724) 14 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_307 wk_wo_308
theorem wk_wc_312 : testOdd (walkStepPred 2 10 2 2796075 5443724) 43 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_311 wk_wo_309
theorem wk_wc_313 : testOdd (walkStepPred 2 10 2 2796075 5443724) 92 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_312 wk_wo_310
theorem wk_ew_306 : walk 2 11 2 (43+2) 2796075 5443724 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_313
theorem wk_wh1_305 : (Nat.ble ((10^21-1)/43+1) 2796075 || (walk 2 11 2 (43+2)) 2796075 5443724) = true := or_right_true wk_ew_306
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_314_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 2 11 2 (43+2)) 29 2796075 5443724 123721 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_314 : powLoop 43 ((10^21-1)/43+1) (walk 2 11 2 (43+2)) 29 2796075 5443724 123721 = true := wk_wh2_314_pl.down
theorem wk_wp43_304 : powLoop 43 ((10^21-1)/43+1) (walk 2 11 2 (43+2)) 30 65025 123721 123721 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_305 wk_wh2_314
theorem wk_wo_303 : testOdd (walkStepPred 2 11 3 65025 123721) 1 43 = true := testOdd_one (or_right_true wk_wp43_304)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_315_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 8 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_315 : testOdd (walkStepPred 2 11 3 65025 123721) 8 45 = true := wk_wo_315_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_316_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 39 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_316 : testOdd (walkStepPred 2 11 3 65025 123721) 39 61 = true := wk_wo_316_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_317_pl : PLift (testOdd (walkStepPred 2 11 3 65025 123721) 4 139 = true) := ⟨by decide +kernel⟩
theorem wk_wo_317 : testOdd (walkStepPred 2 11 3 65025 123721) 4 139 = true := wk_wo_317_pl.down
theorem wk_wc_318 : testOdd (walkStepPred 2 11 3 65025 123721) 2 21 = true := testOdd_split_eq (by decide) (by decide) wk_wo_175 wk_wo_176
theorem wk_wc_319 : testOdd (walkStepPred 2 11 3 65025 123721) 4 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_318 wk_wo_271
theorem wk_wc_320 : testOdd (walkStepPred 2 11 3 65025 123721) 5 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_319 wk_wo_272
theorem wk_wc_321 : testOdd (walkStepPred 2 11 3 65025 123721) 8 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_320 wk_wo_282
theorem wk_wc_322 : testOdd (walkStepPred 2 11 3 65025 123721) 9 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_321 wk_wo_283
theorem wk_wc_323 : testOdd (walkStepPred 2 11 3 65025 123721) 11 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_322 wk_wo_302
theorem wk_wc_324 : testOdd (walkStepPred 2 11 3 65025 123721) 12 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_323 wk_wo_303
theorem wk_wc_325 : testOdd (walkStepPred 2 11 3 65025 123721) 20 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_324 wk_wo_315
theorem wk_wc_326 : testOdd (walkStepPred 2 11 3 65025 123721) 59 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_325 wk_wo_316
theorem wk_wc_327 : testOdd (walkStepPred 2 11 3 65025 123721) 63 21 = true := testOdd_split_eq (by decide) (by decide) wk_wc_326 wk_wo_317
theorem pl_eb_174 : walk 2 12 3 19 65025 123721 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_327
theorem pl_h1_173 : (Nat.ble 1000000000000000000000 65025 || (walk 2 12 3 19) 65025 123721) = true := or_right_true pl_eb_174
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_328_pl : PLift (powLoop 17 1000000000000000000000 (walk 2 12 3 19) 28 65025 123721 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_328 : powLoop 17 1000000000000000000000 (walk 2 12 3 19) 28 65025 123721 403 = true := pl_h2_328_pl.down
theorem pl_h2_172 : powLoop 17 1000000000000000000000 (walk 2 12 3 19) 29 3825 7254 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_173 pl_h2_328
theorem p2_eb_170 : powLoop 17 1000000000000000000000 (walk 2 12 3 19) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_171 pl_h2_172
theorem p2_h1_169 : (Nat.ble 58823529411764705883 225 || scanWalkE_p17_2 225 403) = true := or_right_true p2_eb_170
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_332_pl : PLift ((Nat.ble 1000000000000000000000 95625 || (walk 2 12 3 19) 95625 182754) = true) := ⟨by decide +kernel⟩
theorem pl_h1_332 : (Nat.ble 1000000000000000000000 95625 || (walk 2 12 3 19) 95625 182754) = true := pl_h1_332_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_336_pl : PLift (testOdd (walkStepPred 2 11 3 1625625 3116971) 3 25 = true) := ⟨by decide +kernel⟩
theorem wk_wo_336 : testOdd (walkStepPred 2 11 3 1625625 3116971) 3 25 = true := wk_wo_336_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_341_pl : PLift (testOdd (walkStepPred 2 10 2 50394375 99743072) 33 97 = true) := ⟨by decide +kernel⟩
theorem wk_wo_341 : testOdd (walkStepPred 2 10 2 50394375 99743072) 33 97 = true := wk_wo_341_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_342_pl : PLift (testOdd (walkStepPred 2 10 2 50394375 99743072) 161 163 = true) := ⟨by decide +kernel⟩
theorem wk_wo_342 : testOdd (walkStepPred 2 10 2 50394375 99743072) 161 163 = true := wk_wo_342_pl.down
theorem wk_wc_343 : testOdd (walkStepPred 2 10 2 50394375 99743072) 194 97 = true := testOdd_split_eq (by decide) (by decide) wk_wo_341 wk_wo_342
theorem wk_ew_340 : walk 2 11 2 (31+2) 50394375 99743072 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_343
theorem wk_wh1_339 : (Nat.ble ((10^21-1)/31+1) 50394375 || (walk 2 11 2 (31+2)) 50394375 99743072) = true := or_right_true wk_ew_340
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_344_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 2 11 2 (31+2)) 29 50394375 99743072 3116971 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_344 : powLoop 31 ((10^21-1)/31+1) (walk 2 11 2 (31+2)) 29 50394375 99743072 3116971 = true := wk_wh2_344_pl.down
theorem wk_wp31_338 : powLoop 31 ((10^21-1)/31+1) (walk 2 11 2 (31+2)) 30 1625625 3116971 3116971 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_339 wk_wh2_344
theorem wk_wo_337 : testOdd (walkStepPred 2 11 3 1625625 3116971) 1 31 = true := testOdd_one (or_right_true wk_wp31_338)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_345_pl : PLift (testOdd (walkStepPred 2 11 3 1625625 3116971) 5 33 = true) := ⟨by decide +kernel⟩
theorem wk_wo_345 : testOdd (walkStepPred 2 11 3 1625625 3116971) 5 33 = true := wk_wo_345_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_346_pl : PLift (testOdd (walkStepPred 2 11 3 1625625 3116971) 9 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_346 : testOdd (walkStepPred 2 11 3 1625625 3116971) 9 43 = true := wk_wo_346_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_347_pl : PLift (testOdd (walkStepPred 2 11 3 1625625 3116971) 45 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_347 : testOdd (walkStepPred 2 11 3 1625625 3116971) 45 61 = true := wk_wo_347_pl.down
theorem wk_wc_348 : testOdd (walkStepPred 2 11 3 1625625 3116971) 4 25 = true := testOdd_split_eq (by decide) (by decide) wk_wo_336 wk_wo_337
theorem wk_wc_349 : testOdd (walkStepPred 2 11 3 1625625 3116971) 9 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_348 wk_wo_345
theorem wk_wc_350 : testOdd (walkStepPred 2 11 3 1625625 3116971) 18 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_349 wk_wo_346
theorem wk_wc_351 : testOdd (walkStepPred 2 11 3 1625625 3116971) 63 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_350 wk_wo_347
theorem pl_eb_335 : walk 2 12 3 19 1625625 3116971 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_351
theorem pl_h1_334 : (Nat.ble 1000000000000000000000 1625625 || (walk 2 12 3 19) 1625625 3116971) = true := or_right_true pl_eb_335
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_352_pl : PLift (powLoop 17 1000000000000000000000 (walk 2 12 3 19) 28 1625625 3116971 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_352 : powLoop 17 1000000000000000000000 (walk 2 12 3 19) 28 1625625 3116971 10153 = true := pl_h2_352_pl.down
theorem pl_h2_333 : powLoop 17 1000000000000000000000 (walk 2 12 3 19) 29 95625 182754 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_334 pl_h2_352
theorem p2_eb_331 : powLoop 17 1000000000000000000000 (walk 2 12 3 19) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_332 pl_h2_333
theorem p2_h1_330 : (Nat.ble 58823529411764705883 5625 || scanWalkE_p17_2 5625 10153) = true := or_right_true p2_eb_331
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_353_pl : PLift (powLoop2 5 58823529411764705883 scanWalkE_p17_2 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_353 : powLoop2 5 58823529411764705883 scanWalkE_p17_2 13 140625 253903 13 = true := p2_h2_353_pl.down
theorem p2_h2_329 : powLoop2 5 58823529411764705883 scanWalkE_p17_2 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_330 p2_h2_353
theorem cert_walkE_p17_2 : powLoop2 5 58823529411764705883 scanWalkE_p17_2 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_169 p2_h2_329
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_358_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_358 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 21 = true := bg_o_358_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_363_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 24 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_363 : testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 24 25 = true := bg_o_363_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_364_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 50 73 = true) := ⟨by decide +kernel⟩
theorem bg_o_364 : testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 50 73 = true := bg_o_364_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_365_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 100 173 = true) := ⟨by decide +kernel⟩
theorem bg_o_365 : testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 100 173 = true := bg_o_365_pl.down
theorem bg_c_366 : testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 74 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_363 bg_o_364
theorem bg_c_367 : testOdd (bootStepGen 4275 5 71000000000 6 98325 193440) 174 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_366 bg_o_365
theorem bg_eb_362 : bootGen 4275 5 71000000000 7 25 98325 193440 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_367
theorem bg_h1_361 : (Nat.ble 71000000000 98325 || (bootGen 4275 5 71000000000 7 (23+2)) 98325 193440) = true := or_right_true bg_eb_362
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_368_pl : PLift (powLoop 23 71000000000 (bootGen 4275 5 71000000000 7 (23+2)) 29 98325 193440 8060 = true) := ⟨by decide +kernel⟩
theorem bg_h2_368 : powLoop 23 71000000000 (bootGen 4275 5 71000000000 7 (23+2)) 29 98325 193440 8060 = true := bg_h2_368_pl.down
theorem bg_p23_360 : powLoop 23 71000000000 (bootGen 4275 5 71000000000 7 (23+2)) 30 4275 8060 8060 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_361 bg_h2_368
theorem bg_o_359 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 23 = true := testOdd_one (or_right_true bg_p23_360)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_369_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 2 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_369 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 2 25 = true := bg_o_369_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_374_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 123975 241800) 24 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_374 : testOdd (bootStepGen 4275 5 71000000000 6 123975 241800) 24 31 = true := bg_o_374_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_375_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 123975 241800) 84 79 = true) := ⟨by decide +kernel⟩
theorem bg_o_375 : testOdd (bootStepGen 4275 5 71000000000 6 123975 241800) 84 79 = true := bg_o_375_pl.down
theorem bg_c_376 : testOdd (bootStepGen 4275 5 71000000000 6 123975 241800) 108 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_374 bg_o_375
theorem bg_eb_373 : bootGen 4275 5 71000000000 7 31 123975 241800 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_376
theorem bg_h1_372 : (Nat.ble 71000000000 123975 || (bootGen 4275 5 71000000000 7 (29+2)) 123975 241800) = true := or_right_true bg_eb_373
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_377_pl : PLift (powLoop 29 71000000000 (bootGen 4275 5 71000000000 7 (29+2)) 29 123975 241800 8060 = true) := ⟨by decide +kernel⟩
theorem bg_h2_377 : powLoop 29 71000000000 (bootGen 4275 5 71000000000 7 (29+2)) 29 123975 241800 8060 = true := bg_h2_377_pl.down
theorem bg_p29_371 : powLoop 29 71000000000 (bootGen 4275 5 71000000000 7 (29+2)) 30 4275 8060 8060 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_372 bg_h2_377
theorem bg_o_370 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 29 = true := testOdd_one (or_right_true bg_p29_371)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_382_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 132525 257920) 23 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_382 : testOdd (bootStepGen 4275 5 71000000000 6 132525 257920) 23 33 = true := bg_o_382_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_383_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 132525 257920) 75 79 = true) := ⟨by decide +kernel⟩
theorem bg_o_383 : testOdd (bootStepGen 4275 5 71000000000 6 132525 257920) 75 79 = true := bg_o_383_pl.down
theorem bg_c_384 : testOdd (bootStepGen 4275 5 71000000000 6 132525 257920) 98 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_382 bg_o_383
theorem bg_eb_381 : bootGen 4275 5 71000000000 7 33 132525 257920 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_384
theorem bg_h1_380 : (Nat.ble 71000000000 132525 || (bootGen 4275 5 71000000000 7 (31+2)) 132525 257920) = true := or_right_true bg_eb_381
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_385_pl : PLift (powLoop 31 71000000000 (bootGen 4275 5 71000000000 7 (31+2)) 29 132525 257920 8060 = true) := ⟨by decide +kernel⟩
theorem bg_h2_385 : powLoop 31 71000000000 (bootGen 4275 5 71000000000 7 (31+2)) 29 132525 257920 8060 = true := bg_h2_385_pl.down
theorem bg_p31_379 : powLoop 31 71000000000 (bootGen 4275 5 71000000000 7 (31+2)) 30 4275 8060 8060 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_380 bg_h2_385
theorem bg_o_378 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 31 = true := testOdd_one (or_right_true bg_p31_379)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_386_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 4 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_386 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 4 33 = true := bg_o_386_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_387_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_387 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 1 41 = true := bg_o_387_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_388_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 2 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_388 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 2 43 = true := bg_o_388_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_389_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 3 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_389 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 3 47 = true := bg_o_389_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_390_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 10 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_390 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 10 53 = true := bg_o_390_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_391_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 36 73 = true) := ⟨by decide +kernel⟩
theorem bg_o_391 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 36 73 = true := bg_o_391_pl.down
theorem bg_c_392 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 2 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_358 bg_o_359
theorem bg_c_393 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 4 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_392 bg_o_369
theorem bg_c_394 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 5 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_393 bg_o_370
theorem bg_c_395 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 6 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_394 bg_o_378
theorem bg_c_396 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 10 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_395 bg_o_386
theorem bg_c_397 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 11 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_396 bg_o_387
theorem bg_c_398 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 13 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_397 bg_o_388
theorem bg_c_399 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 16 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_398 bg_o_389
theorem bg_c_400 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 26 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_399 bg_o_390
theorem bg_c_401 : testOdd (bootStepGen 4275 5 71000000000 7 4275 8060) 62 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_400 bg_o_391
theorem pl_eb_357 : bootGen 4275 5 71000000000 8 21 4275 8060 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_401
theorem pl_h1_356 : (Nat.ble 71000000000 4275 || (bootGen 4275 5 71000000000 8 21) 4275 8060) = true := or_right_true pl_eb_357
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_405_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 4 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_405 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 4 21 = true := bg_o_405_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_406_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 1 29 = true) := ⟨by decide +kernel⟩
theorem bg_o_406 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 1 29 = true := bg_o_406_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_407_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 3 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_407 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 3 31 = true := bg_o_407_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_408_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 3 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_408 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 3 37 = true := bg_o_408_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_409_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 8 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_409 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 8 43 = true := bg_o_409_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_410_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 37 59 = true) := ⟨by decide +kernel⟩
theorem bg_o_410 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 37 59 = true := bg_o_410_pl.down
theorem bg_c_411 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 5 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_405 bg_o_406
theorem bg_c_412 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 8 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_411 bg_o_407
theorem bg_c_413 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 11 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_412 bg_o_408
theorem bg_c_414 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 19 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_413 bg_o_409
theorem bg_c_415 : testOdd (bootStepGen 4275 5 71000000000 7 81225 153543) 56 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_414 bg_o_410
theorem pl_eb_404 : bootGen 4275 5 71000000000 8 21 81225 153543 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_415
theorem pl_h1_403 : (Nat.ble 71000000000 81225 || (bootGen 4275 5 71000000000 8 21) 81225 153543) = true := or_right_true pl_eb_404
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_416_pl : PLift (powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 28 81225 153543 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_416 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 28 81225 153543 403 = true := pl_h2_416_pl.down
theorem pl_h2_402 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 29 4275 8060 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_403 pl_h2_416
theorem pl_eb_355 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_356 pl_h2_402
theorem pl_h1_354 : (Nat.ble 71000000000 225 || scanBoot_p19 225 403) = true := or_right_true pl_eb_355
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_422_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_422 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 21 = true := bg_o_422_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_427_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 491625 973440) 71 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_427 : testOdd (bootStepGen 4275 5 71000000000 6 491625 973440) 71 25 = true := bg_o_427_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_428_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 491625 973440) 169 167 = true) := ⟨by decide +kernel⟩
theorem bg_o_428 : testOdd (bootStepGen 4275 5 71000000000 6 491625 973440) 169 167 = true := bg_o_428_pl.down
theorem bg_c_429 : testOdd (bootStepGen 4275 5 71000000000 6 491625 973440) 240 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_427 bg_o_428
theorem bg_eb_426 : bootGen 4275 5 71000000000 7 25 491625 973440 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_429
theorem bg_h1_425 : (Nat.ble 71000000000 491625 || (bootGen 4275 5 71000000000 7 (23+2)) 491625 973440) = true := or_right_true bg_eb_426
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_430_pl : PLift (powLoop 23 71000000000 (bootGen 4275 5 71000000000 7 (23+2)) 29 491625 973440 40560 = true) := ⟨by decide +kernel⟩
theorem bg_h2_430 : powLoop 23 71000000000 (bootGen 4275 5 71000000000 7 (23+2)) 29 491625 973440 40560 = true := bg_h2_430_pl.down
theorem bg_p23_424 : powLoop 23 71000000000 (bootGen 4275 5 71000000000 7 (23+2)) 30 21375 40560 40560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_425 bg_h2_430
theorem bg_o_423 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 23 = true := testOdd_one (or_right_true bg_p23_424)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_431_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 2 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_431 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 2 25 = true := bg_o_431_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_436_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 619875 1216800) 63 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_436 : testOdd (bootStepGen 4275 5 71000000000 6 619875 1216800) 63 31 = true := bg_o_436_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_437_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 619875 1216800) 87 157 = true) := ⟨by decide +kernel⟩
theorem bg_o_437 : testOdd (bootStepGen 4275 5 71000000000 6 619875 1216800) 87 157 = true := bg_o_437_pl.down
theorem bg_c_438 : testOdd (bootStepGen 4275 5 71000000000 6 619875 1216800) 150 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_436 bg_o_437
theorem bg_eb_435 : bootGen 4275 5 71000000000 7 31 619875 1216800 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_438
theorem bg_h1_434 : (Nat.ble 71000000000 619875 || (bootGen 4275 5 71000000000 7 (29+2)) 619875 1216800) = true := or_right_true bg_eb_435
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_439_pl : PLift (powLoop 29 71000000000 (bootGen 4275 5 71000000000 7 (29+2)) 29 619875 1216800 40560 = true) := ⟨by decide +kernel⟩
theorem bg_h2_439 : powLoop 29 71000000000 (bootGen 4275 5 71000000000 7 (29+2)) 29 619875 1216800 40560 = true := bg_h2_439_pl.down
theorem bg_p29_433 : powLoop 29 71000000000 (bootGen 4275 5 71000000000 7 (29+2)) 30 21375 40560 40560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_434 bg_h2_439
theorem bg_o_432 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 29 = true := testOdd_one (or_right_true bg_p29_433)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_444_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 662625 1297920) 62 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_444 : testOdd (bootStepGen 4275 5 71000000000 6 662625 1297920) 62 33 = true := bg_o_444_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_445_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 6 662625 1297920) 69 157 = true) := ⟨by decide +kernel⟩
theorem bg_o_445 : testOdd (bootStepGen 4275 5 71000000000 6 662625 1297920) 69 157 = true := bg_o_445_pl.down
theorem bg_c_446 : testOdd (bootStepGen 4275 5 71000000000 6 662625 1297920) 131 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_444 bg_o_445
theorem bg_eb_443 : bootGen 4275 5 71000000000 7 33 662625 1297920 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_446
theorem bg_h1_442 : (Nat.ble 71000000000 662625 || (bootGen 4275 5 71000000000 7 (31+2)) 662625 1297920) = true := or_right_true bg_eb_443
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_447_pl : PLift (powLoop 31 71000000000 (bootGen 4275 5 71000000000 7 (31+2)) 29 662625 1297920 40560 = true) := ⟨by decide +kernel⟩
theorem bg_h2_447 : powLoop 31 71000000000 (bootGen 4275 5 71000000000 7 (31+2)) 29 662625 1297920 40560 = true := bg_h2_447_pl.down
theorem bg_p31_441 : powLoop 31 71000000000 (bootGen 4275 5 71000000000 7 (31+2)) 30 21375 40560 40560 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_442 bg_h2_447
theorem bg_o_440 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 31 = true := testOdd_one (or_right_true bg_p31_441)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_448_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 4 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_448 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 4 33 = true := bg_o_448_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_449_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_449 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 1 41 = true := bg_o_449_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_450_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 3 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_450 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 3 43 = true := bg_o_450_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_451_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 6 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_451 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 6 49 = true := bg_o_451_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_452_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 18 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_452 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 18 61 = true := bg_o_452_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_453_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 22 97 = true) := ⟨by decide +kernel⟩
theorem bg_o_453 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 22 97 = true := bg_o_453_pl.down
theorem bg_c_454 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 2 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_422 bg_o_423
theorem bg_c_455 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 4 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_454 bg_o_431
theorem bg_c_456 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 5 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_455 bg_o_432
theorem bg_c_457 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 6 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_456 bg_o_440
theorem bg_c_458 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 10 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_457 bg_o_448
theorem bg_c_459 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 11 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_458 bg_o_449
theorem bg_c_460 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 14 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_459 bg_o_450
theorem bg_c_461 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 20 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_460 bg_o_451
theorem bg_c_462 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 38 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_461 bg_o_452
theorem bg_c_463 : testOdd (bootStepGen 4275 5 71000000000 7 21375 40560) 60 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_462 bg_o_453
theorem pl_eb_421 : bootGen 4275 5 71000000000 8 21 21375 40560 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_463
theorem pl_h1_420 : (Nat.ble 71000000000 21375 || (bootGen 4275 5 71000000000 8 21) 21375 40560) = true := or_right_true pl_eb_421
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_464_pl : PLift (powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 29 21375 40560 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_464 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 29 21375 40560 2028 = true := pl_h2_464_pl.down
theorem pl_eb_419 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_420 pl_h2_464
theorem pl_h1_418 : (Nat.ble 71000000000 1125 || scanBoot_p19 1125 2028) = true := or_right_true pl_eb_419
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_470_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 8 21 = true) := ⟨by decide +kernel⟩
theorem bg_o_470 : testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 8 21 = true := bg_o_470_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_471_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 5 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_471 : testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 5 37 = true := bg_o_471_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_472_pl : PLift (testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 47 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_472 : testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 47 47 = true := bg_o_472_pl.down
theorem bg_c_473 : testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 13 21 = true := testOdd_split_eq (by decide) (by decide) bg_o_470 bg_o_471
theorem bg_c_474 : testOdd (bootStepGen 4275 5 71000000000 7 106875 203060) 60 21 = true := testOdd_split_eq (by decide) (by decide) bg_c_473 bg_o_472
theorem pl_eb_469 : bootGen 4275 5 71000000000 8 21 106875 203060 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_474
theorem pl_h1_468 : (Nat.ble 71000000000 106875 || (bootGen 4275 5 71000000000 8 21) 106875 203060) = true := or_right_true pl_eb_469
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_475_pl : PLift (powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 29 106875 203060 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_475 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 29 106875 203060 10153 = true := pl_h2_475_pl.down
theorem pl_eb_467 : powLoop 19 71000000000 (bootGen 4275 5 71000000000 8 21) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_468 pl_h2_475
theorem pl_h1_466 : (Nat.ble 71000000000 5625 || scanBoot_p19 5625 10153) = true := or_right_true pl_eb_467
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_477_pl : PLift ((Nat.ble 71000000000 28125 || scanBoot_p19 28125 50778) = true) := ⟨by decide +kernel⟩
theorem pl_h1_477 : (Nat.ble 71000000000 28125 || scanBoot_p19 28125 50778) = true := pl_h1_477_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_478_pl : PLift (powLoop 5 71000000000 scanBoot_p19 10 28125 50778 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_478 : powLoop 5 71000000000 scanBoot_p19 10 28125 50778 13 = true := pl_h2_478_pl.down
theorem pl_h2_476 : powLoop 5 71000000000 scanBoot_p19 11 5625 10153 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_477 pl_h2_478
theorem pl_h2_465 : powLoop 5 71000000000 scanBoot_p19 12 1125 2028 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_466 pl_h2_476
theorem pl_h2_417 : powLoop 5 71000000000 scanBoot_p19 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_418 pl_h2_465
theorem cert_boot_p19 : powLoop 5 71000000000 scanBoot_p19 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_354 pl_h2_417
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p19_2_pl : PLift (powLoop2 5 52631578947368421053 scanWalkE_p19_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p19_2 : powLoop2 5 52631578947368421053 scanWalkE_p19_2 15 225 403 13 = true := cert_walkE_p19_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_483_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 2 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_483 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 2 25 = true := bg_o_483_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h1_486_pl : PLift ((Nat.ble 71000000000 150075 || (bootGen 5175 5 71000000000 7 (29+2)) 150075 290160) = true) := ⟨by decide +kernel⟩
theorem bg_h1_486 : (Nat.ble 71000000000 150075 || (bootGen 5175 5 71000000000 7 (29+2)) 150075 290160) = true := bg_h1_486_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_487_pl : PLift (powLoop 29 71000000000 (bootGen 5175 5 71000000000 7 (29+2)) 29 150075 290160 9672 = true) := ⟨by decide +kernel⟩
theorem bg_h2_487 : powLoop 29 71000000000 (bootGen 5175 5 71000000000 7 (29+2)) 29 150075 290160 9672 = true := bg_h2_487_pl.down
theorem bg_p29_485 : powLoop 29 71000000000 (bootGen 5175 5 71000000000 7 (29+2)) 30 5175 9672 9672 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_486 bg_h2_487
theorem bg_o_484 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 1 29 = true := testOdd_one (or_right_true bg_p29_485)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h1_490_pl : PLift ((Nat.ble 71000000000 160425 || (bootGen 5175 5 71000000000 7 (31+2)) 160425 309504) = true) := ⟨by decide +kernel⟩
theorem bg_h1_490 : (Nat.ble 71000000000 160425 || (bootGen 5175 5 71000000000 7 (31+2)) 160425 309504) = true := bg_h1_490_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_491_pl : PLift (powLoop 31 71000000000 (bootGen 5175 5 71000000000 7 (31+2)) 29 160425 309504 9672 = true) := ⟨by decide +kernel⟩
theorem bg_h2_491 : powLoop 31 71000000000 (bootGen 5175 5 71000000000 7 (31+2)) 29 160425 309504 9672 = true := bg_h2_491_pl.down
theorem bg_p31_489 : powLoop 31 71000000000 (bootGen 5175 5 71000000000 7 (31+2)) 30 5175 9672 9672 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_490 bg_h2_491
theorem bg_o_488 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 1 31 = true := testOdd_one (or_right_true bg_p31_489)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_492_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 4 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_492 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 4 33 = true := bg_o_492_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_493_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 1 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_493 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 1 41 = true := bg_o_493_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_494_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 3 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_494 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 3 43 = true := bg_o_494_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_495_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 20 49 = true) := ⟨by decide +kernel⟩
theorem bg_o_495 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 20 49 = true := bg_o_495_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_496_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 20 89 = true) := ⟨by decide +kernel⟩
theorem bg_o_496 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 20 89 = true := bg_o_496_pl.down
theorem bg_c_497 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 3 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_483 bg_o_484
theorem bg_c_498 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 4 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_497 bg_o_488
theorem bg_c_499 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 8 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_498 bg_o_492
theorem bg_c_500 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 9 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_499 bg_o_493
theorem bg_c_501 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 12 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_500 bg_o_494
theorem bg_c_502 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 32 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_501 bg_o_495
theorem bg_c_503 : testOdd (bootStepGen 5175 5 71000000000 7 5175 9672) 52 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_502 bg_o_496
theorem pl_eb_482 : bootGen 5175 5 71000000000 8 25 5175 9672 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_503
theorem pl_h1_481 : (Nat.ble 71000000000 5175 || (bootGen 5175 5 71000000000 8 25) 5175 9672) = true := or_right_true pl_eb_482
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_507_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 6 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_507 : testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 6 25 = true := bg_o_507_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_508_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 8 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_508 : testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 8 37 = true := bg_o_508_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_509_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 30 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_509 : testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 30 53 = true := bg_o_509_pl.down
theorem bg_c_510 : testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 14 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_507 bg_o_508
theorem bg_c_511 : testOdd (bootStepGen 5175 5 71000000000 7 119025 222859) 44 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_510 bg_o_509
theorem pl_eb_506 : bootGen 5175 5 71000000000 8 25 119025 222859 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_511
theorem pl_h1_505 : (Nat.ble 71000000000 119025 || (bootGen 5175 5 71000000000 8 25) 119025 222859) = true := or_right_true pl_eb_506
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_512_pl : PLift (powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 28 119025 222859 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_512 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 28 119025 222859 403 = true := pl_h2_512_pl.down
theorem pl_h2_504 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 29 5175 9672 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_505 pl_h2_512
theorem pl_eb_480 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_481 pl_h2_504
theorem pl_h1_479 : (Nat.ble 71000000000 225 || scanBoot_p23 225 403) = true := or_right_true pl_eb_480
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_518_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 3 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_518 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 3 25 = true := bg_o_518_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_519_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 3 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_519 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 3 31 = true := bg_o_519_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_520_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 3 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_520 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 3 37 = true := bg_o_520_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_521_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 9 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_521 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 9 43 = true := bg_o_521_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_522_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 29 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_522 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 29 61 = true := bg_o_522_pl.down
theorem bg_c_523 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 6 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_518 bg_o_519
theorem bg_c_524 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 9 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_523 bg_o_520
theorem bg_c_525 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 18 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_524 bg_o_521
theorem bg_c_526 : testOdd (bootStepGen 5175 5 71000000000 7 25875 48672) 47 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_525 bg_o_522
theorem pl_eb_517 : bootGen 5175 5 71000000000 8 25 25875 48672 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_526
theorem pl_h1_516 : (Nat.ble 71000000000 25875 || (bootGen 5175 5 71000000000 8 25) 25875 48672) = true := or_right_true pl_eb_517
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_527_pl : PLift (powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 29 25875 48672 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_527 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 29 25875 48672 2028 = true := pl_h2_527_pl.down
theorem pl_eb_515 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_516 pl_h2_527
theorem pl_h1_514 : (Nat.ble 71000000000 1125 || scanBoot_p23 1125 2028) = true := or_right_true pl_eb_515
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_533_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 6 25 = true) := ⟨by decide +kernel⟩
theorem bg_o_533 : testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 6 25 = true := bg_o_533_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_534_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 8 37 = true) := ⟨by decide +kernel⟩
theorem bg_o_534 : testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 8 37 = true := bg_o_534_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_535_pl : PLift (testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 37 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_535 : testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 37 53 = true := bg_o_535_pl.down
theorem bg_c_536 : testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 14 25 = true := testOdd_split_eq (by decide) (by decide) bg_o_533 bg_o_534
theorem bg_c_537 : testOdd (bootStepGen 5175 5 71000000000 7 129375 243672) 51 25 = true := testOdd_split_eq (by decide) (by decide) bg_c_536 bg_o_535
theorem pl_eb_532 : bootGen 5175 5 71000000000 8 25 129375 243672 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_537
theorem pl_h1_531 : (Nat.ble 71000000000 129375 || (bootGen 5175 5 71000000000 8 25) 129375 243672) = true := or_right_true pl_eb_532
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_538_pl : PLift (powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 29 129375 243672 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_538 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 29 129375 243672 10153 = true := pl_h2_538_pl.down
theorem pl_eb_530 : powLoop 23 71000000000 (bootGen 5175 5 71000000000 8 25) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_531 pl_h2_538
theorem pl_h1_529 : (Nat.ble 71000000000 5625 || scanBoot_p23 5625 10153) = true := or_right_true pl_eb_530
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_539_pl : PLift (powLoop 5 71000000000 scanBoot_p23 11 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_539 : powLoop 5 71000000000 scanBoot_p23 11 5625 10153 13 = true := pl_h2_539_pl.down
theorem pl_h2_528 : powLoop 5 71000000000 scanBoot_p23 12 1125 2028 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_529 pl_h2_539
theorem pl_h2_513 : powLoop 5 71000000000 scanBoot_p23 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_514 pl_h2_528
theorem cert_boot_p23 : powLoop 5 71000000000 scanBoot_p23 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_479 pl_h2_513
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_542_pl : PLift ((Nat.ble 1000000000000000000000 5175 || (walk 2 12 4 25) 5175 9672) = true) := ⟨by decide +kernel⟩
theorem pl_h1_542 : (Nat.ble 1000000000000000000000 5175 || (walk 2 12 4 25) 5175 9672) = true := pl_h1_542_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_546_pl : PLift (testOdd (walkStepPred 2 11 4 119025 222859) 6 25 = true) := ⟨by decide +kernel⟩
theorem wk_wo_546 : testOdd (walkStepPred 2 11 4 119025 222859) 6 25 = true := wk_wo_546_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_551_pl : PLift (testOdd (walkStepPred 2 10 3 4403925 8468642) 2 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_551 : testOdd (walkStepPred 2 10 3 4403925 8468642) 2 39 = true := wk_wo_551_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_560_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 43169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_560 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 43169 = true := wk_wo_560_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_561_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 45569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_561 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 45569 = true := wk_wo_561_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_562_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 47969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_562 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 47969 = true := wk_wo_562_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_563_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 50369 = true) := ⟨by decide +kernel⟩
theorem wk_wo_563 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 50369 = true := wk_wo_563_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_564_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 52769 = true) := ⟨by decide +kernel⟩
theorem wk_wo_564 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 52769 = true := wk_wo_564_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_565_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 55169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_565 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 55169 = true := wk_wo_565_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_566_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 57569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_566 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 57569 = true := wk_wo_566_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_567_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 59969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_567 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 59969 = true := wk_wo_567_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_568_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 62369 = true) := ⟨by decide +kernel⟩
theorem wk_wo_568 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 62369 = true := wk_wo_568_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_569_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 64769 = true) := ⟨by decide +kernel⟩
theorem wk_wo_569 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 64769 = true := wk_wo_569_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_570_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 67169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_570 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 67169 = true := wk_wo_570_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_571_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 69569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_571 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 69569 = true := wk_wo_571_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_572_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 71969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_572 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 71969 = true := wk_wo_572_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_573_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 74369 = true) := ⟨by decide +kernel⟩
theorem wk_wo_573 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 74369 = true := wk_wo_573_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_574_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 76769 = true) := ⟨by decide +kernel⟩
theorem wk_wo_574 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 76769 = true := wk_wo_574_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_575_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 79169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_575 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 79169 = true := wk_wo_575_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_576_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 81569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_576 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1200 81569 = true := wk_wo_576_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_577_pl : PLift (testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1186 83969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_577 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 1186 83969 = true := wk_wo_577_pl.down
theorem wk_wc_578 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 2400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wo_560 wk_wo_561
theorem wk_wc_579 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 3600 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_578 wk_wo_562
theorem wk_wc_580 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 4800 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_579 wk_wo_563
theorem wk_wc_581 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 6000 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_580 wk_wo_564
theorem wk_wc_582 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 7200 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_581 wk_wo_565
theorem wk_wc_583 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 8400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_582 wk_wo_566
theorem wk_wc_584 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 9600 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_583 wk_wo_567
theorem wk_wc_585 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 10800 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_584 wk_wo_568
theorem wk_wc_586 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 12000 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_585 wk_wo_569
theorem wk_wc_587 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 13200 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_586 wk_wo_570
theorem wk_wc_588 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 14400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_587 wk_wo_571
theorem wk_wc_589 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 15600 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_588 wk_wo_572
theorem wk_wc_590 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 16800 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_589 wk_wo_573
theorem wk_wc_591 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 18000 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_590 wk_wo_574
theorem wk_wc_592 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 19200 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_591 wk_wo_575
theorem wk_wc_593 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 20400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_592 wk_wo_576
theorem wk_wc_594 : testOdd (walkStepPred 2 8 1 11551495275 23102455376) 21586 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_593 wk_wo_577
theorem wk_ew_559 : walk 2 9 1 (61+2) 11551495275 23102455376 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_594
theorem wk_wh1_558 : (Nat.ble ((10^21-1)/61+1) 11551495275 || (walk 2 9 1 (61+2)) 11551495275 23102455376) = true := or_right_true wk_ew_559
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_595_pl : PLift (powLoop 61 ((10^21-1)/61+1) (walk 2 9 1 (61+2)) 29 11551495275 23102455376 372620248 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_595 : powLoop 61 ((10^21-1)/61+1) (walk 2 9 1 (61+2)) 29 11551495275 23102455376 372620248 = true := wk_wh2_595_pl.down
theorem wk_wp61_557 : powLoop 61 ((10^21-1)/61+1) (walk 2 9 1 (61+2)) 30 189368775 372620248 372620248 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_558 wk_wh2_595
theorem wk_wo_556 : testOdd (walkStepPred 2 9 2 189368775 372620248) 1 61 = true := testOdd_one (or_right_true wk_wp61_557)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_596_pl : PLift (testOdd (walkStepPred 2 9 2 189368775 372620248) 124 63 = true) := ⟨by decide +kernel⟩
theorem wk_wo_596 : testOdd (walkStepPred 2 9 2 189368775 372620248) 124 63 = true := wk_wo_596_pl.down
theorem wk_wc_597 : testOdd (walkStepPred 2 9 2 189368775 372620248) 125 61 = true := testOdd_split_eq (by decide) (by decide) wk_wo_556 wk_wo_596
theorem wk_ew_555 : walk 2 10 2 (43+2) 189368775 372620248 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_597
theorem wk_wh1_554 : (Nat.ble ((10^21-1)/43+1) 189368775 || (walk 2 10 2 (43+2)) 189368775 372620248) = true := or_right_true wk_ew_555
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_598_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 2 10 2 (43+2)) 29 189368775 372620248 8468642 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_598 : powLoop 43 ((10^21-1)/43+1) (walk 2 10 2 (43+2)) 29 189368775 372620248 8468642 = true := wk_wh2_598_pl.down
theorem wk_wp43_553 : powLoop 43 ((10^21-1)/43+1) (walk 2 10 2 (43+2)) 30 4403925 8468642 8468642 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_554 wk_wh2_598
theorem wk_wo_552 : testOdd (walkStepPred 2 10 3 4403925 8468642) 1 43 = true := testOdd_one (or_right_true wk_wp43_553)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_599_pl : PLift (testOdd (walkStepPred 2 10 3 4403925 8468642) 56 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_599 : testOdd (walkStepPred 2 10 3 4403925 8468642) 56 45 = true := wk_wo_599_pl.down
theorem wk_wc_600 : testOdd (walkStepPred 2 10 3 4403925 8468642) 3 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_551 wk_wo_552
theorem wk_wc_601 : testOdd (walkStepPred 2 10 3 4403925 8468642) 59 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_600 wk_wo_599
theorem wk_ew_550 : walk 2 11 3 (37+2) 4403925 8468642 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_601
theorem wk_wh1_549 : (Nat.ble ((10^21-1)/37+1) 4403925 || (walk 2 11 3 (37+2)) 4403925 8468642) = true := or_right_true wk_ew_550
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_602_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 2 11 3 (37+2)) 29 4403925 8468642 222859 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_602 : powLoop 37 ((10^21-1)/37+1) (walk 2 11 3 (37+2)) 29 4403925 8468642 222859 = true := wk_wh2_602_pl.down
theorem wk_wp37_548 : powLoop 37 ((10^21-1)/37+1) (walk 2 11 3 (37+2)) 30 119025 222859 222859 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_549 wk_wh2_602
theorem wk_wo_547 : testOdd (walkStepPred 2 11 4 119025 222859) 1 37 = true := testOdd_one (or_right_true wk_wp37_548)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_603_pl : PLift (testOdd (walkStepPred 2 11 4 119025 222859) 7 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_603 : testOdd (walkStepPred 2 11 4 119025 222859) 7 39 = true := wk_wo_603_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_604_pl : PLift (testOdd (walkStepPred 2 11 4 119025 222859) 30 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_604 : testOdd (walkStepPred 2 11 4 119025 222859) 30 53 = true := wk_wo_604_pl.down
theorem wk_wc_605 : testOdd (walkStepPred 2 11 4 119025 222859) 7 25 = true := testOdd_split_eq (by decide) (by decide) wk_wo_546 wk_wo_547
theorem wk_wc_606 : testOdd (walkStepPred 2 11 4 119025 222859) 14 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_605 wk_wo_603
theorem wk_wc_607 : testOdd (walkStepPred 2 11 4 119025 222859) 44 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_606 wk_wo_604
theorem pl_eb_545 : walk 2 12 4 25 119025 222859 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_607
theorem pl_h1_544 : (Nat.ble 1000000000000000000000 119025 || (walk 2 12 4 25) 119025 222859) = true := or_right_true pl_eb_545
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_608_pl : PLift (powLoop 23 1000000000000000000000 (walk 2 12 4 25) 28 119025 222859 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_608 : powLoop 23 1000000000000000000000 (walk 2 12 4 25) 28 119025 222859 403 = true := pl_h2_608_pl.down
theorem pl_h2_543 : powLoop 23 1000000000000000000000 (walk 2 12 4 25) 29 5175 9672 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_544 pl_h2_608
theorem p2_eb_541 : powLoop 23 1000000000000000000000 (walk 2 12 4 25) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_542 pl_h2_543
theorem p2_h1_540 : (Nat.ble 43478260869565217392 225 || scanWalkE_p23_2 225 403) = true := or_right_true p2_eb_541
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_612_pl : PLift ((Nat.ble 1000000000000000000000 129375 || (walk 2 12 4 25) 129375 243672) = true) := ⟨by decide +kernel⟩
theorem pl_h1_612 : (Nat.ble 1000000000000000000000 129375 || (walk 2 12 4 25) 129375 243672) = true := pl_h1_612_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_616_pl : PLift (testOdd (walkStepPred 2 11 4 2975625 5614609) 9 25 = true) := ⟨by decide +kernel⟩
theorem wk_wo_616 : testOdd (walkStepPred 2 11 4 2975625 5614609) 9 25 = true := wk_wo_616_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_617_pl : PLift (testOdd (walkStepPred 2 11 4 2975625 5614609) 42 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_617 : testOdd (walkStepPred 2 11 4 2975625 5614609) 42 43 = true := wk_wo_617_pl.down
theorem wk_wc_618 : testOdd (walkStepPred 2 11 4 2975625 5614609) 51 25 = true := testOdd_split_eq (by decide) (by decide) wk_wo_616 wk_wo_617
theorem pl_eb_615 : walk 2 12 4 25 2975625 5614609 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_618
theorem pl_h1_614 : (Nat.ble 1000000000000000000000 2975625 || (walk 2 12 4 25) 2975625 5614609) = true := or_right_true pl_eb_615
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_619_pl : PLift (powLoop 23 1000000000000000000000 (walk 2 12 4 25) 28 2975625 5614609 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_619 : powLoop 23 1000000000000000000000 (walk 2 12 4 25) 28 2975625 5614609 10153 = true := pl_h2_619_pl.down
theorem pl_h2_613 : powLoop 23 1000000000000000000000 (walk 2 12 4 25) 29 129375 243672 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_614 pl_h2_619
theorem p2_eb_611 : powLoop 23 1000000000000000000000 (walk 2 12 4 25) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_612 pl_h2_613
theorem p2_h1_610 : (Nat.ble 43478260869565217392 5625 || scanWalkE_p23_2 5625 10153) = true := or_right_true p2_eb_611
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_620_pl : PLift (powLoop2 5 43478260869565217392 scanWalkE_p23_2 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_620 : powLoop2 5 43478260869565217392 scanWalkE_p23_2 13 140625 253903 13 = true := p2_h2_620_pl.down
theorem p2_h2_609 : powLoop2 5 43478260869565217392 scanWalkE_p23_2 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_610 p2_h2_620
theorem cert_walkE_p23_2 : powLoop2 5 43478260869565217392 scanWalkE_p23_2 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_540 p2_h2_609
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_623_pl : PLift ((Nat.ble 1000000000000000000000 5175 || (walk 22 12 4 25) 5175 9672) = true) := ⟨by decide +kernel⟩
theorem pl_h1_623 : (Nat.ble 1000000000000000000000 5175 || (walk 22 12 4 25) 5175 9672) = true := pl_h1_623_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_627_pl : PLift (testOdd (walkStepPred 22 11 4 119025 222859) 6 25 = true) := ⟨by decide +kernel⟩
theorem wk_wo_627 : testOdd (walkStepPred 22 11 4 119025 222859) 6 25 = true := wk_wo_627_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_632_pl : PLift (testOdd (walkStepPred 22 10 3 4403925 8468642) 2 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_632 : testOdd (walkStepPred 22 10 3 4403925 8468642) 2 39 = true := wk_wo_632_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_641_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 43169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_641 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 43169 = true := wk_wo_641_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_642_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 45569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_642 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 45569 = true := wk_wo_642_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_643_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 47969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_643 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 47969 = true := wk_wo_643_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_644_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 50369 = true) := ⟨by decide +kernel⟩
theorem wk_wo_644 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 50369 = true := wk_wo_644_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_645_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 52769 = true) := ⟨by decide +kernel⟩
theorem wk_wo_645 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 52769 = true := wk_wo_645_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_646_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 55169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_646 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 55169 = true := wk_wo_646_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_647_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 57569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_647 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 57569 = true := wk_wo_647_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_648_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 59969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_648 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 59969 = true := wk_wo_648_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_649_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 62369 = true) := ⟨by decide +kernel⟩
theorem wk_wo_649 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 62369 = true := wk_wo_649_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_650_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 64769 = true) := ⟨by decide +kernel⟩
theorem wk_wo_650 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 64769 = true := wk_wo_650_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_651_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 67169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_651 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 67169 = true := wk_wo_651_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_652_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 69569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_652 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 69569 = true := wk_wo_652_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_653_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 71969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_653 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 71969 = true := wk_wo_653_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_654_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 74369 = true) := ⟨by decide +kernel⟩
theorem wk_wo_654 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 74369 = true := wk_wo_654_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_655_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 76769 = true) := ⟨by decide +kernel⟩
theorem wk_wo_655 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 76769 = true := wk_wo_655_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_656_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 79169 = true) := ⟨by decide +kernel⟩
theorem wk_wo_656 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 79169 = true := wk_wo_656_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_657_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 81569 = true) := ⟨by decide +kernel⟩
theorem wk_wo_657 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1200 81569 = true := wk_wo_657_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_658_pl : PLift (testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1186 83969 = true) := ⟨by decide +kernel⟩
theorem wk_wo_658 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 1186 83969 = true := wk_wo_658_pl.down
theorem wk_wc_659 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 2400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wo_641 wk_wo_642
theorem wk_wc_660 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 3600 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_659 wk_wo_643
theorem wk_wc_661 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 4800 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_660 wk_wo_644
theorem wk_wc_662 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 6000 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_661 wk_wo_645
theorem wk_wc_663 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 7200 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_662 wk_wo_646
theorem wk_wc_664 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 8400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_663 wk_wo_647
theorem wk_wc_665 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 9600 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_664 wk_wo_648
theorem wk_wc_666 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 10800 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_665 wk_wo_649
theorem wk_wc_667 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 12000 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_666 wk_wo_650
theorem wk_wc_668 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 13200 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_667 wk_wo_651
theorem wk_wc_669 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 14400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_668 wk_wo_652
theorem wk_wc_670 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 15600 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_669 wk_wo_653
theorem wk_wc_671 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 16800 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_670 wk_wo_654
theorem wk_wc_672 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 18000 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_671 wk_wo_655
theorem wk_wc_673 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 19200 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_672 wk_wo_656
theorem wk_wc_674 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 20400 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_673 wk_wo_657
theorem wk_wc_675 : testOdd (walkStepPred 22 8 1 11551495275 23102455376) 21586 43169 = true := testOdd_split_eq (by decide) (by decide) wk_wc_674 wk_wo_658
theorem wk_ew_640 : walk 22 9 1 (61+2) 11551495275 23102455376 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_675
theorem wk_wh1_639 : (Nat.ble ((10^21-1)/61+1) 11551495275 || (walk 22 9 1 (61+2)) 11551495275 23102455376) = true := or_right_true wk_ew_640
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_676_pl : PLift (powLoop 61 ((10^21-1)/61+1) (walk 22 9 1 (61+2)) 29 11551495275 23102455376 372620248 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_676 : powLoop 61 ((10^21-1)/61+1) (walk 22 9 1 (61+2)) 29 11551495275 23102455376 372620248 = true := wk_wh2_676_pl.down
theorem wk_wp61_638 : powLoop 61 ((10^21-1)/61+1) (walk 22 9 1 (61+2)) 30 189368775 372620248 372620248 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_639 wk_wh2_676
theorem wk_wo_637 : testOdd (walkStepPred 22 9 2 189368775 372620248) 1 61 = true := testOdd_one (or_right_true wk_wp61_638)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_677_pl : PLift (testOdd (walkStepPred 22 9 2 189368775 372620248) 124 63 = true) := ⟨by decide +kernel⟩
theorem wk_wo_677 : testOdd (walkStepPred 22 9 2 189368775 372620248) 124 63 = true := wk_wo_677_pl.down
theorem wk_wc_678 : testOdd (walkStepPred 22 9 2 189368775 372620248) 125 61 = true := testOdd_split_eq (by decide) (by decide) wk_wo_637 wk_wo_677
theorem wk_ew_636 : walk 22 10 2 (43+2) 189368775 372620248 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_678
theorem wk_wh1_635 : (Nat.ble ((10^21-1)/43+1) 189368775 || (walk 22 10 2 (43+2)) 189368775 372620248) = true := or_right_true wk_ew_636
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_679_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 22 10 2 (43+2)) 29 189368775 372620248 8468642 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_679 : powLoop 43 ((10^21-1)/43+1) (walk 22 10 2 (43+2)) 29 189368775 372620248 8468642 = true := wk_wh2_679_pl.down
theorem wk_wp43_634 : powLoop 43 ((10^21-1)/43+1) (walk 22 10 2 (43+2)) 30 4403925 8468642 8468642 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_635 wk_wh2_679
theorem wk_wo_633 : testOdd (walkStepPred 22 10 3 4403925 8468642) 1 43 = true := testOdd_one (or_right_true wk_wp43_634)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_680_pl : PLift (testOdd (walkStepPred 22 10 3 4403925 8468642) 56 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_680 : testOdd (walkStepPred 22 10 3 4403925 8468642) 56 45 = true := wk_wo_680_pl.down
theorem wk_wc_681 : testOdd (walkStepPred 22 10 3 4403925 8468642) 3 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_632 wk_wo_633
theorem wk_wc_682 : testOdd (walkStepPred 22 10 3 4403925 8468642) 59 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_681 wk_wo_680
theorem wk_ew_631 : walk 22 11 3 (37+2) 4403925 8468642 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_682
theorem wk_wh1_630 : (Nat.ble ((10^21-1)/37+1) 4403925 || (walk 22 11 3 (37+2)) 4403925 8468642) = true := or_right_true wk_ew_631
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_683_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 22 11 3 (37+2)) 29 4403925 8468642 222859 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_683 : powLoop 37 ((10^21-1)/37+1) (walk 22 11 3 (37+2)) 29 4403925 8468642 222859 = true := wk_wh2_683_pl.down
theorem wk_wp37_629 : powLoop 37 ((10^21-1)/37+1) (walk 22 11 3 (37+2)) 30 119025 222859 222859 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_630 wk_wh2_683
theorem wk_wo_628 : testOdd (walkStepPred 22 11 4 119025 222859) 1 37 = true := testOdd_one (or_right_true wk_wp37_629)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_684_pl : PLift (testOdd (walkStepPred 22 11 4 119025 222859) 11 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_684 : testOdd (walkStepPred 22 11 4 119025 222859) 11 39 = true := wk_wo_684_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_685_pl : PLift (testOdd (walkStepPred 22 11 4 119025 222859) 26 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_685 : testOdd (walkStepPred 22 11 4 119025 222859) 26 61 = true := wk_wo_685_pl.down
theorem wk_wc_686 : testOdd (walkStepPred 22 11 4 119025 222859) 7 25 = true := testOdd_split_eq (by decide) (by decide) wk_wo_627 wk_wo_628
theorem wk_wc_687 : testOdd (walkStepPred 22 11 4 119025 222859) 18 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_686 wk_wo_684
theorem wk_wc_688 : testOdd (walkStepPred 22 11 4 119025 222859) 44 25 = true := testOdd_split_eq (by decide) (by decide) wk_wc_687 wk_wo_685
theorem pl_eb_626 : walk 22 12 4 25 119025 222859 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_688
theorem pl_h1_625 : (Nat.ble 1000000000000000000000 119025 || (walk 22 12 4 25) 119025 222859) = true := or_right_true pl_eb_626
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_689_pl : PLift (powLoop 23 1000000000000000000000 (walk 22 12 4 25) 28 119025 222859 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_689 : powLoop 23 1000000000000000000000 (walk 22 12 4 25) 28 119025 222859 403 = true := pl_h2_689_pl.down
theorem pl_h2_624 : powLoop 23 1000000000000000000000 (walk 22 12 4 25) 29 5175 9672 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_625 pl_h2_689
theorem p2_eb_622 : powLoop 23 1000000000000000000000 (walk 22 12 4 25) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_623 pl_h2_624
theorem p2_h1_621 : (Nat.ble 43478260869565217392 225 || scanWalkE_p23_22 225 403) = true := or_right_true p2_eb_622
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_693_pl : PLift ((Nat.ble 1000000000000000000000 129375 || (walk 22 12 4 25) 129375 243672) = true) := ⟨by decide +kernel⟩
theorem pl_h1_693 : (Nat.ble 1000000000000000000000 129375 || (walk 22 12 4 25) 129375 243672) = true := pl_h1_693_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_697_pl : PLift (testOdd (walkStepPred 22 11 4 2975625 5614609) 9 25 = true) := ⟨by decide +kernel⟩
theorem wk_wo_697 : testOdd (walkStepPred 22 11 4 2975625 5614609) 9 25 = true := wk_wo_697_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_698_pl : PLift (testOdd (walkStepPred 22 11 4 2975625 5614609) 42 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_698 : testOdd (walkStepPred 22 11 4 2975625 5614609) 42 43 = true := wk_wo_698_pl.down
theorem wk_wc_699 : testOdd (walkStepPred 22 11 4 2975625 5614609) 51 25 = true := testOdd_split_eq (by decide) (by decide) wk_wo_697 wk_wo_698
theorem pl_eb_696 : walk 22 12 4 25 2975625 5614609 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_699
theorem pl_h1_695 : (Nat.ble 1000000000000000000000 2975625 || (walk 22 12 4 25) 2975625 5614609) = true := or_right_true pl_eb_696
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_700_pl : PLift (powLoop 23 1000000000000000000000 (walk 22 12 4 25) 28 2975625 5614609 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_700 : powLoop 23 1000000000000000000000 (walk 22 12 4 25) 28 2975625 5614609 10153 = true := pl_h2_700_pl.down
theorem pl_h2_694 : powLoop 23 1000000000000000000000 (walk 22 12 4 25) 29 129375 243672 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_695 pl_h2_700
theorem p2_eb_692 : powLoop 23 1000000000000000000000 (walk 22 12 4 25) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_693 pl_h2_694
theorem p2_h1_691 : (Nat.ble 43478260869565217392 5625 || scanWalkE_p23_22 5625 10153) = true := or_right_true p2_eb_692
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_701_pl : PLift (powLoop2 5 43478260869565217392 scanWalkE_p23_22 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_701 : powLoop2 5 43478260869565217392 scanWalkE_p23_22 13 140625 253903 13 = true := p2_h2_701_pl.down
theorem p2_h2_690 : powLoop2 5 43478260869565217392 scanWalkE_p23_22 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_691 p2_h2_701
theorem cert_walkE_p23_22 : powLoop2 5 43478260869565217392 scanWalkE_p23_22 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_621 p2_h2_690

theorem solve_H234_common {p v5 e : ℕ} {ys : Coordinates} {gaps : List ℕ}
    {g v_lo r_len minM mult capB capWOut mr : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hv5 : 2 ≤ v5) (he : 1 ≤ e)
    (fit : TailFits (p + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : mr ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * p^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * p^e * number ys) < 13 * powerSum 5 v5 * powerSum p e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * p^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)) ≤ 9 * 5^v5 * p^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)))
    (hminM : minM = 225 * p)
    (hcap : mult * 10^21 ≤ capB * capB)
    (hcap_le : capB ≤ 10^21)
    (hfuel : capB ≤ 225 * p * 9^8)
    (hcapW : 1000000000000000000000 ≤ capWOut * p)
    (hcapB5 : capB ≤ 9 * 5^15)
    (hgb : ∀ z ∈ gaps, z ≤ g)
    (hg_lt : g < 13 * 31 * (p + 1))
    (hsc0 : Scaled32 gaps (9 * 5^v5 * p^e))
    (hnr : noRun gaps r_len = true)
    (hvlo : g < v_lo * (p + 2))
    (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (hminM_le : minM ≤ capB)
    (hboot : powLoop 5 capB (fun m s => powers p capB m s (bootGen minM mult capB 8 (p + 2))) 14 45 78 13 = true)
    (hwalkE : ∀ z ∈ gaps, 2 ∣ z →
      powLoop2 5 capWOut (fun m s => powers p 1000000000000000000000 m s (walk z 12 mr (p + 2))) 15 225 403 13 = true)
    (hwalkO : ∀ z ∈ gaps, 2 ∣ z → 3 ∣ z →
      powLoop2 5 capWOut (fun m s => powers p 1000000000000000000000 m s (walk z 12 mr (p + 2))) 15 1125 2028 13 = true) :
    ∃ T ⊆ (9 * 5^v5 * p^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys) := by
  have hp_pos : 0 < p := hp.pos
  have hmp : 0 < 9 * 5^v5 * p^e := by positivity
  have hpref : Prefix (p + 2) (9 * 5^v5 * p^e) (13 * powerSum 5 v5 * powerSum p e) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have hp' := h5.extend (j := e) (by omega : 5 + 2 ≤ p) hp
    simpa only [one_mul, show (3^2 : ℕ) = 9 by decide, show powerSum 3 2 = 13 by decide] using hp'
  have hfuel_m : capB ≤ 9 * 5^v5 * p^e * 9^8 := by
    have h5p : 25 ≤ 5^v5 := by rw [show (25 : ℕ) = 5^2 by decide]; exact Nat.pow_le_pow_right (by decide) hv5
    have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
    have h1 : 225 * p ≤ 9 * 5^v5 * p^e := by
      calc 225 * p = 9 * 25 * p := by ring
        _ ≤ 9 * 5^v5 * p^e := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5p) hpe
    exact hfuel.trans (Nat.mul_le_mul_right _ h1)
  have hok : 9 * 5^v5 * p^e < capB → bootGen minM mult capB 8 (p + 2) (9 * 5^v5 * p^e) (13 * powerSum 5 v5 * powerSum p e) = true := by
    intro hlt
    have hlt5 : 9 * 5^v5 < capB := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
    have hv5_le14 : v5 - 1 ≤ 14 := by
      by_contra! bad
      have hge : 9 * 5^15 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hb5 := powers2_sound (by decide : 5 ≤ 5) hv5 (by decide : 0 < 9) hv5_le14 hlt5 (by decide) (by decide) hboot
    exact powers_sound (by omega) he (by positivity) hcap_le hlt hb5
  obtain ⟨u, hu, hcov_n⟩ := scale_tail_gen hgb hnr hvlo hmult hcap hcap_le hminM_le hsc0 hmp hpref (by omega) fit lu hfuel_m hok hnlt hab hprim
  let z := 13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)
  by_cases hz : z ∈ gaps
  · obtain _ | ⟨⟨t, et⟩, ys'⟩ := ys
    · exact absurd rfl hne
    have hlt_mp : 9 * 5^v5 * p^e < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (tail_pos fit)).trans_lt hnlt
    have hlt_5 : 9 * 5^v5 < capWOut := by
      have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
      have h1 : 9 * 5^v5 * p ≤ 9 * 5^v5 * p^e := Nat.mul_le_mul_left _ hpe
      have h2 : 9 * 5^v5 * p < capWOut * p := (h1.trans_lt hlt_mp).trans_le hcapW
      exact Nat.lt_of_mul_lt_mul_right h2
    have hw : walk z 12 mr (p + 2) (9 * 5^v5 * p^e) (13 * powerSum 5 v5 * powerSum p e) = true := by
      rcases Nat.even_or_odd v5 with hev | hod
      · obtain ⟨k5, hk5⟩ := hev
        have hwk_top := hwalkE z hz h2E
        have hk_lt15 : k5 - 1 < 15 := by
          by_contra! bad
          have hge : 9 * 5^32 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
          have hbig : 1000000000000000000000 < 9 * 5^32 := by norm_num
          have hlt21 : 9 * 5^v5 < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt_mp
          omega
        have heq5 : 2 + 2 * (k5 - 1) = v5 := by omega
        have hmid := powLoop2_sound (p := 5) (cap := capWOut) (M := 9) (s₀ := 13) (e0 := 2) (r := k5 - 1)
          (by decide) hk_lt15 (by rwa [heq5]) (by decide) (by decide) hwk_top
        rw [heq5] at hmid
        exact powers_sound (by omega) he (by positivity) (by decide) hlt_mp hmid
      · obtain ⟨k5, hk5⟩ := hod
        have hwk_top := hwalkO z hz h2E (h3E_odd ⟨k5, hk5⟩)
        have hk_lt15 : k5 - 1 < 15 := by
          by_contra! bad
          have hge : 9 * 5^33 ≤ 9 * 5^v5 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
          have hbig : 1000000000000000000000 < 9 * 5^33 := by norm_num
          have hlt21 : 9 * 5^v5 < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt_mp
          omega
        have heq5 : 3 + 2 * (k5 - 1) = v5 := by omega
        have hmid := powLoop2_sound (p := 5) (cap := capWOut) (M := 9) (s₀ := 13) (e0 := 3) (r := k5 - 1)
          (by decide) hk_lt15 (by rwa [heq5]) (by decide) (by decide) hwk_top
        rw [heq5] at hmid
        exact powers_sound (by omega) he (by positivity) (by decide) hlt_mp hmid
    have hz_pos : 0 < z := by dsimp only [z]; omega
    have hs_gt : z < 13 * powerSum 5 v5 * powerSum p e := by
      have hzg : z ≤ g := hgb z hz
      have h5_s : 31 ≤ powerSum 5 v5 := by
        have go : ∀ a, 2 ≤ a → powerSum 5 2 ≤ powerSum 5 a := by
          intro a ha; induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with heq | hlt'
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        have := go v5 hv5
        have : powerSum 5 2 = 31 := by decide
        omega
      have hp_s : p + 1 ≤ powerSum p e := by
        have go : ∀ a, 1 ≤ a → powerSum p 1 ≤ powerSum p a := by
          intro a ha; induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with heq | hlt'
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using go e he
      have h1 : 13 * 31 * (p + 1) ≤ 13 * powerSum 5 v5 * powerSum p e :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 13 h5_s) hp_s
      omega
    have heq : 13 * powerSum 5 v5 * powerSum p e * divisorSum ((t, et) :: ys') =
        2 * (9 * 5^v5 * p^e * number ((t, et) :: ys')) + z := by dsimp only [z]; omega
    exact False.elim (walk_sound hw hmin (by omega) hmp hs_gt hz_pos fit rep lu lu hnlt heq)
  · exact hcov_n z (by dsimp only [z]; omega) hz

theorem solve_H234_prime {p v5 e : ℕ} {ys : Coordinates} {gaps : List ℕ}
    {g v_lo r_len minM mult capB capWOut mr k n_cov last : ℕ} {L D : List ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hv5 : 2 ≤ v5) (he : 1 ≤ e)
    (fit : TailFits (p + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : mr ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * p^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * p^e * number ys) < 13 * powerSum 5 v5 * powerSum p e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * p^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)) ≤ 9 * 5^v5 * p^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys)))
    (hminM : minM = 225 * p)
    (hcap : mult * 10^21 ≤ capB * capB)
    (hcap_le : capB ≤ 10^21)
    (hfuel : capB ≤ 225 * p * 9^8)
    (hcapW : 1000000000000000000000 ≤ capWOut * p)
    (hcapB5 : capB ≤ 9 * 5^15)
    (hseed : seedCheck32 gaps (225 * p) g k n_cov last L D [5, p])
    (hnr : noRun gaps r_len = true)
    (hvlo : g < v_lo * (p + 2))
    (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (hminM_le : minM ≤ capB)
    (hsafe5 : 3 * ((g + 9) * 5) ≤ 2 * (225 * p))
    (hsafep : 3 * ((g + 9) * p) ≤ 2 * (225 * p))
    (hboot : powLoop 5 capB (fun m s => powers p capB m s (bootGen minM mult capB 8 (p + 2))) 14 45 78 13 = true)
    (hwalkE : ∀ z ∈ gaps, 2 ∣ z →
      powLoop2 5 capWOut (fun m s => powers p 1000000000000000000000 m s (walk z 12 mr (p + 2))) 15 225 403 13 = true)
    (hwalkO : ∀ z ∈ gaps, 2 ∣ z → 3 ∣ z →
      powLoop2 5 capWOut (fun m s => powers p 1000000000000000000000 m s (walk z 12 mr (p + 2))) 15 1125 2028 13 = true) :
    ∃ T ⊆ (9 * 5^v5 * p^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys) := by
  have hp_pos : 0 < p := hp.pos
  obtain ⟨hgb, hcov, hle, hbk⟩ := seed_to_cov hseed
  have hbase : Scaled32 gaps (225 * p) := ⟨n_cov, hle, hcov⟩
  have s5 := lift_powers32 (dvd_refl _) (by positivity) hbase Nat.prime_five
    (small_reserve_gen hgb Nat.prime_five (hbk 5 (by simp)) hsafe5) (v5 - 2)
  have sp := lift_powers32 (dvd_mul_right (225 * p) (5^(v5 - 2))) (by positivity) s5 hp
    (small_reserve_gen hgb hp (hbk p (by simp)) hsafep) (e - 1)
  have hsc0 : Scaled32 gaps (9 * 5^v5 * p^e) := by
    have e5 : 5^v5 = 25 * 5^(v5 - 2) := by rw [show (25 : ℕ) = 5^2 by decide, ← pow_add, show 2 + (v5 - 2) = v5 by omega]
    have ep' : p^e = p * p^(e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    rw [e5, ep']; convert sp using 1; ring
  have hg_lt : g < 13 * 31 * (p + 1) := by
    have : 3 * (g + 9) ≤ 450 := Nat.le_of_mul_le_mul_right (by linarith [hsafep]) hp.pos
    omega
  exact solve_H234_common hp hp17 hv5 he fit rep hne hmin lu hnlt hab hprim h4E h2E h3E_odd
    hminM hcap hcap_le hfuel hcapW hcapB5 hgb hg_lt hsc0 hnr hvlo hmult hminM_le hboot hwalkE hwalkO


private theorem prime_p17 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (17 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 3 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 17^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 17^e * number ys) < 13 * powerSum 5 v5 * powerSum 17 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 17^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 17 e * divisorSum ys - 2 * (9 * 5^v5 * 17^e * number ys)) ≤ 9 * 5^v5 * 17^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 17 e * divisorSum ys - 2 * (9 * 5^v5 * 17^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 17 e * divisorSum ys - 2 * (9 * 5^v5 * 17^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 17^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 17 e * divisorSum ys - 2 * (9 * 5^v5 * 17^e * number ys) :=
  solve_H234_prime (p := 17) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p17)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 3825) (mult := 5) (capB := 71000000000)
    (capWOut := 58823529411764705883) (mr := 3) (k := 38) (n_cov := 3417) (last := 17) (L := [1, 3, 5, 9, 15, 17]) (D := [25, 45, 51, 75, 85, 153, 225, 255, 425, 765, 1275])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p17_pl.down norun_p17_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p17 (fun z hz h2 => by
      have hz_ok : z = 2 := by
        simp only [gaps_p17, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      subst hz_ok; exact cert_walkE_p17_2) (fun z hz h2 h3 => by simp only [gaps_p17, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem prime_p19 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (19 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 19^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 19^e * number ys) < 13 * powerSum 5 v5 * powerSum 19 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 19^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 19 e * divisorSum ys - 2 * (9 * 5^v5 * 19^e * number ys)) ≤ 9 * 5^v5 * 19^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 19 e * divisorSum ys - 2 * (9 * 5^v5 * 19^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 19 e * divisorSum ys - 2 * (9 * 5^v5 * 19^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 19^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 19 e * divisorSum ys - 2 * (9 * 5^v5 * 19^e * number ys) :=
  solve_H234_prime (p := 19) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p19)
    (g := 11) (v_lo := 1) (r_len := 1) (minM := 4275) (mult := 5) (capB := 71000000000)
    (capWOut := 52631578947368421053) (mr := 4) (k := 65) (n_cov := 3773) (last := 25) (L := [1, 3, 5, 9, 15, 19, 25]) (D := [45, 57, 75, 95, 171, 225, 285, 475, 855, 1425])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p19_pl.down norun_p19_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p19 (fun z hz h2 => by
      have hz_ok : z = 2 := by
        simp only [gaps_p19, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      subst hz_ok; exact cert_walkE_p19_2) (fun z hz h2 h3 => by simp only [gaps_p19, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem prime_p23 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (23 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 23^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 23^e * number ys) < 13 * powerSum 5 v5 * powerSum 23 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 23^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 23 e * divisorSum ys - 2 * (9 * 5^v5 * 23^e * number ys)) ≤ 9 * 5^v5 * 23^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 23 e * divisorSum ys - 2 * (9 * 5^v5 * 23^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 23 e * divisorSum ys - 2 * (9 * 5^v5 * 23^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 23^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 23 e * divisorSum ys - 2 * (9 * 5^v5 * 23^e * number ys) :=
  solve_H234_prime (p := 23) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p23)
    (g := 22) (v_lo := 1) (r_len := 1) (minM := 5175) (mult := 5) (capB := 71000000000)
    (capWOut := 43478260869565217392) (mr := 4) (k := 103) (n_cov := 4474) (last := 45) (L := [1, 3, 5, 9, 15, 23, 25, 45]) (D := [69, 75, 115, 207, 225, 345, 575, 1035, 1725])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p23_pl.down norun_p23_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p23 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 := by
        simp only [gaps_p23, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p23_2
      · subst hz_ok_0; exact cert_walkE_p23_22) (fun z hz h2 h3 => by simp only [gaps_p23, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b)
    (hb5 : 2 ≤ b.factorization 5) (hor : 17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b)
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
  have tail1_7 : TailFits 7 xs1 := tail.2.2.2.2.2
  have len1 : 4 ≤ xs1.length := by simp only [List.length_cons] at len; omega
  have single1 : LastSingle xs1 := by
    cases xs1 with
    | nil => simp at len1
    | cons _ _ => exact single
  obtain _ | ⟨⟨p, e⟩, xs2⟩ := xs1
  · simp at len1
  have hp_ge17 : 17 ≤ p := by
    have hpmem : (p, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpr : p.Prime := tail1_7.2.2.1
    have hpdvd : p ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
    have hp_lt_q : p < q := by
      have hqmem' : (q, n.factorization q) ∈ (p, e) :: xs2 := by
        rcases List.mem_cons.mp qmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · exact h
      rcases List.mem_cons.mp hqmem' with h | h
      · have hpeq : p = q := (congrArg Prod.fst h).symm
        have hlen_gt : 1 < ((p, e) :: xs2).length := by omega
        obtain _ | ⟨y, _⟩ := xs2
        · simp at hlen_gt
        have hy_gt : p < y.1 := (List.pairwise_cons.mp sorted1).1 y List.mem_cons_self
        have hy_le : y.1 ≤ q := xmax y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        omega
      · exact (List.pairwise_cons.mp sorted1).1 _ h
    have hpb : p ∣ b := by
      rcases hpr.dvd_mul.mp hpdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h; omega
    have h7 : 7 ≤ p := tail1_7.1
    obtain ⟨kp, hkp⟩ := tail1_7.2.2.2.1
    have : p ≠ 7 := fun h => hn7b (h ▸ hpb)
    have : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have : p ≠ 11 := fun h => hn11b (h ▸ hpb)
    have : p ≠ 13 := fun h => hn13b (h ▸ hpb)
    have : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    omega
  have tail1 : TailFits 17 ((p, e) :: xs2) := ⟨hp_ge17, by omega, tail1_7.2.2⟩
  have tail2 : TailFits (p + 2) xs2 := tail1.2.2.2.2.2
  have hp_pr : p.Prime := tail1.2.2.1
  have he_pos : 1 ≤ e := tail1.2.2.2.2.1
  have len2 : 3 ≤ xs2.length := by simp only [List.length_cons] at len1; omega
  have single2 : LastSingle xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons _ _ => exact single1
  obtain ⟨ne, sig, half⟩ := cofactor_facts_45 bound odd abundant primitive hn3 hv5 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have h2_E : 2 ∣ ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) := by
    have h2_div : 2 ∣ divisorSum ((p, e) :: xs2) :=
      two_dvd_divisorSum_of_lastSingle (List.cons_ne_nil _ _) tail1 single1
    have h2_sig : 2 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]; exact dvd_mul_of_dvd_right h2_div _
    exact Nat.dvd_sub h2_sig (dvd_mul_right 2 (b * q))
  have lu1 : ((p, e) :: xs2).length ≤ 12 := by
    by_contra! bad
    have h0 : 45 * pMin 17 13 ≤ b * q := by
      rw [ne]
      have h5p : 5 ≤ 5^v5 := Nat.le_self_pow (by omega) 5
      have hm_ge : 45 ≤ 9 * 5^v5 := by linarith [Nat.mul_le_mul_left 9 h5p]
      have hpm : pMin 17 13 ≤ number ((p, e) :: xs2) :=
        (pMin_mono_length (by decide : 1 ≤ 17) (by omega)).trans (pMin_le tail1)
      exact Nat.mul_le_mul hm_ge hpm
    exact (by decide +kernel : ¬ 45 * pMin 17 13 < 10^21) (h0.trans_lt bound)
  have hge7_of_gt17 : 19 ≤ p → 4 ≤ xs2.length := by
    intro hp19
    have hn11n : ¬ 11 ∣ b * q := by
      intro hd
      have hmem : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · have := (List.pairwise_cons.mp sorted1).1 _ h; dsimp only at this; omega
    have hn17n : ¬ 17 ∣ b * q := by
      intro hd
      have hmem : (17, n.factorization 17) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · have := (List.pairwise_cons.mp sorted1).1 _ h; dsimp only at this; omega
    have hne6 : (b * q).primeFactors.card ≠ 6 := fun h => by
      rcases h6 h with h11 | h17
      · exact hn11n h11
      · exact hn17n h17
    have hcard := primeCoordinates_length n
    rw [coords] at hcard; dsimp only [n] at hcard
    simp only [List.length_cons] at hcard
    omega

  have hv5_2 : 2 ≤ v5 := by omega
  have hxs2_ne : xs2 ≠ [] := by intro h; rw [h] at len2; simp at len2
  have hlu_xs2 : xs2.length ≤ 12 := by simp only [List.length_cons] at lu1; omega
  have hmin_xs2 : (if p = 17 then 3 else 4) ≤ xs2.length := by
    by_cases hp17 : p = 17
    · simp only [hp17, ↓reduceIte]; exact len2
    · simp only [hp17, ↓reduceIte]
      have hp19 : 19 ≤ p := by obtain ⟨kp, hkp⟩ := tail1.2.2.2.1; omega
      exact hge7_of_gt17 hp19
  have hne_p : b * q = 9 * 5^v5 * p^e * number xs2 := by rw [ne, number_cons]; dsimp only; ring
  have hsig_p : ∑ d ∈ (b * q).divisors, d = 13 * powerSum 5 v5 * powerSum p e * divisorSum xs2 := by
    have hds : divisorSum ((p, e) :: xs2) = powerSum p e * divisorSum xs2 := rfl
    rw [sig, hds]; ring
  have hnlt_p : 9 * 5^v5 * p^e * number xs2 < 10^21 := by rwa [← hne_p]
  have hab_p : 2 * (9 * 5^v5 * p^e * number xs2) < 13 * powerSum 5 v5 * powerSum p e * divisorSum xs2 := by
    rwa [← hne_p, ← hsig_p]
  have hprim_p : ∀ d ∈ (9 * 5^v5 * p^e * number xs2).properDivisors, d.Deficient := by rwa [← hne_p]
  have h4E_p : 4 * (13 * powerSum 5 v5 * powerSum p e * divisorSum xs2 - 2 * (9 * 5^v5 * p^e * number xs2)) ≤ 9 * 5^v5 * p^e * number xs2 := by
    rwa [← hne_p, ← hsig_p]
  have h2E_p : 2 ∣ (13 * powerSum 5 v5 * powerSum p e * divisorSum xs2 - 2 * (9 * 5^v5 * p^e * number xs2)) := by
    rwa [← hne_p, ← hsig_p]
  have h3E_odd_p : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum p e * divisorSum xs2 - 2 * (9 * 5^v5 * p^e * number xs2)) := by
    intro ho5
    have h3p := three_dvd_powerSum_of_odd (by decide : 5 % 3 = 2) ho5
    have h3s : 3 ∣ ∑ d ∈ (b * q).divisors, d := by
      rw [sig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3p _) _
    have h3e := Nat.dvd_sub h3s (dvd_mul_of_dvd_right three_n 2)
    rwa [hsig_p, hne_p] at h3e
  have hp_le23 : p ≤ 23 := by
    have hmem_le : ∀ r, 7 ≤ r → r.Prime → r ∣ b → p ≤ r := by
      intro r hr7 hr hrb
      have hrm : (r, n.factorization r) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left hrb _, np.ne'⟩, rfl⟩
      rw [coords] at hrm
      rcases List.mem_cons.mp hrm with h | h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · exact ((List.pairwise_cons.mp sorted1).1 _ h).le
    rcases hor with d17 | d19 | d23
    · exact (hmem_le 17 (by decide) (by decide) d17).trans (by decide)
    · exact (hmem_le 19 (by decide) (by decide) d19).trans (by decide)
    · exact hmem_le 23 (by decide) (by decide) d23
  have hp_mem : p = 17 ∨ p = 19 ∨ p = 23 := by
    have hchk : ∀ x ≤ 23, 17 ≤ x → x.Prime → x = 17 ∨ x = 19 ∨ x = 23 := by decide +kernel
    exact hchk p hp_le23 hp_ge17 hp_pr
  rw [hsig_p, hne_p]
  rcases hp_mem with rfl | hp_m_0
  · exact prime_p17 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_0 with rfl | hp_m_1
  · exact prime_p19 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  · subst hp_m_1; exact prime_p23 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hor hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hor hb hq largest bound odd abundant primitive three_n hgt4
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
