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

def scanBoot_p29 (m s : ℕ) : Bool := powers 29 90000000000 m s (bootGen 6525 8 90000000000 8 31)
def scanWalkE_p29_2 (m s : ℕ) : Bool := powers 29 1000000000000000000000 m s (walk 2 12 4 31)
def scanWalkE_p29_22 (m s : ℕ) : Bool := powers 29 1000000000000000000000 m s (walk 22 12 4 31)
def scanWalkE_p29_36 (m s : ℕ) : Bool := powers 29 1000000000000000000000 m s (walk 36 12 4 31)
def scanWalkO_p29_36 (m s : ℕ) : Bool := powers 29 1000000000000000000000 m s (walk 36 12 4 31)
def scanBoot_p31 (m s : ℕ) : Bool := powers 31 90000000000 m s (bootGen 6975 8 90000000000 8 33)
def scanWalkE_p31_2 (m s : ℕ) : Bool := powers 31 1000000000000000000000 m s (walk 2 12 4 33)
def scanWalkE_p31_22 (m s : ℕ) : Bool := powers 31 1000000000000000000000 m s (walk 22 12 4 33)
def scanBoot_p37 (m s : ℕ) : Bool := powers 37 90000000000 m s (bootGen 8325 8 90000000000 8 39)
def scanWalkE_p37_2 (m s : ℕ) : Bool := powers 37 1000000000000000000000 m s (walk 2 12 4 39)
def scanWalkE_p37_22 (m s : ℕ) : Bool := powers 37 1000000000000000000000 m s (walk 22 12 4 39)
def scanWalkE_p37_36 (m s : ℕ) : Bool := powers 37 1000000000000000000000 m s (walk 36 12 4 39)
def scanWalkO_p37_36 (m s : ℕ) : Bool := powers 37 1000000000000000000000 m s (walk 36 12 4 39)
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

private def gaps_p29 : List ℕ := [2, 7, 11, 22, 36]
private def seed_p29_pl : PLift (seedCheck32 gaps_p29 6525 36 170 5528 75 [1, 3, 5, 9, 15, 25, 29, 45, 75] [87, 145, 225, 261, 435, 725, 1305, 2175] [5, 29]) := ⟨by decide +kernel⟩
private def norun_p29_pl : PLift (noRun gaps_p29 1 = true) := ⟨by decide +kernel⟩
private def gaps_p31 : List ℕ := [2, 7, 11, 22, 67]
private def seed_p31_pl : PLift (seedCheck32 gaps_p31 6975 67 234 5853 93 [1, 3, 5, 9, 15, 25, 31, 45, 75, 93] [155, 225, 279, 465, 775, 1395, 2325] [5, 31]) := ⟨by decide +kernel⟩
private def norun_p31_pl : PLift (noRun gaps_p31 1 = true) := ⟨by decide +kernel⟩
private def gaps_p37 : List ℕ := [2, 7, 11, 22, 36]
private def seed_p37_pl : PLift (seedCheck32 gaps_p37 8325 36 178 6952 75 [1, 3, 5, 9, 15, 25, 37, 45, 75] [111, 185, 225, 333, 555, 925, 1665, 2775] [5, 37]) := ⟨by decide +kernel⟩
private def norun_p37_pl : PLift (noRun gaps_p37 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_9_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 6 202275 386880) 41 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_9 : testOdd (bootStepGen 6525 8 90000000000 6 202275 386880) 41 33 = true := bg_o_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_10_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 6 202275 386880) 23 115 = true) := ⟨by decide +kernel⟩
theorem bg_o_10 : testOdd (bootStepGen 6525 8 90000000000 6 202275 386880) 23 115 = true := bg_o_10_pl.down
theorem bg_c_11 : testOdd (bootStepGen 6525 8 90000000000 6 202275 386880) 64 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_9 bg_o_10
theorem bg_eb_8 : bootGen 6525 8 90000000000 7 33 202275 386880 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_11
theorem bg_h1_7 : (Nat.ble 90000000000 202275 || (bootGen 6525 8 90000000000 7 (31+2)) 202275 386880) = true := or_right_true bg_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_h2_12_pl : PLift (powLoop 31 90000000000 (bootGen 6525 8 90000000000 7 (31+2)) 29 202275 386880 12090 = true) := ⟨by decide +kernel⟩
theorem bg_h2_12 : powLoop 31 90000000000 (bootGen 6525 8 90000000000 7 (31+2)) 29 202275 386880 12090 = true := bg_h2_12_pl.down
theorem bg_p31_6 : powLoop 31 90000000000 (bootGen 6525 8 90000000000 7 (31+2)) 30 6525 12090 12090 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_h1_7 bg_h2_12
theorem bg_o_5 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 1 31 = true := testOdd_one (or_right_true bg_p31_6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_13_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 4 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_13 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 4 33 = true := bg_o_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_14_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 3 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_14 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 3 41 = true := bg_o_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_15_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 33 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_15 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 33 47 = true := bg_o_15_pl.down
theorem bg_c_16 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 5 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_5 bg_o_13
theorem bg_c_17 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 8 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_16 bg_o_14
theorem bg_c_18 : testOdd (bootStepGen 6525 8 90000000000 7 6525 12090) 41 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_17 bg_o_15
theorem pl_eb_4 : bootGen 6525 8 90000000000 8 31 6525 12090 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_18
theorem pl_h1_3 : (Nat.ble 90000000000 6525 || (bootGen 6525 8 90000000000 8 31) 6525 12090) = true := or_right_true pl_eb_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_22_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 189225 351013) 15 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_22 : testOdd (bootStepGen 6525 8 90000000000 7 189225 351013) 15 31 = true := bg_o_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_23_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 189225 351013) 19 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_23 : testOdd (bootStepGen 6525 8 90000000000 7 189225 351013) 19 61 = true := bg_o_23_pl.down
theorem bg_c_24 : testOdd (bootStepGen 6525 8 90000000000 7 189225 351013) 34 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_22 bg_o_23
theorem pl_eb_21 : bootGen 6525 8 90000000000 8 31 189225 351013 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_24
theorem pl_h1_20 : (Nat.ble 90000000000 189225 || (bootGen 6525 8 90000000000 8 31) 189225 351013) = true := or_right_true pl_eb_21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_25_pl : PLift (powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 28 189225 351013 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_25 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 28 189225 351013 403 = true := pl_h2_25_pl.down
theorem pl_h2_19 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 29 6525 12090 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_20 pl_h2_25
theorem pl_eb_2 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_3 pl_h2_19
theorem pl_h1_1 : (Nat.ble 90000000000 225 || scanBoot_p29 225 403) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_31_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 6 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_31 : testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 6 31 = true := bg_o_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_32_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 15 43 = true) := ⟨by decide +kernel⟩
theorem bg_o_32 : testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 15 43 = true := bg_o_32_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_33_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 24 73 = true) := ⟨by decide +kernel⟩
theorem bg_o_33 : testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 24 73 = true := bg_o_33_pl.down
theorem bg_c_34 : testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 21 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_31 bg_o_32
theorem bg_c_35 : testOdd (bootStepGen 6525 8 90000000000 7 32625 60840) 45 31 = true := testOdd_split_eq (by decide) (by decide) bg_c_34 bg_o_33
theorem pl_eb_30 : bootGen 6525 8 90000000000 8 31 32625 60840 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_35
theorem pl_h1_29 : (Nat.ble 90000000000 32625 || (bootGen 6525 8 90000000000 8 31) 32625 60840) = true := or_right_true pl_eb_30
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_36_pl : PLift (powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 29 32625 60840 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_36 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 29 32625 60840 2028 = true := pl_h2_36_pl.down
theorem pl_eb_28 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_29 pl_h2_36
theorem pl_h1_27 : (Nat.ble 90000000000 1125 || scanBoot_p29 1125 2028) = true := or_right_true pl_eb_28
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_42_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 163125 304590) 8 31 = true) := ⟨by decide +kernel⟩
theorem bg_o_42 : testOdd (bootStepGen 6525 8 90000000000 7 163125 304590) 8 31 = true := bg_o_42_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_43_pl : PLift (testOdd (bootStepGen 6525 8 90000000000 7 163125 304590) 33 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_43 : testOdd (bootStepGen 6525 8 90000000000 7 163125 304590) 33 47 = true := bg_o_43_pl.down
theorem bg_c_44 : testOdd (bootStepGen 6525 8 90000000000 7 163125 304590) 41 31 = true := testOdd_split_eq (by decide) (by decide) bg_o_42 bg_o_43
theorem pl_eb_41 : bootGen 6525 8 90000000000 8 31 163125 304590 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_44
theorem pl_h1_40 : (Nat.ble 90000000000 163125 || (bootGen 6525 8 90000000000 8 31) 163125 304590) = true := or_right_true pl_eb_41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_45_pl : PLift (powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 29 163125 304590 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_45 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 29 163125 304590 10153 = true := pl_h2_45_pl.down
theorem pl_eb_39 : powLoop 29 90000000000 (bootGen 6525 8 90000000000 8 31) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_40 pl_h2_45
theorem pl_h1_38 : (Nat.ble 90000000000 5625 || scanBoot_p29 5625 10153) = true := or_right_true pl_eb_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_46_pl : PLift (powLoop 5 90000000000 scanBoot_p29 11 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_46 : powLoop 5 90000000000 scanBoot_p29 11 5625 10153 13 = true := pl_h2_46_pl.down
theorem pl_h2_37 : powLoop 5 90000000000 scanBoot_p29 12 1125 2028 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_38 pl_h2_46
theorem pl_h2_26 : powLoop 5 90000000000 scanBoot_p29 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_27 pl_h2_37
theorem cert_boot_p29 : powLoop 5 90000000000 scanBoot_p29 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_49_pl : PLift ((Nat.ble 1000000000000000000000 6525 || (walk 2 12 4 31) 6525 12090) = true) := ⟨by decide +kernel⟩
theorem pl_h1_49 : (Nat.ble 1000000000000000000000 6525 || (walk 2 12 4 31) 6525 12090) = true := pl_h1_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_53_pl : PLift (testOdd (walkStepPred 2 11 4 189225 351013) 14 31 = true) := ⟨by decide +kernel⟩
theorem wk_wo_53 : testOdd (walkStepPred 2 11 4 189225 351013) 14 31 = true := wk_wo_53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_54_pl : PLift (testOdd (walkStepPred 2 11 4 189225 351013) 20 59 = true) := ⟨by decide +kernel⟩
theorem wk_wo_54 : testOdd (walkStepPred 2 11 4 189225 351013) 20 59 = true := wk_wo_54_pl.down
theorem wk_wc_55 : testOdd (walkStepPred 2 11 4 189225 351013) 34 31 = true := testOdd_split_eq (by decide) (by decide) wk_wo_53 wk_wo_54
theorem pl_eb_52 : walk 2 12 4 31 189225 351013 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_55
theorem pl_h1_51 : (Nat.ble 1000000000000000000000 189225 || (walk 2 12 4 31) 189225 351013) = true := or_right_true pl_eb_52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_56_pl : PLift (powLoop 29 1000000000000000000000 (walk 2 12 4 31) 28 189225 351013 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_56 : powLoop 29 1000000000000000000000 (walk 2 12 4 31) 28 189225 351013 403 = true := pl_h2_56_pl.down
theorem pl_h2_50 : powLoop 29 1000000000000000000000 (walk 2 12 4 31) 29 6525 12090 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_51 pl_h2_56
theorem p2_eb_48 : powLoop 29 1000000000000000000000 (walk 2 12 4 31) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_49 pl_h2_50
theorem p2_h1_47 : (Nat.ble 34482758620689655173 225 || scanWalkE_p29_2 225 403) = true := or_right_true p2_eb_48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_58_pl : PLift ((Nat.ble 34482758620689655173 5625 || scanWalkE_p29_2 5625 10153) = true) := ⟨by decide +kernel⟩
theorem p2_h1_58 : (Nat.ble 34482758620689655173 5625 || scanWalkE_p29_2 5625 10153) = true := p2_h1_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_59_pl : PLift (powLoop2 5 34482758620689655173 scanWalkE_p29_2 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_59 : powLoop2 5 34482758620689655173 scanWalkE_p29_2 13 140625 253903 13 = true := p2_h2_59_pl.down
theorem p2_h2_57 : powLoop2 5 34482758620689655173 scanWalkE_p29_2 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_58 p2_h2_59
theorem cert_walkE_p29_2 : powLoop2 5 34482758620689655173 scanWalkE_p29_2 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_47 p2_h2_57
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_62_pl : PLift ((Nat.ble 1000000000000000000000 6525 || (walk 22 12 4 31) 6525 12090) = true) := ⟨by decide +kernel⟩
theorem pl_h1_62 : (Nat.ble 1000000000000000000000 6525 || (walk 22 12 4 31) 6525 12090) = true := pl_h1_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_64_pl : PLift ((Nat.ble 1000000000000000000000 189225 || (walk 22 12 4 31) 189225 351013) = true) := ⟨by decide +kernel⟩
theorem pl_h1_64 : (Nat.ble 1000000000000000000000 189225 || (walk 22 12 4 31) 189225 351013) = true := pl_h1_64_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_65_pl : PLift (powLoop 29 1000000000000000000000 (walk 22 12 4 31) 28 189225 351013 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_65 : powLoop 29 1000000000000000000000 (walk 22 12 4 31) 28 189225 351013 403 = true := pl_h2_65_pl.down
theorem pl_h2_63 : powLoop 29 1000000000000000000000 (walk 22 12 4 31) 29 6525 12090 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_64 pl_h2_65
theorem p2_eb_61 : powLoop 29 1000000000000000000000 (walk 22 12 4 31) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_62 pl_h2_63
theorem p2_h1_60 : (Nat.ble 34482758620689655173 225 || scanWalkE_p29_22 225 403) = true := or_right_true p2_eb_61
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_67_pl : PLift ((Nat.ble 34482758620689655173 5625 || scanWalkE_p29_22 5625 10153) = true) := ⟨by decide +kernel⟩
theorem p2_h1_67 : (Nat.ble 34482758620689655173 5625 || scanWalkE_p29_22 5625 10153) = true := p2_h1_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_68_pl : PLift (powLoop2 5 34482758620689655173 scanWalkE_p29_22 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_68 : powLoop2 5 34482758620689655173 scanWalkE_p29_22 13 140625 253903 13 = true := p2_h2_68_pl.down
theorem p2_h2_66 : powLoop2 5 34482758620689655173 scanWalkE_p29_22 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_67 p2_h2_68
theorem cert_walkE_p29_22 : powLoop2 5 34482758620689655173 scanWalkE_p29_22 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_60 p2_h2_66
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_71_pl : PLift ((Nat.ble 1000000000000000000000 6525 || (walk 36 12 4 31) 6525 12090) = true) := ⟨by decide +kernel⟩
theorem pl_h1_71 : (Nat.ble 1000000000000000000000 6525 || (walk 36 12 4 31) 6525 12090) = true := pl_h1_71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_75_pl : PLift (testOdd (walkStepPred 36 11 4 189225 351013) 3 31 = true) := ⟨by decide +kernel⟩
theorem wk_wo_75 : testOdd (walkStepPred 36 11 4 189225 351013) 3 31 = true := wk_wo_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_80_pl : PLift (testOdd (walkStepPred 36 10 3 7001325 13338494) 2 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_80 : testOdd (walkStepPred 36 10 3 7001325 13338494) 2 39 = true := wk_wo_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_81_pl : PLift (testOdd (walkStepPred 36 10 3 7001325 13338494) 3 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_81 : testOdd (walkStepPred 36 10 3 7001325 13338494) 3 43 = true := wk_wo_81_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_82_pl : PLift (testOdd (walkStepPred 36 10 3 7001325 13338494) 42 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_82 : testOdd (walkStepPred 36 10 3 7001325 13338494) 42 49 = true := wk_wo_82_pl.down
theorem wk_wc_83 : testOdd (walkStepPred 36 10 3 7001325 13338494) 5 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_80 wk_wo_81
theorem wk_wc_84 : testOdd (walkStepPred 36 10 3 7001325 13338494) 47 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_83 wk_wo_82
theorem wk_ew_79 : walk 36 11 3 (37+2) 7001325 13338494 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_84
theorem wk_wh1_78 : (Nat.ble ((10^21-1)/37+1) 7001325 || (walk 36 11 3 (37+2)) 7001325 13338494) = true := or_right_true wk_ew_79
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_85_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 36 11 3 (37+2)) 29 7001325 13338494 351013 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_85 : powLoop 37 ((10^21-1)/37+1) (walk 36 11 3 (37+2)) 29 7001325 13338494 351013 = true := wk_wh2_85_pl.down
theorem wk_wp37_77 : powLoop 37 ((10^21-1)/37+1) (walk 36 11 3 (37+2)) 30 189225 351013 351013 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_78 wk_wh2_85
theorem wk_wo_76 : testOdd (walkStepPred 36 11 4 189225 351013) 1 37 = true := testOdd_one (or_right_true wk_wp37_77)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_86_pl : PLift (testOdd (walkStepPred 36 11 4 189225 351013) 1 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_86 : testOdd (walkStepPred 36 11 4 189225 351013) 1 39 = true := wk_wo_86_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_91_pl : PLift (testOdd (walkStepPred 36 10 3 7758225 14742546) 2 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_91 : testOdd (walkStepPred 36 10 3 7758225 14742546) 2 43 = true := wk_wo_91_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_92_pl : PLift (testOdd (walkStepPred 36 10 3 7758225 14742546) 7 47 = true) := ⟨by decide +kernel⟩
theorem wk_wo_92 : testOdd (walkStepPred 36 10 3 7758225 14742546) 7 47 = true := wk_wo_92_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_93_pl : PLift (testOdd (walkStepPred 36 10 3 7758225 14742546) 33 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_93 : testOdd (walkStepPred 36 10 3 7758225 14742546) 33 61 = true := wk_wo_93_pl.down
theorem wk_wc_94 : testOdd (walkStepPred 36 10 3 7758225 14742546) 9 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_91 wk_wo_92
theorem wk_wc_95 : testOdd (walkStepPred 36 10 3 7758225 14742546) 42 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_94 wk_wo_93
theorem wk_ew_90 : walk 36 11 3 (41+2) 7758225 14742546 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_95
theorem wk_wh1_89 : (Nat.ble ((10^21-1)/41+1) 7758225 || (walk 36 11 3 (41+2)) 7758225 14742546) = true := or_right_true wk_ew_90
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_96_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 7758225 14742546 351013 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_96 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 7758225 14742546 351013 = true := wk_wh2_96_pl.down
theorem wk_wp41_88 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 30 189225 351013 351013 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_89 wk_wh2_96
theorem wk_wo_87 : testOdd (walkStepPred 36 11 4 189225 351013) 1 41 = true := testOdd_one (or_right_true wk_wp41_88)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_99_pl : PLift ((Nat.ble ((10^21-1)/43+1) 8136675 || (walk 36 11 3 (43+2)) 8136675 15444572) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_99 : (Nat.ble ((10^21-1)/43+1) 8136675 || (walk 36 11 3 (43+2)) 8136675 15444572) = true := wk_wh1_99_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_100_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 8136675 15444572 351013 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_100 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 8136675 15444572 351013 = true := wk_wh2_100_pl.down
theorem wk_wp43_98 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 30 189225 351013 351013 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_99 wk_wh2_100
theorem wk_wo_97 : testOdd (walkStepPred 36 11 4 189225 351013) 1 43 = true := testOdd_one (or_right_true wk_wp43_98)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_101_pl : PLift (testOdd (walkStepPred 36 11 4 189225 351013) 4 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_101 : testOdd (walkStepPred 36 11 4 189225 351013) 4 45 = true := wk_wo_101_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_102_pl : PLift (testOdd (walkStepPred 36 11 4 189225 351013) 23 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_102 : testOdd (walkStepPred 36 11 4 189225 351013) 23 53 = true := wk_wo_102_pl.down
theorem wk_wc_103 : testOdd (walkStepPred 36 11 4 189225 351013) 4 31 = true := testOdd_split_eq (by decide) (by decide) wk_wo_75 wk_wo_76
theorem wk_wc_104 : testOdd (walkStepPred 36 11 4 189225 351013) 5 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_103 wk_wo_86
theorem wk_wc_105 : testOdd (walkStepPred 36 11 4 189225 351013) 6 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_104 wk_wo_87
theorem wk_wc_106 : testOdd (walkStepPred 36 11 4 189225 351013) 7 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_105 wk_wo_97
theorem wk_wc_107 : testOdd (walkStepPred 36 11 4 189225 351013) 11 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_106 wk_wo_101
theorem wk_wc_108 : testOdd (walkStepPred 36 11 4 189225 351013) 34 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_107 wk_wo_102
theorem pl_eb_74 : walk 36 12 4 31 189225 351013 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_108
theorem pl_h1_73 : (Nat.ble 1000000000000000000000 189225 || (walk 36 12 4 31) 189225 351013) = true := or_right_true pl_eb_74
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_109_pl : PLift (powLoop 29 1000000000000000000000 (walk 36 12 4 31) 28 189225 351013 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_109 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 28 189225 351013 403 = true := pl_h2_109_pl.down
theorem pl_h2_72 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 29 6525 12090 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_73 pl_h2_109
theorem p2_eb_70 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_71 pl_h2_72
theorem p2_h1_69 : (Nat.ble 34482758620689655173 225 || scanWalkE_p29_36 225 403) = true := or_right_true p2_eb_70
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_113_pl : PLift ((Nat.ble 1000000000000000000000 163125 || (walk 36 12 4 31) 163125 304590) = true) := ⟨by decide +kernel⟩
theorem pl_h1_113 : (Nat.ble 1000000000000000000000 163125 || (walk 36 12 4 31) 163125 304590) = true := pl_h1_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_117_pl : PLift (testOdd (walkStepPred 36 11 4 4730625 8843263) 3 31 = true) := ⟨by decide +kernel⟩
theorem wk_wo_117 : testOdd (walkStepPred 36 11 4 4730625 8843263) 3 31 = true := wk_wo_117_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_118_pl : PLift (testOdd (walkStepPred 36 11 4 4730625 8843263) 3 37 = true) := ⟨by decide +kernel⟩
theorem wk_wo_118 : testOdd (walkStepPred 36 11 4 4730625 8843263) 3 37 = true := wk_wo_118_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_119_pl : PLift (testOdd (walkStepPred 36 11 4 4730625 8843263) 35 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_119 : testOdd (walkStepPred 36 11 4 4730625 8843263) 35 43 = true := wk_wo_119_pl.down
theorem wk_wc_120 : testOdd (walkStepPred 36 11 4 4730625 8843263) 6 31 = true := testOdd_split_eq (by decide) (by decide) wk_wo_117 wk_wo_118
theorem wk_wc_121 : testOdd (walkStepPred 36 11 4 4730625 8843263) 41 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_120 wk_wo_119
theorem pl_eb_116 : walk 36 12 4 31 4730625 8843263 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_121
theorem pl_h1_115 : (Nat.ble 1000000000000000000000 4730625 || (walk 36 12 4 31) 4730625 8843263) = true := or_right_true pl_eb_116
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_122_pl : PLift (powLoop 29 1000000000000000000000 (walk 36 12 4 31) 28 4730625 8843263 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_122 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 28 4730625 8843263 10153 = true := pl_h2_122_pl.down
theorem pl_h2_114 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 29 163125 304590 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_115 pl_h2_122
theorem p2_eb_112 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_113 pl_h2_114
theorem p2_h1_111 : (Nat.ble 34482758620689655173 5625 || scanWalkE_p29_36 5625 10153) = true := or_right_true p2_eb_112
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_123_pl : PLift (powLoop2 5 34482758620689655173 scanWalkE_p29_36 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_123 : powLoop2 5 34482758620689655173 scanWalkE_p29_36 13 140625 253903 13 = true := p2_h2_123_pl.down
theorem p2_h2_110 : powLoop2 5 34482758620689655173 scanWalkE_p29_36 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_111 p2_h2_123
theorem cert_walkE_p29_36 : powLoop2 5 34482758620689655173 scanWalkE_p29_36 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_69 p2_h2_110
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_126_pl : PLift ((Nat.ble 1000000000000000000000 32625 || (walk 36 12 4 31) 32625 60840) = true) := ⟨by decide +kernel⟩
theorem pl_h1_126 : (Nat.ble 1000000000000000000000 32625 || (walk 36 12 4 31) 32625 60840) = true := pl_h1_126_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_132_pl : PLift ((Nat.ble ((10^21-1)/31+1) 29329875 || (walk 36 11 3 (31+2)) 29329875 56524416) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_132 : (Nat.ble ((10^21-1)/31+1) 29329875 || (walk 36 11 3 (31+2)) 29329875 56524416) = true := wk_wh1_132_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_133_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 36 11 3 (31+2)) 29 29329875 56524416 1766388 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_133 : powLoop 31 ((10^21-1)/31+1) (walk 36 11 3 (31+2)) 29 29329875 56524416 1766388 = true := wk_wh2_133_pl.down
theorem wk_wp31_131 : powLoop 31 ((10^21-1)/31+1) (walk 36 11 3 (31+2)) 30 946125 1766388 1766388 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_132 wk_wh2_133
theorem wk_wo_130 : testOdd (walkStepPred 36 11 4 946125 1766388) 1 31 = true := testOdd_one (or_right_true wk_wp31_131)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_134_pl : PLift (testOdd (walkStepPred 36 11 4 946125 1766388) 4 33 = true) := ⟨by decide +kernel⟩
theorem wk_wo_134 : testOdd (walkStepPred 36 11 4 946125 1766388) 4 33 = true := wk_wo_134_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_135_pl : PLift (testOdd (walkStepPred 36 11 4 946125 1766388) 3 41 = true) := ⟨by decide +kernel⟩
theorem wk_wo_135 : testOdd (walkStepPred 36 11 4 946125 1766388) 3 41 = true := wk_wo_135_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_136_pl : PLift (testOdd (walkStepPred 36 11 4 946125 1766388) 13 47 = true) := ⟨by decide +kernel⟩
theorem wk_wo_136 : testOdd (walkStepPred 36 11 4 946125 1766388) 13 47 = true := wk_wo_136_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_137_pl : PLift (testOdd (walkStepPred 36 11 4 946125 1766388) 20 73 = true) := ⟨by decide +kernel⟩
theorem wk_wo_137 : testOdd (walkStepPred 36 11 4 946125 1766388) 20 73 = true := wk_wo_137_pl.down
theorem wk_wc_138 : testOdd (walkStepPred 36 11 4 946125 1766388) 5 31 = true := testOdd_split_eq (by decide) (by decide) wk_wo_130 wk_wo_134
theorem wk_wc_139 : testOdd (walkStepPred 36 11 4 946125 1766388) 8 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_138 wk_wo_135
theorem wk_wc_140 : testOdd (walkStepPred 36 11 4 946125 1766388) 21 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_139 wk_wo_136
theorem wk_wc_141 : testOdd (walkStepPred 36 11 4 946125 1766388) 41 31 = true := testOdd_split_eq (by decide) (by decide) wk_wc_140 wk_wo_137
theorem pl_eb_129 : walk 36 12 4 31 946125 1766388 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_141
theorem pl_h1_128 : (Nat.ble 1000000000000000000000 946125 || (walk 36 12 4 31) 946125 1766388) = true := or_right_true pl_eb_129
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_142_pl : PLift (powLoop 29 1000000000000000000000 (walk 36 12 4 31) 28 946125 1766388 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_142 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 28 946125 1766388 2028 = true := pl_h2_142_pl.down
theorem pl_h2_127 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 29 32625 60840 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_128 pl_h2_142
theorem p2_eb_125 : powLoop 29 1000000000000000000000 (walk 36 12 4 31) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_126 pl_h2_127
theorem p2_h1_124 : (Nat.ble 34482758620689655173 1125 || scanWalkO_p29_36 1125 2028) = true := or_right_true p2_eb_125
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_144_pl : PLift ((Nat.ble 34482758620689655173 28125 || scanWalkO_p29_36 28125 50778) = true) := ⟨by decide +kernel⟩
theorem p2_h1_144 : (Nat.ble 34482758620689655173 28125 || scanWalkO_p29_36 28125 50778) = true := p2_h1_144_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_145_pl : PLift (powLoop2 5 34482758620689655173 scanWalkO_p29_36 13 703125 1269528 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_145 : powLoop2 5 34482758620689655173 scanWalkO_p29_36 13 703125 1269528 13 = true := p2_h2_145_pl.down
theorem p2_h2_143 : powLoop2 5 34482758620689655173 scanWalkO_p29_36 14 28125 50778 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_144 p2_h2_145
theorem cert_walkO_p29_36 : powLoop2 5 34482758620689655173 scanWalkO_p29_36 15 1125 2028 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_124 p2_h2_143
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_150_pl : PLift (testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 4 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_150 : testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 4 33 = true := bg_o_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_151_pl : PLift (testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 3 41 = true) := ⟨by decide +kernel⟩
theorem bg_o_151 : testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 3 41 = true := bg_o_151_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_152_pl : PLift (testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 33 47 = true) := ⟨by decide +kernel⟩
theorem bg_o_152 : testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 33 47 = true := bg_o_152_pl.down
theorem bg_c_153 : testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 7 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_150 bg_o_151
theorem bg_c_154 : testOdd (bootStepGen 6975 8 90000000000 7 6975 12896) 40 33 = true := testOdd_split_eq (by decide) (by decide) bg_c_153 bg_o_152
theorem pl_eb_149 : bootGen 6975 8 90000000000 8 33 6975 12896 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_154
theorem pl_h1_148 : (Nat.ble 90000000000 6975 || (bootGen 6975 8 90000000000 8 33) 6975 12896) = true := or_right_true pl_eb_149
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_155_pl : PLift (powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 29 6975 12896 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_155 : powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 29 6975 12896 403 = true := pl_h2_155_pl.down
theorem pl_eb_147 : powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_148 pl_h2_155
theorem pl_h1_146 : (Nat.ble 90000000000 225 || scanBoot_p31 225 403) = true := or_right_true pl_eb_147
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_161_pl : PLift (testOdd (bootStepGen 6975 8 90000000000 7 34875 64896) 10 33 = true) := ⟨by decide +kernel⟩
theorem bg_o_161 : testOdd (bootStepGen 6975 8 90000000000 7 34875 64896) 10 33 = true := bg_o_161_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_162_pl : PLift (testOdd (bootStepGen 6975 8 90000000000 7 34875 64896) 34 53 = true) := ⟨by decide +kernel⟩
theorem bg_o_162 : testOdd (bootStepGen 6975 8 90000000000 7 34875 64896) 34 53 = true := bg_o_162_pl.down
theorem bg_c_163 : testOdd (bootStepGen 6975 8 90000000000 7 34875 64896) 44 33 = true := testOdd_split_eq (by decide) (by decide) bg_o_161 bg_o_162
theorem pl_eb_160 : bootGen 6975 8 90000000000 8 33 34875 64896 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_163
theorem pl_h1_159 : (Nat.ble 90000000000 34875 || (bootGen 6975 8 90000000000 8 33) 34875 64896) = true := or_right_true pl_eb_160
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_164_pl : PLift (powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 29 34875 64896 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_164 : powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 29 34875 64896 2028 = true := pl_h2_164_pl.down
theorem pl_eb_158 : powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_159 pl_h2_164
theorem pl_h1_157 : (Nat.ble 90000000000 1125 || scanBoot_p31 1125 2028) = true := or_right_true pl_eb_158
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_168_pl : PLift ((Nat.ble 90000000000 174375 || (bootGen 6975 8 90000000000 8 33) 174375 324896) = true) := ⟨by decide +kernel⟩
theorem pl_h1_168 : (Nat.ble 90000000000 174375 || (bootGen 6975 8 90000000000 8 33) 174375 324896) = true := pl_h1_168_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_169_pl : PLift (powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 29 174375 324896 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_169 : powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 29 174375 324896 10153 = true := pl_h2_169_pl.down
theorem pl_eb_167 : powLoop 31 90000000000 (bootGen 6975 8 90000000000 8 33) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_168 pl_h2_169
theorem pl_h1_166 : (Nat.ble 90000000000 5625 || scanBoot_p31 5625 10153) = true := or_right_true pl_eb_167
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_170_pl : PLift (powLoop 5 90000000000 scanBoot_p31 11 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_170 : powLoop 5 90000000000 scanBoot_p31 11 5625 10153 13 = true := pl_h2_170_pl.down
theorem pl_h2_165 : powLoop 5 90000000000 scanBoot_p31 12 1125 2028 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_166 pl_h2_170
theorem pl_h2_156 : powLoop 5 90000000000 scanBoot_p31 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_157 pl_h2_165
theorem cert_boot_p31 : powLoop 5 90000000000 scanBoot_p31 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_146 pl_h2_156
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_171_pl : PLift ((Nat.ble 32258064516129032259 225 || scanWalkE_p31_2 225 403) = true) := ⟨by decide +kernel⟩
theorem p2_h1_171 : (Nat.ble 32258064516129032259 225 || scanWalkE_p31_2 225 403) = true := p2_h1_171_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_177_pl : PLift (testOdd (walkStepPred 2 11 4 174375 324896) 13 33 = true) := ⟨by decide +kernel⟩
theorem wk_wo_177 : testOdd (walkStepPred 2 11 4 174375 324896) 13 33 = true := wk_wo_177_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_178_pl : PLift (testOdd (walkStepPred 2 11 4 174375 324896) 23 59 = true) := ⟨by decide +kernel⟩
theorem wk_wo_178 : testOdd (walkStepPred 2 11 4 174375 324896) 23 59 = true := wk_wo_178_pl.down
theorem wk_wc_179 : testOdd (walkStepPred 2 11 4 174375 324896) 36 33 = true := testOdd_split_eq (by decide) (by decide) wk_wo_177 wk_wo_178
theorem pl_eb_176 : walk 2 12 4 33 174375 324896 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_179
theorem pl_h1_175 : (Nat.ble 1000000000000000000000 174375 || (walk 2 12 4 33) 174375 324896) = true := or_right_true pl_eb_176
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_180_pl : PLift (powLoop 31 1000000000000000000000 (walk 2 12 4 33) 29 174375 324896 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_180 : powLoop 31 1000000000000000000000 (walk 2 12 4 33) 29 174375 324896 10153 = true := pl_h2_180_pl.down
theorem p2_eb_174 : powLoop 31 1000000000000000000000 (walk 2 12 4 33) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_175 pl_h2_180
theorem p2_h1_173 : (Nat.ble 32258064516129032259 5625 || scanWalkE_p31_2 5625 10153) = true := or_right_true p2_eb_174
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_181_pl : PLift (powLoop2 5 32258064516129032259 scanWalkE_p31_2 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_181 : powLoop2 5 32258064516129032259 scanWalkE_p31_2 13 140625 253903 13 = true := p2_h2_181_pl.down
theorem p2_h2_172 : powLoop2 5 32258064516129032259 scanWalkE_p31_2 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_173 p2_h2_181
theorem cert_walkE_p31_2 : powLoop2 5 32258064516129032259 scanWalkE_p31_2 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_171 p2_h2_172
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_182_pl : PLift ((Nat.ble 32258064516129032259 225 || scanWalkE_p31_22 225 403) = true) := ⟨by decide +kernel⟩
theorem p2_h1_182 : (Nat.ble 32258064516129032259 225 || scanWalkE_p31_22 225 403) = true := p2_h1_182_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_186_pl : PLift ((Nat.ble 1000000000000000000000 174375 || (walk 22 12 4 33) 174375 324896) = true) := ⟨by decide +kernel⟩
theorem pl_h1_186 : (Nat.ble 1000000000000000000000 174375 || (walk 22 12 4 33) 174375 324896) = true := pl_h1_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_187_pl : PLift (powLoop 31 1000000000000000000000 (walk 22 12 4 33) 29 174375 324896 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_187 : powLoop 31 1000000000000000000000 (walk 22 12 4 33) 29 174375 324896 10153 = true := pl_h2_187_pl.down
theorem p2_eb_185 : powLoop 31 1000000000000000000000 (walk 22 12 4 33) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_186 pl_h2_187
theorem p2_h1_184 : (Nat.ble 32258064516129032259 5625 || scanWalkE_p31_22 5625 10153) = true := or_right_true p2_eb_185
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_188_pl : PLift (powLoop2 5 32258064516129032259 scanWalkE_p31_22 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_188 : powLoop2 5 32258064516129032259 scanWalkE_p31_22 13 140625 253903 13 = true := p2_h2_188_pl.down
theorem p2_h2_183 : powLoop2 5 32258064516129032259 scanWalkE_p31_22 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_184 p2_h2_188
theorem cert_walkE_p31_22 : powLoop2 5 32258064516129032259 scanWalkE_p31_22 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_182 p2_h2_183
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_193_pl : PLift (testOdd (bootStepGen 8325 8 90000000000 7 8325 15314) 11 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_193 : testOdd (bootStepGen 8325 8 90000000000 7 8325 15314) 11 39 = true := bg_o_193_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_194_pl : PLift (testOdd (bootStepGen 8325 8 90000000000 7 8325 15314) 22 61 = true) := ⟨by decide +kernel⟩
theorem bg_o_194 : testOdd (bootStepGen 8325 8 90000000000 7 8325 15314) 22 61 = true := bg_o_194_pl.down
theorem bg_c_195 : testOdd (bootStepGen 8325 8 90000000000 7 8325 15314) 33 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_193 bg_o_194
theorem pl_eb_192 : bootGen 8325 8 90000000000 8 39 8325 15314 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_195
theorem pl_h1_191 : (Nat.ble 90000000000 8325 || (bootGen 8325 8 90000000000 8 39) 8325 15314) = true := or_right_true pl_eb_192
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_196_pl : PLift (powLoop 37 90000000000 (bootGen 8325 8 90000000000 8 39) 29 8325 15314 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_196 : powLoop 37 90000000000 (bootGen 8325 8 90000000000 8 39) 29 8325 15314 403 = true := pl_h2_196_pl.down
theorem pl_eb_190 : powLoop 37 90000000000 (bootGen 8325 8 90000000000 8 39) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_191 pl_h2_196
theorem pl_h1_189 : (Nat.ble 90000000000 225 || scanBoot_p37 225 403) = true := or_right_true pl_eb_190
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_202_pl : PLift (testOdd (bootStepGen 8325 8 90000000000 7 41625 77064) 20 39 = true) := ⟨by decide +kernel⟩
theorem bg_o_202 : testOdd (bootStepGen 8325 8 90000000000 7 41625 77064) 20 39 = true := bg_o_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bg_o_203_pl : PLift (testOdd (bootStepGen 8325 8 90000000000 7 41625 77064) 17 79 = true) := ⟨by decide +kernel⟩
theorem bg_o_203 : testOdd (bootStepGen 8325 8 90000000000 7 41625 77064) 17 79 = true := bg_o_203_pl.down
theorem bg_c_204 : testOdd (bootStepGen 8325 8 90000000000 7 41625 77064) 37 39 = true := testOdd_split_eq (by decide) (by decide) bg_o_202 bg_o_203
theorem pl_eb_201 : bootGen 8325 8 90000000000 8 39 41625 77064 = true := bootGen_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bg_c_204
theorem pl_h1_200 : (Nat.ble 90000000000 41625 || (bootGen 8325 8 90000000000 8 39) 41625 77064) = true := or_right_true pl_eb_201
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_205_pl : PLift (powLoop 37 90000000000 (bootGen 8325 8 90000000000 8 39) 29 41625 77064 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_205 : powLoop 37 90000000000 (bootGen 8325 8 90000000000 8 39) 29 41625 77064 2028 = true := pl_h2_205_pl.down
theorem pl_eb_199 : powLoop 37 90000000000 (bootGen 8325 8 90000000000 8 39) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_200 pl_h2_205
theorem pl_h1_198 : (Nat.ble 90000000000 1125 || scanBoot_p37 1125 2028) = true := or_right_true pl_eb_199
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_206_pl : PLift (powLoop 5 90000000000 scanBoot_p37 12 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_206 : powLoop 5 90000000000 scanBoot_p37 12 1125 2028 13 = true := pl_h2_206_pl.down
theorem pl_h2_197 : powLoop 5 90000000000 scanBoot_p37 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_198 pl_h2_206
theorem cert_boot_p37 : powLoop 5 90000000000 scanBoot_p37 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_189 pl_h2_197
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_211_pl : PLift (testOdd (walkStepPred 2 11 4 8325 15314) 22 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_211 : testOdd (walkStepPred 2 11 4 8325 15314) 22 39 = true := wk_wo_211_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_212_pl : PLift (testOdd (walkStepPred 2 11 4 8325 15314) 11 83 = true) := ⟨by decide +kernel⟩
theorem wk_wo_212 : testOdd (walkStepPred 2 11 4 8325 15314) 11 83 = true := wk_wo_212_pl.down
theorem wk_wc_213 : testOdd (walkStepPred 2 11 4 8325 15314) 33 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_211 wk_wo_212
theorem pl_eb_210 : walk 2 12 4 39 8325 15314 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_213
theorem pl_h1_209 : (Nat.ble 1000000000000000000000 8325 || (walk 2 12 4 39) 8325 15314) = true := or_right_true pl_eb_210
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_214_pl : PLift (powLoop 37 1000000000000000000000 (walk 2 12 4 39) 29 8325 15314 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_214 : powLoop 37 1000000000000000000000 (walk 2 12 4 39) 29 8325 15314 403 = true := pl_h2_214_pl.down
theorem p2_eb_208 : powLoop 37 1000000000000000000000 (walk 2 12 4 39) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_209 pl_h2_214
theorem p2_h1_207 : (Nat.ble 27027027027027027028 225 || scanWalkE_p37_2 225 403) = true := or_right_true p2_eb_208
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_215_pl : PLift (powLoop2 5 27027027027027027028 scanWalkE_p37_2 14 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_215 : powLoop2 5 27027027027027027028 scanWalkE_p37_2 14 5625 10153 13 = true := p2_h2_215_pl.down
theorem cert_walkE_p37_2 : powLoop2 5 27027027027027027028 scanWalkE_p37_2 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_207 p2_h2_215
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_220_pl : PLift (testOdd (walkStepPred 22 11 4 8325 15314) 18 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_220 : testOdd (walkStepPred 22 11 4 8325 15314) 18 39 = true := wk_wo_220_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_221_pl : PLift (testOdd (walkStepPred 22 11 4 8325 15314) 15 75 = true) := ⟨by decide +kernel⟩
theorem wk_wo_221 : testOdd (walkStepPred 22 11 4 8325 15314) 15 75 = true := wk_wo_221_pl.down
theorem wk_wc_222 : testOdd (walkStepPred 22 11 4 8325 15314) 33 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_220 wk_wo_221
theorem pl_eb_219 : walk 22 12 4 39 8325 15314 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_222
theorem pl_h1_218 : (Nat.ble 1000000000000000000000 8325 || (walk 22 12 4 39) 8325 15314) = true := or_right_true pl_eb_219
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_223_pl : PLift (powLoop 37 1000000000000000000000 (walk 22 12 4 39) 29 8325 15314 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_223 : powLoop 37 1000000000000000000000 (walk 22 12 4 39) 29 8325 15314 403 = true := pl_h2_223_pl.down
theorem p2_eb_217 : powLoop 37 1000000000000000000000 (walk 22 12 4 39) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_218 pl_h2_223
theorem p2_h1_216 : (Nat.ble 27027027027027027028 225 || scanWalkE_p37_22 225 403) = true := or_right_true p2_eb_217
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_224_pl : PLift (powLoop2 5 27027027027027027028 scanWalkE_p37_22 14 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_224 : powLoop2 5 27027027027027027028 scanWalkE_p37_22 14 5625 10153 13 = true := p2_h2_224_pl.down
theorem cert_walkE_p37_22 : powLoop2 5 27027027027027027028 scanWalkE_p37_22 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_216 p2_h2_224
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_229_pl : PLift (testOdd (walkStepPred 36 11 4 8325 15314) 1 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_229 : testOdd (walkStepPred 36 11 4 8325 15314) 1 39 = true := wk_wo_229_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_234_pl : PLift (testOdd (walkStepPred 36 10 3 341325 643188) 2 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_234 : testOdd (walkStepPred 36 10 3 341325 643188) 2 43 = true := wk_wo_234_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_235_pl : PLift (testOdd (walkStepPred 36 10 3 341325 643188) 6 47 = true) := ⟨by decide +kernel⟩
theorem wk_wo_235 : testOdd (walkStepPred 36 10 3 341325 643188) 6 47 = true := wk_wo_235_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_236_pl : PLift (testOdd (walkStepPred 36 10 3 341325 643188) 34 59 = true) := ⟨by decide +kernel⟩
theorem wk_wo_236 : testOdd (walkStepPred 36 10 3 341325 643188) 34 59 = true := wk_wo_236_pl.down
theorem wk_wc_237 : testOdd (walkStepPred 36 10 3 341325 643188) 8 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_234 wk_wo_235
theorem wk_wc_238 : testOdd (walkStepPred 36 10 3 341325 643188) 42 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_237 wk_wo_236
theorem wk_ew_233 : walk 36 11 3 (41+2) 341325 643188 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_238
theorem wk_wh1_232 : (Nat.ble ((10^21-1)/41+1) 341325 || (walk 36 11 3 (41+2)) 341325 643188) = true := or_right_true wk_ew_233
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_239_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 341325 643188 15314 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_239 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 341325 643188 15314 = true := wk_wh2_239_pl.down
theorem wk_wp41_231 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 30 8325 15314 15314 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_232 wk_wh2_239
theorem wk_wo_230 : testOdd (walkStepPred 36 11 4 8325 15314) 1 41 = true := testOdd_one (or_right_true wk_wp41_231)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_244_pl : PLift (testOdd (walkStepPred 36 10 3 357975 673816) 8 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_244 : testOdd (walkStepPred 36 10 3 357975 673816) 8 45 = true := wk_wo_244_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_245_pl : PLift (testOdd (walkStepPred 36 10 3 357975 673816) 29 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_245 : testOdd (walkStepPred 36 10 3 357975 673816) 29 61 = true := wk_wo_245_pl.down
theorem wk_wc_246 : testOdd (walkStepPred 36 10 3 357975 673816) 37 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_244 wk_wo_245
theorem wk_ew_243 : walk 36 11 3 (43+2) 357975 673816 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_246
theorem wk_wh1_242 : (Nat.ble ((10^21-1)/43+1) 357975 || (walk 36 11 3 (43+2)) 357975 673816) = true := or_right_true wk_ew_243
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_247_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 357975 673816 15314 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_247 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 357975 673816 15314 = true := wk_wh2_247_pl.down
theorem wk_wp43_241 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 30 8325 15314 15314 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_242 wk_wh2_247
theorem wk_wo_240 : testOdd (walkStepPred 36 11 4 8325 15314) 1 43 = true := testOdd_one (or_right_true wk_wp43_241)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_248_pl : PLift (testOdd (walkStepPred 36 11 4 8325 15314) 1 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_248 : testOdd (walkStepPred 36 11 4 8325 15314) 1 45 = true := wk_wo_248_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_253_pl : PLift (testOdd (walkStepPred 36 10 3 391275 735072) 11 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_253 : testOdd (walkStepPred 36 10 3 391275 735072) 11 49 = true := wk_wo_253_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_254_pl : PLift (testOdd (walkStepPred 36 10 3 391275 735072) 24 71 = true) := ⟨by decide +kernel⟩
theorem wk_wo_254 : testOdd (walkStepPred 36 10 3 391275 735072) 24 71 = true := wk_wo_254_pl.down
theorem wk_wc_255 : testOdd (walkStepPred 36 10 3 391275 735072) 35 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_253 wk_wo_254
theorem wk_ew_252 : walk 36 11 3 (47+2) 391275 735072 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_255
theorem wk_wh1_251 : (Nat.ble ((10^21-1)/47+1) 391275 || (walk 36 11 3 (47+2)) 391275 735072) = true := or_right_true wk_ew_252
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_256_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 391275 735072 15314 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_256 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 391275 735072 15314 = true := wk_wh2_256_pl.down
theorem wk_wp47_250 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 30 8325 15314 15314 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_251 wk_wh2_256
theorem wk_wo_249 : testOdd (walkStepPred 36 11 4 8325 15314) 1 47 = true := testOdd_one (or_right_true wk_wp47_250)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_257_pl : PLift (testOdd (walkStepPred 36 11 4 8325 15314) 2 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_257 : testOdd (walkStepPred 36 11 4 8325 15314) 2 49 = true := wk_wo_257_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_258_pl : PLift (testOdd (walkStepPred 36 11 4 8325 15314) 4 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_258 : testOdd (walkStepPred 36 11 4 8325 15314) 4 53 = true := wk_wo_258_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_259_pl : PLift (testOdd (walkStepPred 36 11 4 8325 15314) 6 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_259 : testOdd (walkStepPred 36 11 4 8325 15314) 6 61 = true := wk_wo_259_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_260_pl : PLift (testOdd (walkStepPred 36 11 4 8325 15314) 16 73 = true) := ⟨by decide +kernel⟩
theorem wk_wo_260 : testOdd (walkStepPred 36 11 4 8325 15314) 16 73 = true := wk_wo_260_pl.down
theorem wk_wc_261 : testOdd (walkStepPred 36 11 4 8325 15314) 2 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_229 wk_wo_230
theorem wk_wc_262 : testOdd (walkStepPred 36 11 4 8325 15314) 3 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_261 wk_wo_240
theorem wk_wc_263 : testOdd (walkStepPred 36 11 4 8325 15314) 4 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_262 wk_wo_248
theorem wk_wc_264 : testOdd (walkStepPred 36 11 4 8325 15314) 5 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_263 wk_wo_249
theorem wk_wc_265 : testOdd (walkStepPred 36 11 4 8325 15314) 7 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_264 wk_wo_257
theorem wk_wc_266 : testOdd (walkStepPred 36 11 4 8325 15314) 11 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_265 wk_wo_258
theorem wk_wc_267 : testOdd (walkStepPred 36 11 4 8325 15314) 17 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_266 wk_wo_259
theorem wk_wc_268 : testOdd (walkStepPred 36 11 4 8325 15314) 33 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_267 wk_wo_260
theorem pl_eb_228 : walk 36 12 4 39 8325 15314 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_268
theorem pl_h1_227 : (Nat.ble 1000000000000000000000 8325 || (walk 36 12 4 39) 8325 15314) = true := or_right_true pl_eb_228
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_272_pl : PLift (testOdd (walkStepPred 36 11 4 308025 567021) 1 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_272 : testOdd (walkStepPred 36 11 4 308025 567021) 1 39 = true := wk_wo_272_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_275_pl : PLift ((Nat.ble ((10^21-1)/41+1) 12629025 || (walk 36 11 3 (41+2)) 12629025 23814882) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_275 : (Nat.ble ((10^21-1)/41+1) 12629025 || (walk 36 11 3 (41+2)) 12629025 23814882) = true := wk_wh1_275_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_276_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 12629025 23814882 567021 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_276 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 12629025 23814882 567021 = true := wk_wh2_276_pl.down
theorem wk_wp41_274 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 30 308025 567021 567021 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_275 wk_wh2_276
theorem wk_wo_273 : testOdd (walkStepPred 36 11 4 308025 567021) 1 41 = true := testOdd_one (or_right_true wk_wp41_274)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_277_pl : PLift (testOdd (walkStepPred 36 11 4 308025 567021) 20 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_277 : testOdd (walkStepPred 36 11 4 308025 567021) 20 43 = true := wk_wo_277_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_278_pl : PLift (testOdd (walkStepPred 36 11 4 308025 567021) 4 83 = true) := ⟨by decide +kernel⟩
theorem wk_wo_278 : testOdd (walkStepPred 36 11 4 308025 567021) 4 83 = true := wk_wo_278_pl.down
theorem wk_wc_279 : testOdd (walkStepPred 36 11 4 308025 567021) 2 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_272 wk_wo_273
theorem wk_wc_280 : testOdd (walkStepPred 36 11 4 308025 567021) 22 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_279 wk_wo_277
theorem wk_wc_281 : testOdd (walkStepPred 36 11 4 308025 567021) 26 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_280 wk_wo_278
theorem pl_eb_271 : walk 36 12 4 39 308025 567021 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_281
theorem pl_h1_270 : (Nat.ble 1000000000000000000000 308025 || (walk 36 12 4 39) 308025 567021) = true := or_right_true pl_eb_271
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_282_pl : PLift (powLoop 37 1000000000000000000000 (walk 36 12 4 39) 28 308025 567021 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_282 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 28 308025 567021 403 = true := pl_h2_282_pl.down
theorem pl_h2_269 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 8325 15314 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_270 pl_h2_282
theorem p2_eb_226 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_227 pl_h2_269
theorem p2_h1_225 : (Nat.ble 27027027027027027028 225 || scanWalkE_p37_36 225 403) = true := or_right_true p2_eb_226
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_288_pl : PLift (testOdd (walkStepPred 36 11 4 208125 385814) 1 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_288 : testOdd (walkStepPred 36 11 4 208125 385814) 1 39 = true := wk_wo_288_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_293_pl : PLift (testOdd (walkStepPred 36 10 3 8533125 16204188) 5 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_293 : testOdd (walkStepPred 36 10 3 8533125 16204188) 5 43 = true := wk_wo_293_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_294_pl : PLift (testOdd (walkStepPred 36 10 3 8533125 16204188) 34 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_294 : testOdd (walkStepPred 36 10 3 8533125 16204188) 34 53 = true := wk_wo_294_pl.down
theorem wk_wc_295 : testOdd (walkStepPred 36 10 3 8533125 16204188) 39 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_293 wk_wo_294
theorem wk_ew_292 : walk 36 11 3 (41+2) 8533125 16204188 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_295
theorem wk_wh1_291 : (Nat.ble ((10^21-1)/41+1) 8533125 || (walk 36 11 3 (41+2)) 8533125 16204188) = true := or_right_true wk_ew_292
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_296_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 8533125 16204188 385814 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_296 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 8533125 16204188 385814 = true := wk_wh2_296_pl.down
theorem wk_wp41_290 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 30 208125 385814 385814 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_291 wk_wh2_296
theorem wk_wo_289 : testOdd (walkStepPred 36 11 4 208125 385814) 1 41 = true := testOdd_one (or_right_true wk_wp41_290)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_297_pl : PLift (testOdd (walkStepPred 36 11 4 208125 385814) 2 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_297 : testOdd (walkStepPred 36 11 4 208125 385814) 2 43 = true := wk_wo_297_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_298_pl : PLift (testOdd (walkStepPred 36 11 4 208125 385814) 26 47 = true) := ⟨by decide +kernel⟩
theorem wk_wo_298 : testOdd (walkStepPred 36 11 4 208125 385814) 26 47 = true := wk_wo_298_pl.down
theorem wk_wc_299 : testOdd (walkStepPred 36 11 4 208125 385814) 2 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_288 wk_wo_289
theorem wk_wc_300 : testOdd (walkStepPred 36 11 4 208125 385814) 4 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_299 wk_wo_297
theorem wk_wc_301 : testOdd (walkStepPred 36 11 4 208125 385814) 30 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_300 wk_wo_298
theorem pl_eb_287 : walk 36 12 4 39 208125 385814 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_301
theorem pl_h1_286 : (Nat.ble 1000000000000000000000 208125 || (walk 36 12 4 39) 208125 385814) = true := or_right_true pl_eb_287
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_302_pl : PLift (powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 208125 385814 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_302 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 208125 385814 10153 = true := pl_h2_302_pl.down
theorem p2_eb_285 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_286 pl_h2_302
theorem p2_h1_284 : (Nat.ble 27027027027027027028 5625 || scanWalkE_p37_36 5625 10153) = true := or_right_true p2_eb_285
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_308_pl : PLift (testOdd (walkStepPred 36 11 4 5203125 9648314) 7 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_308 : testOdd (walkStepPred 36 11 4 5203125 9648314) 7 39 = true := wk_wo_308_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_309_pl : PLift (testOdd (walkStepPred 36 11 4 5203125 9648314) 23 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_309 : testOdd (walkStepPred 36 11 4 5203125 9648314) 23 53 = true := wk_wo_309_pl.down
theorem wk_wc_310 : testOdd (walkStepPred 36 11 4 5203125 9648314) 30 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_308 wk_wo_309
theorem pl_eb_307 : walk 36 12 4 39 5203125 9648314 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_310
theorem pl_h1_306 : (Nat.ble 1000000000000000000000 5203125 || (walk 36 12 4 39) 5203125 9648314) = true := or_right_true pl_eb_307
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_311_pl : PLift (powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 5203125 9648314 253903 = true) := ⟨by decide +kernel⟩
theorem pl_h2_311 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 5203125 9648314 253903 = true := pl_h2_311_pl.down
theorem p2_eb_305 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 30 140625 253903 253903 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_306 pl_h2_311
theorem p2_h1_304 : (Nat.ble 27027027027027027028 140625 || scanWalkE_p37_36 140625 253903) = true := or_right_true p2_eb_305
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_312_pl : PLift (powLoop2 5 27027027027027027028 scanWalkE_p37_36 12 3515625 6347653 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_312 : powLoop2 5 27027027027027027028 scanWalkE_p37_36 12 3515625 6347653 13 = true := p2_h2_312_pl.down
theorem p2_h2_303 : powLoop2 5 27027027027027027028 scanWalkE_p37_36 13 140625 253903 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_304 p2_h2_312
theorem p2_h2_283 : powLoop2 5 27027027027027027028 scanWalkE_p37_36 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_284 p2_h2_303
theorem cert_walkE_p37_36 : powLoop2 5 27027027027027027028 scanWalkE_p37_36 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_225 p2_h2_283
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_317_pl : PLift (testOdd (walkStepPred 36 11 4 41625 77064) 1 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_317 : testOdd (walkStepPred 36 11 4 41625 77064) 1 39 = true := wk_wo_317_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_322_pl : PLift (testOdd (walkStepPred 36 10 3 1706625 3236688) 2 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_322 : testOdd (walkStepPred 36 10 3 1706625 3236688) 2 43 = true := wk_wo_322_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_323_pl : PLift (testOdd (walkStepPred 36 10 3 1706625 3236688) 7 47 = true) := ⟨by decide +kernel⟩
theorem wk_wo_323 : testOdd (walkStepPred 36 10 3 1706625 3236688) 7 47 = true := wk_wo_323_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_324_pl : PLift (testOdd (walkStepPred 36 10 3 1706625 3236688) 11 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_324 : testOdd (walkStepPred 36 10 3 1706625 3236688) 11 61 = true := wk_wo_324_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_325_pl : PLift (testOdd (walkStepPred 36 10 3 1706625 3236688) 29 83 = true) := ⟨by decide +kernel⟩
theorem wk_wo_325 : testOdd (walkStepPred 36 10 3 1706625 3236688) 29 83 = true := wk_wo_325_pl.down
theorem wk_wc_326 : testOdd (walkStepPred 36 10 3 1706625 3236688) 9 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_322 wk_wo_323
theorem wk_wc_327 : testOdd (walkStepPred 36 10 3 1706625 3236688) 20 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_326 wk_wo_324
theorem wk_wc_328 : testOdd (walkStepPred 36 10 3 1706625 3236688) 49 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_327 wk_wo_325
theorem wk_ew_321 : walk 36 11 3 (41+2) 1706625 3236688 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_328
theorem wk_wh1_320 : (Nat.ble ((10^21-1)/41+1) 1706625 || (walk 36 11 3 (41+2)) 1706625 3236688) = true := or_right_true wk_ew_321
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_329_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 1706625 3236688 77064 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_329 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 29 1706625 3236688 77064 = true := wk_wh2_329_pl.down
theorem wk_wp41_319 : powLoop 41 ((10^21-1)/41+1) (walk 36 11 3 (41+2)) 30 41625 77064 77064 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_320 wk_wh2_329
theorem wk_wo_318 : testOdd (walkStepPred 36 11 4 41625 77064) 1 41 = true := testOdd_one (or_right_true wk_wp41_319)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_334_pl : PLift (testOdd (walkStepPred 36 10 3 1789875 3390816) 8 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_334 : testOdd (walkStepPred 36 10 3 1789875 3390816) 8 45 = true := wk_wo_334_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_335_pl : PLift (testOdd (walkStepPred 36 10 3 1789875 3390816) 11 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_335 : testOdd (walkStepPred 36 10 3 1789875 3390816) 11 61 = true := wk_wo_335_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_336_pl : PLift (testOdd (walkStepPred 36 10 3 1789875 3390816) 25 83 = true) := ⟨by decide +kernel⟩
theorem wk_wo_336 : testOdd (walkStepPred 36 10 3 1789875 3390816) 25 83 = true := wk_wo_336_pl.down
theorem wk_wc_337 : testOdd (walkStepPred 36 10 3 1789875 3390816) 19 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_334 wk_wo_335
theorem wk_wc_338 : testOdd (walkStepPred 36 10 3 1789875 3390816) 44 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_337 wk_wo_336
theorem wk_ew_333 : walk 36 11 3 (43+2) 1789875 3390816 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_338
theorem wk_wh1_332 : (Nat.ble ((10^21-1)/43+1) 1789875 || (walk 36 11 3 (43+2)) 1789875 3390816) = true := or_right_true wk_ew_333
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_339_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 1789875 3390816 77064 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_339 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 1789875 3390816 77064 = true := wk_wh2_339_pl.down
theorem wk_wp43_331 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 30 41625 77064 77064 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_332 wk_wh2_339
theorem wk_wo_330 : testOdd (walkStepPred 36 11 4 41625 77064) 1 43 = true := testOdd_one (or_right_true wk_wp43_331)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_340_pl : PLift (testOdd (walkStepPred 36 11 4 41625 77064) 1 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_340 : testOdd (walkStepPred 36 11 4 41625 77064) 1 45 = true := wk_wo_340_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_345_pl : PLift (testOdd (walkStepPred 36 10 3 1956375 3699072) 9 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_345 : testOdd (walkStepPred 36 10 3 1956375 3699072) 9 49 = true := wk_wo_345_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_346_pl : PLift (testOdd (walkStepPred 36 10 3 1956375 3699072) 28 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_346 : testOdd (walkStepPred 36 10 3 1956375 3699072) 28 67 = true := wk_wo_346_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_347_pl : PLift (testOdd (walkStepPred 36 10 3 1956375 3699072) 5 123 = true) := ⟨by decide +kernel⟩
theorem wk_wo_347 : testOdd (walkStepPred 36 10 3 1956375 3699072) 5 123 = true := wk_wo_347_pl.down
theorem wk_wc_348 : testOdd (walkStepPred 36 10 3 1956375 3699072) 37 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_345 wk_wo_346
theorem wk_wc_349 : testOdd (walkStepPred 36 10 3 1956375 3699072) 42 49 = true := testOdd_split_eq (by decide) (by decide) wk_wc_348 wk_wo_347
theorem wk_ew_344 : walk 36 11 3 (47+2) 1956375 3699072 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_349
theorem wk_wh1_343 : (Nat.ble ((10^21-1)/47+1) 1956375 || (walk 36 11 3 (47+2)) 1956375 3699072) = true := or_right_true wk_ew_344
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_350_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 1956375 3699072 77064 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_350 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 1956375 3699072 77064 = true := wk_wh2_350_pl.down
theorem wk_wp47_342 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 30 41625 77064 77064 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_343 wk_wh2_350
theorem wk_wo_341 : testOdd (walkStepPred 36 11 4 41625 77064) 1 47 = true := testOdd_one (or_right_true wk_wp47_342)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_351_pl : PLift (testOdd (walkStepPred 36 11 4 41625 77064) 2 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_351 : testOdd (walkStepPred 36 11 4 41625 77064) 2 49 = true := wk_wo_351_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_356_pl : PLift (testOdd (walkStepPred 36 10 3 2206125 4161456) 14 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_356 : testOdd (walkStepPred 36 10 3 2206125 4161456) 14 55 = true := wk_wo_356_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_357_pl : PLift (testOdd (walkStepPred 36 10 3 2206125 4161456) 22 83 = true) := ⟨by decide +kernel⟩
theorem wk_wo_357 : testOdd (walkStepPred 36 10 3 2206125 4161456) 22 83 = true := wk_wo_357_pl.down
theorem wk_wc_358 : testOdd (walkStepPred 36 10 3 2206125 4161456) 36 55 = true := testOdd_split_eq (by decide) (by decide) wk_wo_356 wk_wo_357
theorem wk_ew_355 : walk 36 11 3 (53+2) 2206125 4161456 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_358
theorem wk_wh1_354 : (Nat.ble ((10^21-1)/53+1) 2206125 || (walk 36 11 3 (53+2)) 2206125 4161456) = true := or_right_true wk_ew_355
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_359_pl : PLift (powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2206125 4161456 77064 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_359 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2206125 4161456 77064 = true := wk_wh2_359_pl.down
theorem wk_wp53_353 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 30 41625 77064 77064 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_354 wk_wh2_359
theorem wk_wo_352 : testOdd (walkStepPred 36 11 4 41625 77064) 1 53 = true := testOdd_one (or_right_true wk_wp53_353)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_360_pl : PLift (testOdd (walkStepPred 36 11 4 41625 77064) 6 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_360 : testOdd (walkStepPred 36 11 4 41625 77064) 6 55 = true := wk_wo_360_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_361_pl : PLift (testOdd (walkStepPred 36 11 4 41625 77064) 17 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_361 : testOdd (walkStepPred 36 11 4 41625 77064) 17 67 = true := wk_wo_361_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_362_pl : PLift (testOdd (walkStepPred 36 11 4 41625 77064) 6 101 = true) := ⟨by decide +kernel⟩
theorem wk_wo_362 : testOdd (walkStepPred 36 11 4 41625 77064) 6 101 = true := wk_wo_362_pl.down
theorem wk_wc_363 : testOdd (walkStepPred 36 11 4 41625 77064) 2 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_317 wk_wo_318
theorem wk_wc_364 : testOdd (walkStepPred 36 11 4 41625 77064) 3 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_363 wk_wo_330
theorem wk_wc_365 : testOdd (walkStepPred 36 11 4 41625 77064) 4 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_364 wk_wo_340
theorem wk_wc_366 : testOdd (walkStepPred 36 11 4 41625 77064) 5 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_365 wk_wo_341
theorem wk_wc_367 : testOdd (walkStepPred 36 11 4 41625 77064) 7 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_366 wk_wo_351
theorem wk_wc_368 : testOdd (walkStepPred 36 11 4 41625 77064) 8 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_367 wk_wo_352
theorem wk_wc_369 : testOdd (walkStepPred 36 11 4 41625 77064) 14 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_368 wk_wo_360
theorem wk_wc_370 : testOdd (walkStepPred 36 11 4 41625 77064) 31 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_369 wk_wo_361
theorem wk_wc_371 : testOdd (walkStepPred 36 11 4 41625 77064) 37 39 = true := testOdd_split_eq (by decide) (by decide) wk_wc_370 wk_wo_362
theorem pl_eb_316 : walk 36 12 4 39 41625 77064 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_371
theorem pl_h1_315 : (Nat.ble 1000000000000000000000 41625 || (walk 36 12 4 39) 41625 77064) = true := or_right_true pl_eb_316
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_375_pl : PLift (testOdd (walkStepPred 36 11 4 1540125 2853396) 11 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_375 : testOdd (walkStepPred 36 11 4 1540125 2853396) 11 39 = true := wk_wo_375_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_376_pl : PLift (testOdd (walkStepPred 36 11 4 1540125 2853396) 19 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_376 : testOdd (walkStepPred 36 11 4 1540125 2853396) 19 61 = true := wk_wo_376_pl.down
theorem wk_wc_377 : testOdd (walkStepPred 36 11 4 1540125 2853396) 30 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_375 wk_wo_376
theorem pl_eb_374 : walk 36 12 4 39 1540125 2853396 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_377
theorem pl_h1_373 : (Nat.ble 1000000000000000000000 1540125 || (walk 36 12 4 39) 1540125 2853396) = true := or_right_true pl_eb_374
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_378_pl : PLift (powLoop 37 1000000000000000000000 (walk 36 12 4 39) 28 1540125 2853396 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_378 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 28 1540125 2853396 2028 = true := pl_h2_378_pl.down
theorem pl_h2_372 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 41625 77064 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_373 pl_h2_378
theorem p2_eb_314 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_315 pl_h2_372
theorem p2_h1_313 : (Nat.ble 27027027027027027028 1125 || scanWalkO_p37_36 1125 2028) = true := or_right_true p2_eb_314
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_384_pl : PLift (testOdd (walkStepPred 36 11 4 1040625 1929564) 7 39 = true) := ⟨by decide +kernel⟩
theorem wk_wo_384 : testOdd (walkStepPred 36 11 4 1040625 1929564) 7 39 = true := wk_wo_384_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_385_pl : PLift (testOdd (walkStepPred 36 11 4 1040625 1929564) 23 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_385 : testOdd (walkStepPred 36 11 4 1040625 1929564) 23 53 = true := wk_wo_385_pl.down
theorem wk_wc_386 : testOdd (walkStepPred 36 11 4 1040625 1929564) 30 39 = true := testOdd_split_eq (by decide) (by decide) wk_wo_384 wk_wo_385
theorem pl_eb_383 : walk 36 12 4 39 1040625 1929564 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_386
theorem pl_h1_382 : (Nat.ble 1000000000000000000000 1040625 || (walk 36 12 4 39) 1040625 1929564) = true := or_right_true pl_eb_383
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_387_pl : PLift (powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 1040625 1929564 50778 = true) := ⟨by decide +kernel⟩
theorem pl_h2_387 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 29 1040625 1929564 50778 = true := pl_h2_387_pl.down
theorem p2_eb_381 : powLoop 37 1000000000000000000000 (walk 36 12 4 39) 30 28125 50778 50778 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_382 pl_h2_387
theorem p2_h1_380 : (Nat.ble 27027027027027027028 28125 || scanWalkO_p37_36 28125 50778) = true := or_right_true p2_eb_381
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_388_pl : PLift (powLoop2 5 27027027027027027028 scanWalkO_p37_36 13 703125 1269528 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_388 : powLoop2 5 27027027027027027028 scanWalkO_p37_36 13 703125 1269528 13 = true := p2_h2_388_pl.down
theorem p2_h2_379 : powLoop2 5 27027027027027027028 scanWalkO_p37_36 14 28125 50778 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_380 p2_h2_388
theorem cert_walkO_p37_36 : powLoop2 5 27027027027027027028 scanWalkO_p37_36 15 1125 2028 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_313 p2_h2_379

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


private theorem prime_p29 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (29 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 29^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 29^e * number ys) < 13 * powerSum 5 v5 * powerSum 29 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 29^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 29 e * divisorSum ys - 2 * (9 * 5^v5 * 29^e * number ys)) ≤ 9 * 5^v5 * 29^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 29 e * divisorSum ys - 2 * (9 * 5^v5 * 29^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 29 e * divisorSum ys - 2 * (9 * 5^v5 * 29^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 29^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 29 e * divisorSum ys - 2 * (9 * 5^v5 * 29^e * number ys) :=
  solve_H234_prime (p := 29) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p29)
    (g := 36) (v_lo := 2) (r_len := 1) (minM := 6525) (mult := 8) (capB := 90000000000)
    (capWOut := 34482758620689655173) (mr := 4) (k := 170) (n_cov := 5528) (last := 75) (L := [1, 3, 5, 9, 15, 25, 29, 45, 75]) (D := [87, 145, 225, 261, 435, 725, 1305, 2175])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p29_pl.down norun_p29_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p29 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 := by
        simp only [gaps_p29, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p29_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p29_22
      · subst hz_ok_1; exact cert_walkE_p29_36) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p29, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p29_36)

private theorem prime_p31 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (31 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 31^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 31^e * number ys) < 13 * powerSum 5 v5 * powerSum 31 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 31^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 31 e * divisorSum ys - 2 * (9 * 5^v5 * 31^e * number ys)) ≤ 9 * 5^v5 * 31^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 31 e * divisorSum ys - 2 * (9 * 5^v5 * 31^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 31 e * divisorSum ys - 2 * (9 * 5^v5 * 31^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 31^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 31 e * divisorSum ys - 2 * (9 * 5^v5 * 31^e * number ys) :=
  solve_H234_prime (p := 31) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p31)
    (g := 67) (v_lo := 3) (r_len := 1) (minM := 6975) (mult := 8) (capB := 90000000000)
    (capWOut := 32258064516129032259) (mr := 4) (k := 234) (n_cov := 5853) (last := 93) (L := [1, 3, 5, 9, 15, 25, 31, 45, 75, 93]) (D := [155, 225, 279, 465, 775, 1395, 2325])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p31_pl.down norun_p31_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p31 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 := by
        simp only [gaps_p31, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p31_2
      · subst hz_ok_0; exact cert_walkE_p31_22) (fun z hz h2 h3 => by simp only [gaps_p31, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega)

private theorem prime_p37 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (37 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 37^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 37^e * number ys) < 13 * powerSum 5 v5 * powerSum 37 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 37^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 37 e * divisorSum ys - 2 * (9 * 5^v5 * 37^e * number ys)) ≤ 9 * 5^v5 * 37^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 37 e * divisorSum ys - 2 * (9 * 5^v5 * 37^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 37 e * divisorSum ys - 2 * (9 * 5^v5 * 37^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 37^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 37 e * divisorSum ys - 2 * (9 * 5^v5 * 37^e * number ys) :=
  solve_H234_prime (p := 37) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p37)
    (g := 36) (v_lo := 1) (r_len := 1) (minM := 8325) (mult := 8) (capB := 90000000000)
    (capWOut := 27027027027027027028) (mr := 4) (k := 178) (n_cov := 6952) (last := 75) (L := [1, 3, 5, 9, 15, 25, 37, 45, 75]) (D := [111, 185, 225, 333, 555, 925, 1665, 2775])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p37_pl.down norun_p37_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p37 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 := by
        simp only [gaps_p37, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p37_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p37_22
      · subst hz_ok_1; exact cert_walkE_p37_36) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p37, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p37_36)

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b)
    (hb5 : 2 ≤ b.factorization 5) (hn17b : ¬ 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b) (hor : 29 ∣ b ∨ 31 ∣ b ∨ 37 ∣ b)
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
  have hp_ge29 : 29 ≤ p := by
    have hpmem : (p, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpdvd : p ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
    have hp_lt_q : p < q := by
      have hqmem' : (q, n.factorization q) ∈ (p, e) :: xs2 := by
        rcases List.mem_cons.mp qmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · exact h
      rcases List.mem_cons.mp hqmem' with h | h
      · have hpeq : p = q := (congrArg Prod.fst h).symm
        obtain _ | ⟨y, _⟩ := xs2
        · exact absurd rfl hxs2_ne
        have hy_gt : p < y.1 := (List.pairwise_cons.mp sorted1).1 y List.mem_cons_self
        have hy_le : y.1 ≤ q := xmax y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        omega
      · exact (List.pairwise_cons.mp sorted1).1 _ h
    have hpb : p ∣ b := by
      rcases hp_pr.dvd_mul.mp hpdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hp_pr hq).mp h; omega
    have : p ≠ 17 := fun h => hn17b (h ▸ hpb)
    have : p ≠ 19 := fun h => hn19b (h ▸ hpb)
    have : p ≠ 23 := fun h => hn23b (h ▸ hpb)
    have hchk : ∀ x < 29, 17 ≤ x → x.Prime → x = 17 ∨ x = 19 ∨ x = 23 := by decide +kernel
    by_contra! hlt
    rcases hchk p hlt hp_ge17 hp_pr with h | h | h <;> omega
  have hp_le37 : p ≤ 37 := by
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
    rcases hor with d29 | d31 | d37
    · exact (hmem_le 29 (by decide) (by decide) d29).trans (by decide)
    · exact (hmem_le 31 (by decide) (by decide) d31).trans (by decide)
    · exact hmem_le 37 (by decide) (by decide) d37
  have hp_mem : p = 29 ∨ p = 31 ∨ p = 37 := by
    have hchk : ∀ x ≤ 37, 29 ≤ x → x.Prime → x = 29 ∨ x = 31 ∨ x = 37 := by decide +kernel
    exact hchk p hp_le37 hp_ge29 hp_pr
  rw [hsig_p, hne_p]
  rcases hp_mem with rfl | hp_m_0
  · exact prime_p29 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_0 with rfl | hp_m_1
  · exact prime_p31 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  · subst hp_m_1; exact prime_p37 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hn17b hn19b hn23b hor hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hn17b hn19b hn23b hor hb hq largest bound odd abundant primitive three_n hgt4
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
