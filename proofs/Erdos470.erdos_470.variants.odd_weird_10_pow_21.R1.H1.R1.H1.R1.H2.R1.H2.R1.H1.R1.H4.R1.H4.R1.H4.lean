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

def scanBoot_p41 (m s : ℕ) : Bool := powers 41 95000000000 m s (bootGen 9225 9 95000000000 8 43)
def scanWalkE_p41_2 (m s : ℕ) : Bool := powers 41 1000000000000000000000 m s (walk 2 12 4 43)
def scanWalkE_p41_22 (m s : ℕ) : Bool := powers 41 1000000000000000000000 m s (walk 22 12 4 43)
def scanWalkE_p41_36 (m s : ℕ) : Bool := powers 41 1000000000000000000000 m s (walk 36 12 4 43)
def scanWalkO_p41_36 (m s : ℕ) : Bool := powers 41 1000000000000000000000 m s (walk 36 12 4 43)
def scanBoot_p43 (m s : ℕ) : Bool := powers 43 95000000000 m s (bootGen 9675 9 95000000000 8 45)
def scanWalkE_p43_2 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 2 12 4 45)
def scanWalkE_p43_22 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 22 12 4 45)
def scanWalkE_p43_36 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 36 12 4 45)
def scanWalkO_p43_36 (m s : ℕ) : Bool := powers 43 1000000000000000000000 m s (walk 36 12 4 45)
def scanBoot_p47 (m s : ℕ) : Bool := powers 47 95000000000 m s (bootGen 10575 9 95000000000 8 49)
def scanWalkE_p47_2 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 2 12 4 49)
def scanWalkE_p47_22 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 22 12 4 49)
def scanWalkE_p47_36 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 36 12 4 49)
def scanWalkO_p47_36 (m s : ℕ) : Bool := powers 47 1000000000000000000000 m s (walk 36 12 4 49)
def scanBoot_p53 (m s : ℕ) : Bool := powers 53 95000000000 m s (bootGen 11925 9 95000000000 8 55)
def scanWalkE_p53_2 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 2 12 4 55)
def scanWalkE_p53_22 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 22 12 4 55)
def scanWalkE_p53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 4 55)
def scanWalkO_p53_36 (m s : ℕ) : Bool := powers 53 1000000000000000000000 m s (walk 36 12 4 55)
def scanBoot_p59 (m s : ℕ) : Bool := powers 59 95000000000 m s (bootGen 13275 9 95000000000 8 61)
def scanWalkE_p59_2 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 2 12 4 61)
def scanWalkE_p59_22 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 22 12 4 61)
def scanWalkE_p59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 4 61)
def scanWalkE_p59_56 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 56 12 4 61)
def scanWalkO_p59_36 (m s : ℕ) : Bool := powers 59 1000000000000000000000 m s (walk 36 12 4 61)
def scanBoot_p61 (m s : ℕ) : Bool := powers 61 95000000000 m s (bootGen 13725 9 95000000000 8 63)
def scanWalkE_p61_2 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 2 12 4 63)
def scanWalkE_p61_22 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 22 12 4 63)
def scanWalkE_p61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 4 63)
def scanWalkE_p61_56 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 56 12 4 63)
def scanWalkO_p61_36 (m s : ℕ) : Bool := powers 61 1000000000000000000000 m s (walk 36 12 4 63)
def scanBoot_p67 (m s : ℕ) : Bool := powers 67 95000000000 m s (bootGen 15075 9 95000000000 8 69)
def scanWalkE_p67_2 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 2 12 4 69)
def scanWalkE_p67_22 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 22 12 4 69)
def scanWalkE_p67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 4 69)
def scanWalkE_p67_56 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 56 12 4 69)
def scanWalkE_p67_198 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 198 12 4 69)
def scanWalkO_p67_36 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 36 12 4 69)
def scanWalkO_p67_198 (m s : ℕ) : Bool := powers 67 1000000000000000000000 m s (walk 198 12 4 69)
def scanBoot_p71 (m s : ℕ) : Bool := powers 71 95000000000 m s (bootGen 15975 9 95000000000 8 73)
def scanWalkE_p71_2 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 2 12 4 73)
def scanWalkE_p71_22 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 22 12 4 73)
def scanWalkE_p71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 4 73)
def scanWalkE_p71_56 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 56 12 4 73)
def scanWalkE_p71_182 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 182 12 4 73)
def scanWalkE_p71_202 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 202 12 4 73)
def scanWalkO_p71_36 (m s : ℕ) : Bool := powers 71 1000000000000000000000 m s (walk 36 12 4 73)
def scanBoot_p73 (m s : ℕ) : Bool := powers 73 95000000000 m s (bootGen 16425 9 95000000000 8 75)
def scanWalkE_p73_2 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 2 12 4 75)
def scanWalkE_p73_22 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 22 12 4 75)
def scanWalkE_p73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 4 75)
def scanWalkE_p73_56 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 56 12 4 75)
def scanWalkE_p73_184 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 184 12 4 75)
def scanWalkE_p73_204 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 204 12 4 75)
def scanWalkO_p73_36 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 36 12 4 75)
def scanWalkO_p73_204 (m s : ℕ) : Bool := powers 73 1000000000000000000000 m s (walk 204 12 4 75)
def scanBoot_p79 (m s : ℕ) : Bool := powers 79 95000000000 m s (bootGen 17775 9 95000000000 8 81)
def scanWalkE_p79_2 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 2 12 4 81)
def scanWalkE_p79_22 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 22 12 4 81)
def scanWalkE_p79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 4 81)
def scanWalkE_p79_56 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 56 12 4 81)
def scanWalkE_p79_190 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 190 12 4 81)
def scanWalkE_p79_210 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 210 12 4 81)
def scanWalkO_p79_36 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 36 12 4 81)
def scanWalkO_p79_210 (m s : ℕ) : Bool := powers 79 1000000000000000000000 m s (walk 210 12 4 81)
def scanBoot_p83 (m s : ℕ) : Bool := powers 83 95000000000 m s (bootGen 18675 9 95000000000 8 85)
def scanWalkE_p83_2 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 2 12 4 85)
def scanWalkE_p83_22 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 22 12 4 85)
def scanWalkE_p83_36 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 36 12 4 85)
def scanWalkE_p83_56 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 56 12 4 85)
def scanWalkE_p83_194 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 194 12 4 85)
def scanWalkE_p83_214 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 214 12 4 85)
def scanWalkO_p83_36 (m s : ℕ) : Bool := powers 83 1000000000000000000000 m s (walk 36 12 4 85)
def scanBoot_p89 (m s : ℕ) : Bool := powers 89 95000000000 m s (bootGen 20025 9 95000000000 8 91)
def scanWalkE_p89_2 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 2 12 4 91)
def scanWalkE_p89_22 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 22 12 4 91)
def scanWalkE_p89_36 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 36 12 4 91)
def scanWalkE_p89_56 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 56 12 4 91)
def scanWalkE_p89_156 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 156 12 4 91)
def scanWalkE_p89_200 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 200 12 4 91)
def scanWalkE_p89_220 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 220 12 4 91)
def scanWalkO_p89_36 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 36 12 4 91)
def scanWalkO_p89_156 (m s : ℕ) : Bool := powers 89 1000000000000000000000 m s (walk 156 12 4 91)
def scanBoot_p97 (m s : ℕ) : Bool := powers 97 95000000000 m s (bootGen 21825 9 95000000000 8 99)
def scanWalkE_p97_2 (m s : ℕ) : Bool := powers 97 1000000000000000000000 m s (walk 2 12 4 99)
def scanWalkE_p97_22 (m s : ℕ) : Bool := powers 97 1000000000000000000000 m s (walk 22 12 4 99)
def scanWalkE_p97_36 (m s : ℕ) : Bool := powers 97 1000000000000000000000 m s (walk 36 12 4 99)
def scanWalkE_p97_56 (m s : ℕ) : Bool := powers 97 1000000000000000000000 m s (walk 56 12 4 99)
def scanWalkE_p97_208 (m s : ℕ) : Bool := powers 97 1000000000000000000000 m s (walk 208 12 4 99)
def scanWalkO_p97_36 (m s : ℕ) : Bool := powers 97 1000000000000000000000 m s (walk 36 12 4 99)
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

private def gaps_p41 : List ℕ := [2, 7, 11, 22, 36]
private def seed_p41_pl : PLift (seedCheck32 gaps_p41 9225 36 182 7664 75 [1, 3, 5, 9, 15, 25, 41, 45, 75] [123, 205, 225, 369, 615, 1025, 1845, 3075] [5, 41]) := ⟨by decide +kernel⟩
private def norun_p41_pl : PLift (noRun gaps_p41 1 = true) := ⟨by decide +kernel⟩
private def gaps_p43 : List ℕ := [2, 7, 11, 22, 36]
private def seed_p43_pl : PLift (seedCheck32 gaps_p43 9675 36 184 8020 75 [1, 3, 5, 9, 15, 25, 43, 45, 75] [129, 215, 225, 387, 645, 1075, 1935, 3225] [5, 43]) := ⟨by decide +kernel⟩
private def norun_p43_pl : PLift (noRun gaps_p43 1 = true) := ⟨by decide +kernel⟩
private def gaps_p47 : List ℕ := [2, 7, 11, 22, 36]
private def seed_p47_pl : PLift (seedCheck32 gaps_p47 10575 36 113 8732 47 [1, 3, 5, 9, 15, 25, 45, 47] [75, 141, 225, 235, 423, 705, 1175, 2115, 3525] [5, 47]) := ⟨by decide +kernel⟩
private def norun_p47_pl : PLift (noRun gaps_p47 1 = true) := ⟨by decide +kernel⟩
private def gaps_p53 : List ℕ := [2, 7, 11, 22, 36, 47, 195]
private def seed_p53_1_pl : PLift (seedCheck32 gaps_p53 11925 195 684 9641 265 [1, 3, 5, 9, 15, 25, 45, 53, 75, 159, 225, 265] [477, 795, 1325, 2385, 3975] [5]) := ⟨by decide +kernel⟩
private def seed_p53_2_pl : PLift (seedCheck32 gaps_p53 632025 195 684 521568 265 [1, 3, 5, 9, 15, 25, 45, 53, 75, 159, 225, 265] [477, 795, 1325, 2385, 2809, 3975, 8427, 11925, 14045, 25281, 42135, 70225, 126405, 210675] [5, 53]) := ⟨by decide +kernel⟩
private def norun_p53_pl : PLift (noRun gaps_p53 1 = true) := ⟨by decide +kernel⟩
private def gaps_p59 : List ℕ := [2, 7, 11, 22, 36, 47, 56]
private def seed_p59_pl : PLift (seedCheck32 gaps_p59 13275 56 357 10848 177 [1, 3, 5, 9, 15, 25, 45, 59, 75, 177] [225, 295, 531, 885, 1475, 2655, 4425] [5, 59]) := ⟨by decide +kernel⟩
private def norun_p59_pl : PLift (noRun gaps_p59 1 = true) := ⟨by decide +kernel⟩
private def gaps_p61 : List ℕ := [2, 7, 11, 22, 36, 47, 56]
private def seed_p61_pl : PLift (seedCheck32 gaps_p61 13725 56 365 11204 183 [1, 3, 5, 9, 15, 25, 45, 61, 75, 183] [225, 305, 549, 915, 1525, 2745, 4575] [5, 61]) := ⟨by decide +kernel⟩
private def norun_p61_pl : PLift (noRun gaps_p61 1 = true) := ⟨by decide +kernel⟩
private def gaps_p67 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 189, 198, 223]
private def seed_p67_1_pl : PLift (seedCheck32 gaps_p67 15075 223 1385 12105 603 [1, 3, 5, 9, 15, 25, 45, 67, 75, 201, 225, 335, 603] [1005, 1675, 3015, 5025] [5]) := ⟨by decide +kernel⟩
private def seed_p67_2_pl : PLift (seedCheck32 gaps_p67 1010025 223 1385 826222 603 [1, 3, 5, 9, 15, 25, 45, 67, 75, 201, 225, 335, 603] [1005, 1675, 3015, 4489, 5025, 13467, 15075, 22445, 40401, 67335, 112225, 202005, 336675] [5, 67]) := ⟨by decide +kernel⟩
private def norun_p67_pl : PLift (noRun gaps_p67 1 = true) := ⟨by decide +kernel⟩
private def gaps_p71 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 67, 182, 193, 202]
private def seed_p71_1_pl : PLift (seedCheck32 gaps_p71 15975 202 1478 12838 639 [1, 3, 5, 9, 15, 25, 45, 71, 75, 213, 225, 355, 639] [1065, 1775, 3195, 5325] [5]) := ⟨by decide +kernel⟩
private def seed_p71_2_pl : PLift (seedCheck32 gaps_p71 1134225 202 1478 926111 639 [1, 3, 5, 9, 15, 25, 45, 71, 75, 213, 225, 355, 639] [1065, 1775, 3195, 5041, 5325, 15123, 15975, 25205, 45369, 75615, 126025, 226845, 378075] [5, 71]) := ⟨by decide +kernel⟩
private def norun_p71_pl : PLift (noRun gaps_p71 1 = true) := ⟨by decide +kernel⟩
private def gaps_p73 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 67, 184, 195, 204, 215]
private def seed_p73_1_pl : PLift (seedCheck32 gaps_p73 16425 215 1501 13181 657 [1, 3, 5, 9, 15, 25, 45, 73, 75, 219, 225, 365, 657] [1095, 1825, 3285, 5475] [5]) := ⟨by decide +kernel⟩
private def seed_p73_2_pl : PLift (seedCheck32 gaps_p73 1199025 215 1501 978168 657 [1, 3, 5, 9, 15, 25, 45, 73, 75, 219, 225, 365, 657] [1095, 1825, 3285, 5329, 5475, 15987, 16425, 26645, 47961, 79935, 133225, 239805, 399675] [5, 73]) := ⟨by decide +kernel⟩
private def norun_p73_pl : PLift (noRun gaps_p73 1 = true) := ⟨by decide +kernel⟩
private def gaps_p79 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 67, 190, 201, 210, 221]
private def seed_p79_1_pl : PLift (seedCheck32 gaps_p79 17775 221 1603 14243 711 [1, 3, 5, 9, 15, 25, 45, 75, 79, 225, 237, 395, 711] [1185, 1975, 3555, 5925] [5]) := ⟨by decide +kernel⟩
private def seed_p79_2_pl : PLift (seedCheck32 gaps_p79 1404225 221 1603 1142916 711 [1, 3, 5, 9, 15, 25, 45, 75, 79, 225, 237, 395, 711] [1185, 1975, 3555, 5925, 6241, 17775, 18723, 31205, 56169, 93615, 156025, 280845, 468075] [5, 79]) := ⟨by decide +kernel⟩
private def norun_p79_pl : PLift (noRun gaps_p79 1 = true) := ⟨by decide +kernel⟩
private def gaps_p83 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 67, 194, 205, 214]
private def seed_p83_1_pl : PLift (seedCheck32 gaps_p83 18675 214 1682 14962 747 [1, 3, 5, 9, 15, 25, 45, 75, 83, 225, 249, 415, 747] [1245, 2075, 3735, 6225] [5]) := ⟨by decide +kernel⟩
private def seed_p83_2_pl : PLift (seedCheck32 gaps_p83 1550025 214 1682 1259879 747 [1, 3, 5, 9, 15, 25, 45, 75, 83, 225, 249, 415, 747] [1245, 2075, 3735, 6225, 6889, 18675, 20667, 34445, 62001, 103335, 172225, 310005, 516675] [5, 83]) := ⟨by decide +kernel⟩
private def norun_p83_pl : PLift (noRun gaps_p83 1 = true) := ⟨by decide +kernel⟩
private def gaps_p89 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 67, 111, 156, 200, 211, 220]
private def seed_p89_1_pl : PLift (seedCheck32 gaps_p89 20025 220 1784 16024 801 [1, 3, 5, 9, 15, 25, 45, 75, 89, 225, 267, 445, 801] [1335, 2225, 4005, 6675] [5]) := ⟨by decide +kernel⟩
private def seed_p89_2_pl : PLift (seedCheck32 gaps_p89 1782225 220 1784 1445987 801 [1, 3, 5, 9, 15, 25, 45, 75, 89, 225, 267, 445, 801] [1335, 2225, 4005, 6675, 7921, 20025, 23763, 39605, 71289, 118815, 198025, 356445, 594075] [5, 89]) := ⟨by decide +kernel⟩
private def norun_p89_pl : PLift (noRun gaps_p89 1 = true) := ⟨by decide +kernel⟩
private def gaps_p97 : List ℕ := [2, 7, 11, 22, 36, 47, 56, 67, 208, 219, 281]
private def seed_p97_1_pl : PLift (seedCheck32 gaps_p97 21825 281 1867 17387 873 [1, 3, 5, 9, 15, 25, 45, 75, 97, 225, 291, 485, 873] [1455, 2425, 4365, 7275] [5]) := ⟨by decide +kernel⟩
private def seed_p97_2_pl : PLift (seedCheck32 gaps_p97 2117025 281 1867 1714014 873 [1, 3, 5, 9, 15, 25, 45, 75, 97, 225, 291, 485, 873] [1455, 2425, 4365, 7275, 9409, 21825, 28227, 47045, 84681, 141135, 235225, 423405, 705675] [5, 97]) := ⟨by decide +kernel⟩
private def norun_p97_pl : PLift (noRun gaps_p97 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_1_pl : PLift ((Nat.ble 95000000000 225 || scanBoot_p41 225 403) = true) := ⟨by decide +kernel⟩
theorem pl_h1_1 : (Nat.ble 95000000000 225 || scanBoot_p41 225 403) = true := pl_h1_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_3_pl : PLift ((Nat.ble 95000000000 1125 || scanBoot_p41 1125 2028) = true) := ⟨by decide +kernel⟩
theorem pl_h1_3 : (Nat.ble 95000000000 1125 || scanBoot_p41 1125 2028) = true := pl_h1_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_4_pl : PLift (powLoop 5 95000000000 scanBoot_p41 12 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_4 : powLoop 5 95000000000 scanBoot_p41 12 1125 2028 13 = true := pl_h2_4_pl.down
theorem pl_h2_2 : powLoop 5 95000000000 scanBoot_p41 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_3 pl_h2_4
theorem cert_boot_p41 : powLoop 5 95000000000 scanBoot_p41 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p41_2_pl : PLift (powLoop2 5 24390243902439024391 scanWalkE_p41_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p41_2 : powLoop2 5 24390243902439024391 scanWalkE_p41_2 15 225 403 13 = true := cert_walkE_p41_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p41_22_pl : PLift (powLoop2 5 24390243902439024391 scanWalkE_p41_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p41_22 : powLoop2 5 24390243902439024391 scanWalkE_p41_22 15 225 403 13 = true := cert_walkE_p41_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_13_pl : PLift (testOdd (walkStepPred 36 10 3 396675 744744) 8 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_13 : testOdd (walkStepPred 36 10 3 396675 744744) 8 45 = true := wk_wo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_14_pl : PLift (testOdd (walkStepPred 36 10 3 396675 744744) 29 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_14 : testOdd (walkStepPred 36 10 3 396675 744744) 29 61 = true := wk_wo_14_pl.down
theorem wk_wc_15 : testOdd (walkStepPred 36 10 3 396675 744744) 37 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_13 wk_wo_14
theorem wk_ew_12 : walk 36 11 3 (43+2) 396675 744744 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_15
theorem wk_wh1_11 : (Nat.ble ((10^21-1)/43+1) 396675 || (walk 36 11 3 (43+2)) 396675 744744) = true := or_right_true wk_ew_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_16_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 396675 744744 16926 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_16 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 396675 744744 16926 = true := wk_wh2_16_pl.down
theorem wk_wp43_10 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 30 9225 16926 16926 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_11 wk_wh2_16
theorem wk_wo_9 : testOdd (walkStepPred 36 11 4 9225 16926) 1 43 = true := testOdd_one (or_right_true wk_wp43_10)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_17_pl : PLift (testOdd (walkStepPred 36 11 4 9225 16926) 1 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_17 : testOdd (walkStepPred 36 11 4 9225 16926) 1 45 = true := wk_wo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_22_pl : PLift (testOdd (walkStepPred 36 10 3 433575 812448) 17 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_22 : testOdd (walkStepPred 36 10 3 433575 812448) 17 49 = true := wk_wo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_23_pl : PLift (testOdd (walkStepPred 36 10 3 433575 812448) 15 83 = true) := ⟨by decide +kernel⟩
theorem wk_wo_23 : testOdd (walkStepPred 36 10 3 433575 812448) 15 83 = true := wk_wo_23_pl.down
theorem wk_wc_24 : testOdd (walkStepPred 36 10 3 433575 812448) 32 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_22 wk_wo_23
theorem wk_ew_21 : walk 36 11 3 (47+2) 433575 812448 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_24
theorem wk_wh1_20 : (Nat.ble ((10^21-1)/47+1) 433575 || (walk 36 11 3 (47+2)) 433575 812448) = true := or_right_true wk_ew_21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_25_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 433575 812448 16926 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_25 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 433575 812448 16926 = true := wk_wh2_25_pl.down
theorem wk_wp47_19 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 30 9225 16926 16926 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_20 wk_wh2_25
theorem wk_wo_18 : testOdd (walkStepPred 36 11 4 9225 16926) 1 47 = true := testOdd_one (or_right_true wk_wp47_19)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_26_pl : PLift (testOdd (walkStepPred 36 11 4 9225 16926) 6 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_26 : testOdd (walkStepPred 36 11 4 9225 16926) 6 49 = true := wk_wo_26_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_27_pl : PLift (testOdd (walkStepPred 36 11 4 9225 16926) 22 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_27 : testOdd (walkStepPred 36 11 4 9225 16926) 22 61 = true := wk_wo_27_pl.down
theorem wk_wc_28 : testOdd (walkStepPred 36 11 4 9225 16926) 2 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_9 wk_wo_17
theorem wk_wc_29 : testOdd (walkStepPred 36 11 4 9225 16926) 3 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_28 wk_wo_18
theorem wk_wc_30 : testOdd (walkStepPred 36 11 4 9225 16926) 9 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_29 wk_wo_26
theorem wk_wc_31 : testOdd (walkStepPred 36 11 4 9225 16926) 31 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_30 wk_wo_27
theorem pl_eb_8 : walk 36 12 4 43 9225 16926 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_31
theorem pl_h1_7 : (Nat.ble 1000000000000000000000 9225 || (walk 36 12 4 43) 9225 16926) = true := or_right_true pl_eb_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_35_pl : PLift (testOdd (walkStepPred 36 11 4 378225 694369) 9 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_35 : testOdd (walkStepPred 36 11 4 378225 694369) 9 43 = true := wk_wo_35_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_36_pl : PLift (testOdd (walkStepPred 36 11 4 378225 694369) 15 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_36 : testOdd (walkStepPred 36 11 4 378225 694369) 15 61 = true := wk_wo_36_pl.down
theorem wk_wc_37 : testOdd (walkStepPred 36 11 4 378225 694369) 24 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_35 wk_wo_36
theorem pl_eb_34 : walk 36 12 4 43 378225 694369 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_37
theorem pl_h1_33 : (Nat.ble 1000000000000000000000 378225 || (walk 36 12 4 43) 378225 694369) = true := or_right_true pl_eb_34
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_38_pl : PLift (powLoop 41 1000000000000000000000 (walk 36 12 4 43) 28 378225 694369 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_38 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 28 378225 694369 403 = true := pl_h2_38_pl.down
theorem pl_h2_32 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 9225 16926 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_33 pl_h2_38
theorem p2_eb_6 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_7 pl_h2_32
theorem p2_h1_5 : (Nat.ble 24390243902439024391 225 || scanWalkE_p41_36 225 403) = true := or_right_true p2_eb_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_44_pl : PLift (testOdd (walkStepPred 36 11 4 230625 426426) 2 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_44 : testOdd (walkStepPred 36 11 4 230625 426426) 2 43 = true := wk_wo_44_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_45_pl : PLift (testOdd (walkStepPred 36 11 4 230625 426426) 26 47 = true) := ⟨by decide +kernel⟩
theorem wk_wo_45 : testOdd (walkStepPred 36 11 4 230625 426426) 26 47 = true := wk_wo_45_pl.down
theorem wk_wc_46 : testOdd (walkStepPred 36 11 4 230625 426426) 28 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_44 wk_wo_45
theorem pl_eb_43 : walk 36 12 4 43 230625 426426 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_46
theorem pl_h1_42 : (Nat.ble 1000000000000000000000 230625 || (walk 36 12 4 43) 230625 426426) = true := or_right_true pl_eb_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_47_pl : PLift (powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 230625 426426 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_47 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 230625 426426 10153 = true := pl_h2_47_pl.down
theorem p2_eb_41 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_42 pl_h2_47
theorem p2_h1_40 : (Nat.ble 24390243902439024391 5625 || scanWalkE_p41_36 5625 10153) = true := or_right_true p2_eb_41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_51_pl : PLift ((Nat.ble 1000000000000000000000 5765625 || (walk 36 12 4 43) 5765625 10663926) = true) := ⟨by decide +kernel⟩
theorem pl_h1_51 : (Nat.ble 1000000000000000000000 5765625 || (walk 36 12 4 43) 5765625 10663926) = true := pl_h1_51_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_52_pl : PLift (powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 5765625 10663926 253903 = true) := ⟨by decide +kernel⟩
theorem pl_h2_52 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 5765625 10663926 253903 = true := pl_h2_52_pl.down
theorem p2_eb_50 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 30 140625 253903 253903 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_51 pl_h2_52
theorem p2_h1_49 : (Nat.ble 24390243902439024391 140625 || scanWalkE_p41_36 140625 253903) = true := or_right_true p2_eb_50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_53_pl : PLift (powLoop2 5 24390243902439024391 scanWalkE_p41_36 12 3515625 6347653 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_53 : powLoop2 5 24390243902439024391 scanWalkE_p41_36 12 3515625 6347653 13 = true := p2_h2_53_pl.down
theorem p2_h2_48 : powLoop2 5 24390243902439024391 scanWalkE_p41_36 13 140625 253903 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_49 p2_h2_53
theorem p2_h2_39 : powLoop2 5 24390243902439024391 scanWalkE_p41_36 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_40 p2_h2_48
theorem cert_walkE_p41_36 : powLoop2 5 24390243902439024391 scanWalkE_p41_36 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_5 p2_h2_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_62_pl : PLift (testOdd (walkStepPred 36 10 3 1983375 3747744) 4 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_62 : testOdd (walkStepPred 36 10 3 1983375 3747744) 4 45 = true := wk_wo_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_63_pl : PLift (testOdd (walkStepPred 36 10 3 1983375 3747744) 7 53 = true) := ⟨by decide +kernel⟩
theorem wk_wo_63 : testOdd (walkStepPred 36 10 3 1983375 3747744) 7 53 = true := wk_wo_63_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_64_pl : PLift (testOdd (walkStepPred 36 10 3 1983375 3747744) 33 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_64 : testOdd (walkStepPred 36 10 3 1983375 3747744) 33 67 = true := wk_wo_64_pl.down
theorem wk_wc_65 : testOdd (walkStepPred 36 10 3 1983375 3747744) 11 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_62 wk_wo_63
theorem wk_wc_66 : testOdd (walkStepPred 36 10 3 1983375 3747744) 44 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_65 wk_wo_64
theorem wk_ew_61 : walk 36 11 3 (43+2) 1983375 3747744 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_66
theorem wk_wh1_60 : (Nat.ble ((10^21-1)/43+1) 1983375 || (walk 36 11 3 (43+2)) 1983375 3747744) = true := or_right_true wk_ew_61
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_67_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 1983375 3747744 85176 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_67 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 29 1983375 3747744 85176 = true := wk_wh2_67_pl.down
theorem wk_wp43_59 : powLoop 43 ((10^21-1)/43+1) (walk 36 11 3 (43+2)) 30 46125 85176 85176 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_60 wk_wh2_67
theorem wk_wo_58 : testOdd (walkStepPred 36 11 4 46125 85176) 1 43 = true := testOdd_one (or_right_true wk_wp43_59)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_68_pl : PLift (testOdd (walkStepPred 36 11 4 46125 85176) 1 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_68 : testOdd (walkStepPred 36 11 4 46125 85176) 1 45 = true := wk_wo_68_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_73_pl : PLift (testOdd (walkStepPred 36 10 3 2167875 4088448) 9 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_73 : testOdd (walkStepPred 36 10 3 2167875 4088448) 9 49 = true := wk_wo_73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_74_pl : PLift (testOdd (walkStepPred 36 10 3 2167875 4088448) 30 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_74 : testOdd (walkStepPred 36 10 3 2167875 4088448) 30 67 = true := wk_wo_74_pl.down
theorem wk_wc_75 : testOdd (walkStepPred 36 10 3 2167875 4088448) 39 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_73 wk_wo_74
theorem wk_ew_72 : walk 36 11 3 (47+2) 2167875 4088448 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_75
theorem wk_wh1_71 : (Nat.ble ((10^21-1)/47+1) 2167875 || (walk 36 11 3 (47+2)) 2167875 4088448) = true := or_right_true wk_ew_72
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_76_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 2167875 4088448 85176 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_76 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 2167875 4088448 85176 = true := wk_wh2_76_pl.down
theorem wk_wp47_70 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 30 46125 85176 85176 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_71 wk_wh2_76
theorem wk_wo_69 : testOdd (walkStepPred 36 11 4 46125 85176) 1 47 = true := testOdd_one (or_right_true wk_wp47_70)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_77_pl : PLift (testOdd (walkStepPred 36 11 4 46125 85176) 2 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_77 : testOdd (walkStepPred 36 11 4 46125 85176) 2 49 = true := wk_wo_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_80_pl : PLift ((Nat.ble ((10^21-1)/53+1) 2444625 || (walk 36 11 3 (53+2)) 2444625 4599504) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_80 : (Nat.ble ((10^21-1)/53+1) 2444625 || (walk 36 11 3 (53+2)) 2444625 4599504) = true := wk_wh1_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_81_pl : PLift (powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2444625 4599504 85176 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_81 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2444625 4599504 85176 = true := wk_wh2_81_pl.down
theorem wk_wp53_79 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 30 46125 85176 85176 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_80 wk_wh2_81
theorem wk_wo_78 : testOdd (walkStepPred 36 11 4 46125 85176) 1 53 = true := testOdd_one (or_right_true wk_wp53_79)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_82_pl : PLift (testOdd (walkStepPred 36 11 4 46125 85176) 6 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_82 : testOdd (walkStepPred 36 11 4 46125 85176) 6 55 = true := wk_wo_82_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_83_pl : PLift (testOdd (walkStepPred 36 11 4 46125 85176) 23 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_83 : testOdd (walkStepPred 36 11 4 46125 85176) 23 67 = true := wk_wo_83_pl.down
theorem wk_wc_84 : testOdd (walkStepPred 36 11 4 46125 85176) 2 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_58 wk_wo_68
theorem wk_wc_85 : testOdd (walkStepPred 36 11 4 46125 85176) 3 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_84 wk_wo_69
theorem wk_wc_86 : testOdd (walkStepPred 36 11 4 46125 85176) 5 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_85 wk_wo_77
theorem wk_wc_87 : testOdd (walkStepPred 36 11 4 46125 85176) 6 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_86 wk_wo_78
theorem wk_wc_88 : testOdd (walkStepPred 36 11 4 46125 85176) 12 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_87 wk_wo_82
theorem wk_wc_89 : testOdd (walkStepPred 36 11 4 46125 85176) 35 43 = true := testOdd_split_eq (by decide) (by decide) wk_wc_88 wk_wo_83
theorem pl_eb_57 : walk 36 12 4 43 46125 85176 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_89
theorem pl_h1_56 : (Nat.ble 1000000000000000000000 46125 || (walk 36 12 4 43) 46125 85176) = true := or_right_true pl_eb_57
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_93_pl : PLift (testOdd (walkStepPred 36 11 4 1891125 3494244) 15 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_93 : testOdd (walkStepPred 36 11 4 1891125 3494244) 15 43 = true := wk_wo_93_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_94_pl : PLift (testOdd (walkStepPred 36 11 4 1891125 3494244) 13 73 = true) := ⟨by decide +kernel⟩
theorem wk_wo_94 : testOdd (walkStepPred 36 11 4 1891125 3494244) 13 73 = true := wk_wo_94_pl.down
theorem wk_wc_95 : testOdd (walkStepPred 36 11 4 1891125 3494244) 28 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_93 wk_wo_94
theorem pl_eb_92 : walk 36 12 4 43 1891125 3494244 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_95
theorem pl_h1_91 : (Nat.ble 1000000000000000000000 1891125 || (walk 36 12 4 43) 1891125 3494244) = true := or_right_true pl_eb_92
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_96_pl : PLift (powLoop 41 1000000000000000000000 (walk 36 12 4 43) 28 1891125 3494244 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_96 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 28 1891125 3494244 2028 = true := pl_h2_96_pl.down
theorem pl_h2_90 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 46125 85176 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_91 pl_h2_96
theorem p2_eb_55 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_56 pl_h2_90
theorem p2_h1_54 : (Nat.ble 24390243902439024391 1125 || scanWalkO_p41_36 1125 2028) = true := or_right_true p2_eb_55
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_102_pl : PLift (testOdd (walkStepPred 36 11 4 1153125 2132676) 17 43 = true) := ⟨by decide +kernel⟩
theorem wk_wo_102 : testOdd (walkStepPred 36 11 4 1153125 2132676) 17 43 = true := wk_wo_102_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_103_pl : PLift (testOdd (walkStepPred 36 11 4 1153125 2132676) 11 77 = true) := ⟨by decide +kernel⟩
theorem wk_wo_103 : testOdd (walkStepPred 36 11 4 1153125 2132676) 11 77 = true := wk_wo_103_pl.down
theorem wk_wc_104 : testOdd (walkStepPred 36 11 4 1153125 2132676) 28 43 = true := testOdd_split_eq (by decide) (by decide) wk_wo_102 wk_wo_103
theorem pl_eb_101 : walk 36 12 4 43 1153125 2132676 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_104
theorem pl_h1_100 : (Nat.ble 1000000000000000000000 1153125 || (walk 36 12 4 43) 1153125 2132676) = true := or_right_true pl_eb_101
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_105_pl : PLift (powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 1153125 2132676 50778 = true) := ⟨by decide +kernel⟩
theorem pl_h2_105 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 29 1153125 2132676 50778 = true := pl_h2_105_pl.down
theorem p2_eb_99 : powLoop 41 1000000000000000000000 (walk 36 12 4 43) 30 28125 50778 50778 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_100 pl_h2_105
theorem p2_h1_98 : (Nat.ble 24390243902439024391 28125 || scanWalkO_p41_36 28125 50778) = true := or_right_true p2_eb_99
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_106_pl : PLift (powLoop2 5 24390243902439024391 scanWalkO_p41_36 13 703125 1269528 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_106 : powLoop2 5 24390243902439024391 scanWalkO_p41_36 13 703125 1269528 13 = true := p2_h2_106_pl.down
theorem p2_h2_97 : powLoop2 5 24390243902439024391 scanWalkO_p41_36 14 28125 50778 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_98 p2_h2_106
theorem cert_walkO_p41_36 : powLoop2 5 24390243902439024391 scanWalkO_p41_36 15 1125 2028 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_54 p2_h2_97
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_107_pl : PLift ((Nat.ble 95000000000 225 || scanBoot_p43 225 403) = true) := ⟨by decide +kernel⟩
theorem pl_h1_107 : (Nat.ble 95000000000 225 || scanBoot_p43 225 403) = true := pl_h1_107_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_109_pl : PLift ((Nat.ble 95000000000 1125 || scanBoot_p43 1125 2028) = true) := ⟨by decide +kernel⟩
theorem pl_h1_109 : (Nat.ble 95000000000 1125 || scanBoot_p43 1125 2028) = true := pl_h1_109_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_110_pl : PLift (powLoop 5 95000000000 scanBoot_p43 12 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_110 : powLoop 5 95000000000 scanBoot_p43 12 1125 2028 13 = true := pl_h2_110_pl.down
theorem pl_h2_108 : powLoop 5 95000000000 scanBoot_p43 13 225 403 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_109 pl_h2_110
theorem cert_boot_p43 : powLoop 5 95000000000 scanBoot_p43 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_107 pl_h2_108
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_111_pl : PLift ((Nat.ble 23255813953488372094 225 || scanWalkE_p43_2 225 403) = true) := ⟨by decide +kernel⟩
theorem p2_h1_111 : (Nat.ble 23255813953488372094 225 || scanWalkE_p43_2 225 403) = true := p2_h1_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_112_pl : PLift (powLoop2 5 23255813953488372094 scanWalkE_p43_2 14 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_112 : powLoop2 5 23255813953488372094 scanWalkE_p43_2 14 5625 10153 13 = true := p2_h2_112_pl.down
theorem cert_walkE_p43_2 : powLoop2 5 23255813953488372094 scanWalkE_p43_2 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_111 p2_h2_112
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_113_pl : PLift ((Nat.ble 23255813953488372094 225 || scanWalkE_p43_22 225 403) = true) := ⟨by decide +kernel⟩
theorem p2_h1_113 : (Nat.ble 23255813953488372094 225 || scanWalkE_p43_22 225 403) = true := p2_h1_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_114_pl : PLift (powLoop2 5 23255813953488372094 scanWalkE_p43_22 14 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_114 : powLoop2 5 23255813953488372094 scanWalkE_p43_22 14 5625 10153 13 = true := p2_h2_114_pl.down
theorem cert_walkE_p43_22 : powLoop2 5 23255813953488372094 scanWalkE_p43_22 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_113 p2_h2_114
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_119_pl : PLift (testOdd (walkStepPred 36 11 4 9675 17732) 1 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_119 : testOdd (walkStepPred 36 11 4 9675 17732) 1 45 = true := wk_wo_119_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_124_pl : PLift (testOdd (walkStepPred 36 10 3 454725 851136) 26 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_124 : testOdd (walkStepPred 36 10 3 454725 851136) 26 49 = true := wk_wo_124_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_125_pl : PLift (testOdd (walkStepPred 36 10 3 454725 851136) 6 101 = true) := ⟨by decide +kernel⟩
theorem wk_wo_125 : testOdd (walkStepPred 36 10 3 454725 851136) 6 101 = true := wk_wo_125_pl.down
theorem wk_wc_126 : testOdd (walkStepPred 36 10 3 454725 851136) 32 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_124 wk_wo_125
theorem wk_ew_123 : walk 36 11 3 (47+2) 454725 851136 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_126
theorem wk_wh1_122 : (Nat.ble ((10^21-1)/47+1) 454725 || (walk 36 11 3 (47+2)) 454725 851136) = true := or_right_true wk_ew_123
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_127_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 454725 851136 17732 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_127 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 454725 851136 17732 = true := wk_wh2_127_pl.down
theorem wk_wp47_121 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 30 9675 17732 17732 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_122 wk_wh2_127
theorem wk_wo_120 : testOdd (walkStepPred 36 11 4 9675 17732) 1 47 = true := testOdd_one (or_right_true wk_wp47_121)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_128_pl : PLift (testOdd (walkStepPred 36 11 4 9675 17732) 6 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_128 : testOdd (walkStepPred 36 11 4 9675 17732) 6 49 = true := wk_wo_128_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_129_pl : PLift (testOdd (walkStepPred 36 11 4 9675 17732) 18 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_129 : testOdd (walkStepPred 36 11 4 9675 17732) 18 61 = true := wk_wo_129_pl.down
theorem wk_wc_130 : testOdd (walkStepPred 36 11 4 9675 17732) 2 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_119 wk_wo_120
theorem wk_wc_131 : testOdd (walkStepPred 36 11 4 9675 17732) 8 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_130 wk_wo_128
theorem wk_wc_132 : testOdd (walkStepPred 36 11 4 9675 17732) 26 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_131 wk_wo_129
theorem pl_eb_118 : walk 36 12 4 45 9675 17732 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_132
theorem pl_h1_117 : (Nat.ble 1000000000000000000000 9675 || (walk 36 12 4 45) 9675 17732) = true := or_right_true pl_eb_118
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_133_pl : PLift (powLoop 43 1000000000000000000000 (walk 36 12 4 45) 29 9675 17732 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_133 : powLoop 43 1000000000000000000000 (walk 36 12 4 45) 29 9675 17732 403 = true := pl_h2_133_pl.down
theorem p2_eb_116 : powLoop 43 1000000000000000000000 (walk 36 12 4 45) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_117 pl_h2_133
theorem p2_h1_115 : (Nat.ble 23255813953488372094 225 || scanWalkE_p43_36 225 403) = true := or_right_true p2_eb_116
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_137_pl : PLift ((Nat.ble 1000000000000000000000 241875 || (walk 36 12 4 45) 241875 446732) = true) := ⟨by decide +kernel⟩
theorem pl_h1_137 : (Nat.ble 1000000000000000000000 241875 || (walk 36 12 4 45) 241875 446732) = true := pl_h1_137_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_138_pl : PLift (powLoop 43 1000000000000000000000 (walk 36 12 4 45) 29 241875 446732 10153 = true) := ⟨by decide +kernel⟩
theorem pl_h2_138 : powLoop 43 1000000000000000000000 (walk 36 12 4 45) 29 241875 446732 10153 = true := pl_h2_138_pl.down
theorem p2_eb_136 : powLoop 43 1000000000000000000000 (walk 36 12 4 45) 30 5625 10153 10153 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_137 pl_h2_138
theorem p2_h1_135 : (Nat.ble 23255813953488372094 5625 || scanWalkE_p43_36 5625 10153) = true := or_right_true p2_eb_136
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_139_pl : PLift (powLoop2 5 23255813953488372094 scanWalkE_p43_36 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_139 : powLoop2 5 23255813953488372094 scanWalkE_p43_36 13 140625 253903 13 = true := p2_h2_139_pl.down
theorem p2_h2_134 : powLoop2 5 23255813953488372094 scanWalkE_p43_36 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_135 p2_h2_139
theorem cert_walkE_p43_36 : powLoop2 5 23255813953488372094 scanWalkE_p43_36 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_115 p2_h2_134
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_144_pl : PLift (testOdd (walkStepPred 36 11 4 48375 89232) 1 45 = true) := ⟨by decide +kernel⟩
theorem wk_wo_144 : testOdd (walkStepPred 36 11 4 48375 89232) 1 45 = true := wk_wo_144_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_149_pl : PLift (testOdd (walkStepPred 36 10 3 2273625 4283136) 11 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_149 : testOdd (walkStepPred 36 10 3 2273625 4283136) 11 49 = true := wk_wo_149_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_150_pl : PLift (testOdd (walkStepPred 36 10 3 2273625 4283136) 28 71 = true) := ⟨by decide +kernel⟩
theorem wk_wo_150 : testOdd (walkStepPred 36 10 3 2273625 4283136) 28 71 = true := wk_wo_150_pl.down
theorem wk_wc_151 : testOdd (walkStepPred 36 10 3 2273625 4283136) 39 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_149 wk_wo_150
theorem wk_ew_148 : walk 36 11 3 (47+2) 2273625 4283136 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_151
theorem wk_wh1_147 : (Nat.ble ((10^21-1)/47+1) 2273625 || (walk 36 11 3 (47+2)) 2273625 4283136) = true := or_right_true wk_ew_148
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_152_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 2273625 4283136 89232 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_152 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 29 2273625 4283136 89232 = true := wk_wh2_152_pl.down
theorem wk_wp47_146 : powLoop 47 ((10^21-1)/47+1) (walk 36 11 3 (47+2)) 30 48375 89232 89232 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_147 wk_wh2_152
theorem wk_wo_145 : testOdd (walkStepPred 36 11 4 48375 89232) 1 47 = true := testOdd_one (or_right_true wk_wp47_146)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_153_pl : PLift (testOdd (walkStepPred 36 11 4 48375 89232) 2 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_153 : testOdd (walkStepPred 36 11 4 48375 89232) 2 49 = true := wk_wo_153_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_156_pl : PLift ((Nat.ble ((10^21-1)/53+1) 2563875 || (walk 36 11 3 (53+2)) 2563875 4818528) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_156 : (Nat.ble ((10^21-1)/53+1) 2563875 || (walk 36 11 3 (53+2)) 2563875 4818528) = true := wk_wh1_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_157_pl : PLift (powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2563875 4818528 89232 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_157 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2563875 4818528 89232 = true := wk_wh2_157_pl.down
theorem wk_wp53_155 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 30 48375 89232 89232 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_156 wk_wh2_157
theorem wk_wo_154 : testOdd (walkStepPred 36 11 4 48375 89232) 1 53 = true := testOdd_one (or_right_true wk_wp53_155)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_158_pl : PLift (testOdd (walkStepPred 36 11 4 48375 89232) 6 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_158 : testOdd (walkStepPred 36 11 4 48375 89232) 6 55 = true := wk_wo_158_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_159_pl : PLift (testOdd (walkStepPred 36 11 4 48375 89232) 19 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_159 : testOdd (walkStepPred 36 11 4 48375 89232) 19 67 = true := wk_wo_159_pl.down
theorem wk_wc_160 : testOdd (walkStepPred 36 11 4 48375 89232) 2 45 = true := testOdd_split_eq (by decide) (by decide) wk_wo_144 wk_wo_145
theorem wk_wc_161 : testOdd (walkStepPred 36 11 4 48375 89232) 4 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_160 wk_wo_153
theorem wk_wc_162 : testOdd (walkStepPred 36 11 4 48375 89232) 5 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_161 wk_wo_154
theorem wk_wc_163 : testOdd (walkStepPred 36 11 4 48375 89232) 11 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_162 wk_wo_158
theorem wk_wc_164 : testOdd (walkStepPred 36 11 4 48375 89232) 30 45 = true := testOdd_split_eq (by decide) (by decide) wk_wc_163 wk_wo_159
theorem pl_eb_143 : walk 36 12 4 45 48375 89232 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_164
theorem pl_h1_142 : (Nat.ble 1000000000000000000000 48375 || (walk 36 12 4 45) 48375 89232) = true := or_right_true pl_eb_143
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_165_pl : PLift (powLoop 43 1000000000000000000000 (walk 36 12 4 45) 29 48375 89232 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_165 : powLoop 43 1000000000000000000000 (walk 36 12 4 45) 29 48375 89232 2028 = true := pl_h2_165_pl.down
theorem p2_eb_141 : powLoop 43 1000000000000000000000 (walk 36 12 4 45) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_142 pl_h2_165
theorem p2_h1_140 : (Nat.ble 23255813953488372094 1125 || scanWalkO_p43_36 1125 2028) = true := or_right_true p2_eb_141
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_167_pl : PLift ((Nat.ble 23255813953488372094 28125 || scanWalkO_p43_36 28125 50778) = true) := ⟨by decide +kernel⟩
theorem p2_h1_167 : (Nat.ble 23255813953488372094 28125 || scanWalkO_p43_36 28125 50778) = true := p2_h1_167_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_168_pl : PLift (powLoop2 5 23255813953488372094 scanWalkO_p43_36 13 703125 1269528 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_168 : powLoop2 5 23255813953488372094 scanWalkO_p43_36 13 703125 1269528 13 = true := p2_h2_168_pl.down
theorem p2_h2_166 : powLoop2 5 23255813953488372094 scanWalkO_p43_36 14 28125 50778 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_167 p2_h2_168
theorem cert_walkO_p43_36 : powLoop2 5 23255813953488372094 scanWalkO_p43_36 15 1125 2028 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_140 p2_h2_166
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_169_pl : PLift ((Nat.ble 95000000000 225 || scanBoot_p47 225 403) = true) := ⟨by decide +kernel⟩
theorem pl_h1_169 : (Nat.ble 95000000000 225 || scanBoot_p47 225 403) = true := pl_h1_169_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_170_pl : PLift (powLoop 5 95000000000 scanBoot_p47 13 225 403 13 = true) := ⟨by decide +kernel⟩
theorem pl_h2_170 : powLoop 5 95000000000 scanBoot_p47 13 225 403 13 = true := pl_h2_170_pl.down
theorem cert_boot_p47 : powLoop 5 95000000000 scanBoot_p47 14 45 78 13 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_169 pl_h2_170
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p47_2_pl : PLift (powLoop2 5 21276595744680851064 scanWalkE_p47_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p47_2 : powLoop2 5 21276595744680851064 scanWalkE_p47_2 15 225 403 13 = true := cert_walkE_p47_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p47_22_pl : PLift (powLoop2 5 21276595744680851064 scanWalkE_p47_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p47_22 : powLoop2 5 21276595744680851064 scanWalkE_p47_22 15 225 403 13 = true := cert_walkE_p47_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_175_pl : PLift (testOdd (walkStepPred 36 11 4 10575 19344) 6 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_175 : testOdd (walkStepPred 36 11 4 10575 19344) 6 49 = true := wk_wo_175_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_176_pl : PLift (testOdd (walkStepPred 36 11 4 10575 19344) 18 61 = true) := ⟨by decide +kernel⟩
theorem wk_wo_176 : testOdd (walkStepPred 36 11 4 10575 19344) 18 61 = true := wk_wo_176_pl.down
theorem wk_wc_177 : testOdd (walkStepPred 36 11 4 10575 19344) 24 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_175 wk_wo_176
theorem pl_eb_174 : walk 36 12 4 49 10575 19344 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_177
theorem pl_h1_173 : (Nat.ble 1000000000000000000000 10575 || (walk 36 12 4 49) 10575 19344) = true := or_right_true pl_eb_174
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_178_pl : PLift (powLoop 47 1000000000000000000000 (walk 36 12 4 49) 29 10575 19344 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_178 : powLoop 47 1000000000000000000000 (walk 36 12 4 49) 29 10575 19344 403 = true := pl_h2_178_pl.down
theorem p2_eb_172 : powLoop 47 1000000000000000000000 (walk 36 12 4 49) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_173 pl_h2_178
theorem p2_h1_171 : (Nat.ble 21276595744680851064 225 || scanWalkE_p47_36 225 403) = true := or_right_true p2_eb_172
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h1_180_pl : PLift ((Nat.ble 21276595744680851064 5625 || scanWalkE_p47_36 5625 10153) = true) := ⟨by decide +kernel⟩
theorem p2_h1_180 : (Nat.ble 21276595744680851064 5625 || scanWalkE_p47_36 5625 10153) = true := p2_h1_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_181_pl : PLift (powLoop2 5 21276595744680851064 scanWalkE_p47_36 13 140625 253903 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_181 : powLoop2 5 21276595744680851064 scanWalkE_p47_36 13 140625 253903 13 = true := p2_h2_181_pl.down
theorem p2_h2_179 : powLoop2 5 21276595744680851064 scanWalkE_p47_36 14 5625 10153 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_180 p2_h2_181
theorem cert_walkE_p47_36 : powLoop2 5 21276595744680851064 scanWalkE_p47_36 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_171 p2_h2_179
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_186_pl : PLift (testOdd (walkStepPred 36 11 4 52875 97344) 2 49 = true) := ⟨by decide +kernel⟩
theorem wk_wo_186 : testOdd (walkStepPred 36 11 4 52875 97344) 2 49 = true := wk_wo_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh1_189_pl : PLift ((Nat.ble ((10^21-1)/53+1) 2802375 || (walk 36 11 3 (53+2)) 2802375 5256576) = true) := ⟨by decide +kernel⟩
theorem wk_wh1_189 : (Nat.ble ((10^21-1)/53+1) 2802375 || (walk 36 11 3 (53+2)) 2802375 5256576) = true := wk_wh1_189_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wh2_190_pl : PLift (powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2802375 5256576 97344 = true) := ⟨by decide +kernel⟩
theorem wk_wh2_190 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 29 2802375 5256576 97344 = true := wk_wh2_190_pl.down
theorem wk_wp53_188 : powLoop 53 ((10^21-1)/53+1) (walk 36 11 3 (53+2)) 30 52875 97344 97344 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wh1_189 wk_wh2_190
theorem wk_wo_187 : testOdd (walkStepPred 36 11 4 52875 97344) 1 53 = true := testOdd_one (or_right_true wk_wp53_188)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_191_pl : PLift (testOdd (walkStepPred 36 11 4 52875 97344) 6 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_191 : testOdd (walkStepPred 36 11 4 52875 97344) 6 55 = true := wk_wo_191_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_192_pl : PLift (testOdd (walkStepPred 36 11 4 52875 97344) 19 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_192 : testOdd (walkStepPred 36 11 4 52875 97344) 19 67 = true := wk_wo_192_pl.down
theorem wk_wc_193 : testOdd (walkStepPred 36 11 4 52875 97344) 3 49 = true := testOdd_split_eq (by decide) (by decide) wk_wo_186 wk_wo_187
theorem wk_wc_194 : testOdd (walkStepPred 36 11 4 52875 97344) 9 49 = true := testOdd_split_eq (by decide) (by decide) wk_wc_193 wk_wo_191
theorem wk_wc_195 : testOdd (walkStepPred 36 11 4 52875 97344) 28 49 = true := testOdd_split_eq (by decide) (by decide) wk_wc_194 wk_wo_192
theorem pl_eb_185 : walk 36 12 4 49 52875 97344 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_195
theorem pl_h1_184 : (Nat.ble 1000000000000000000000 52875 || (walk 36 12 4 49) 52875 97344) = true := or_right_true pl_eb_185
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_196_pl : PLift (powLoop 47 1000000000000000000000 (walk 36 12 4 49) 29 52875 97344 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_196 : powLoop 47 1000000000000000000000 (walk 36 12 4 49) 29 52875 97344 2028 = true := pl_h2_196_pl.down
theorem p2_eb_183 : powLoop 47 1000000000000000000000 (walk 36 12 4 49) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_184 pl_h2_196
theorem p2_h1_182 : (Nat.ble 21276595744680851064 1125 || scanWalkO_p47_36 1125 2028) = true := or_right_true p2_eb_183
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_197_pl : PLift (powLoop2 5 21276595744680851064 scanWalkO_p47_36 14 28125 50778 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_197 : powLoop2 5 21276595744680851064 scanWalkO_p47_36 14 28125 50778 13 = true := p2_h2_197_pl.down
theorem cert_walkO_p47_36 : powLoop2 5 21276595744680851064 scanWalkO_p47_36 15 1125 2028 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_182 p2_h2_197
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p53_pl : PLift (powLoop 5 95000000000 scanBoot_p53 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p53 : powLoop 5 95000000000 scanBoot_p53 14 45 78 13 = true := cert_boot_p53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p53_2_pl : PLift (powLoop2 5 18867924528301886793 scanWalkE_p53_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p53_2 : powLoop2 5 18867924528301886793 scanWalkE_p53_2 15 225 403 13 = true := cert_walkE_p53_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p53_22_pl : PLift (powLoop2 5 18867924528301886793 scanWalkE_p53_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p53_22 : powLoop2 5 18867924528301886793 scanWalkE_p53_22 15 225 403 13 = true := cert_walkE_p53_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h1_200_pl : PLift ((Nat.ble 1000000000000000000000 11925 || (walk 36 12 4 55) 11925 21762) = true) := ⟨by decide +kernel⟩
theorem pl_h1_200 : (Nat.ble 1000000000000000000000 11925 || (walk 36 12 4 55) 11925 21762) = true := pl_h1_200_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_201_pl : PLift (powLoop 53 1000000000000000000000 (walk 36 12 4 55) 29 11925 21762 403 = true) := ⟨by decide +kernel⟩
theorem pl_h2_201 : powLoop 53 1000000000000000000000 (walk 36 12 4 55) 29 11925 21762 403 = true := pl_h2_201_pl.down
theorem p2_eb_199 : powLoop 53 1000000000000000000000 (walk 36 12 4 55) 30 225 403 403 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_200 pl_h2_201
theorem p2_h1_198 : (Nat.ble 18867924528301886793 225 || scanWalkE_p53_36 225 403) = true := or_right_true p2_eb_199
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_202_pl : PLift (powLoop2 5 18867924528301886793 scanWalkE_p53_36 14 5625 10153 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_202 : powLoop2 5 18867924528301886793 scanWalkE_p53_36 14 5625 10153 13 = true := p2_h2_202_pl.down
theorem cert_walkE_p53_36 : powLoop2 5 18867924528301886793 scanWalkE_p53_36 15 225 403 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_198 p2_h2_202
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_207_pl : PLift (testOdd (walkStepPred 36 11 4 59625 109512) 6 55 = true) := ⟨by decide +kernel⟩
theorem wk_wo_207 : testOdd (walkStepPred 36 11 4 59625 109512) 6 55 = true := wk_wo_207_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wk_wo_208_pl : PLift (testOdd (walkStepPred 36 11 4 59625 109512) 19 67 = true) := ⟨by decide +kernel⟩
theorem wk_wo_208 : testOdd (walkStepPred 36 11 4 59625 109512) 19 67 = true := wk_wo_208_pl.down
theorem wk_wc_209 : testOdd (walkStepPred 36 11 4 59625 109512) 25 55 = true := testOdd_split_eq (by decide) (by decide) wk_wo_207 wk_wo_208
theorem pl_eb_206 : walk 36 12 4 55 59625 109512 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wk_wc_209
theorem pl_h1_205 : (Nat.ble 1000000000000000000000 59625 || (walk 36 12 4 55) 59625 109512) = true := or_right_true pl_eb_206
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_210_pl : PLift (powLoop 53 1000000000000000000000 (walk 36 12 4 55) 29 59625 109512 2028 = true) := ⟨by decide +kernel⟩
theorem pl_h2_210 : powLoop 53 1000000000000000000000 (walk 36 12 4 55) 29 59625 109512 2028 = true := pl_h2_210_pl.down
theorem p2_eb_204 : powLoop 53 1000000000000000000000 (walk 36 12 4 55) 30 1125 2028 2028 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_205 pl_h2_210
theorem p2_h1_203 : (Nat.ble 18867924528301886793 1125 || scanWalkO_p53_36 1125 2028) = true := or_right_true p2_eb_204
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def p2_h2_211_pl : PLift (powLoop2 5 18867924528301886793 scanWalkO_p53_36 14 28125 50778 13 = true) := ⟨by decide +kernel⟩
theorem p2_h2_211 : powLoop2 5 18867924528301886793 scanWalkO_p53_36 14 28125 50778 13 = true := p2_h2_211_pl.down
theorem cert_walkO_p53_36 : powLoop2 5 18867924528301886793 scanWalkO_p53_36 15 1125 2028 13 = true := powLoop2_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) p2_h1_203 p2_h2_211
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p59_pl : PLift (powLoop 5 95000000000 scanBoot_p59 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p59 : powLoop 5 95000000000 scanBoot_p59 14 45 78 13 = true := cert_boot_p59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p59_2_pl : PLift (powLoop2 5 16949152542372881356 scanWalkE_p59_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p59_2 : powLoop2 5 16949152542372881356 scanWalkE_p59_2 15 225 403 13 = true := cert_walkE_p59_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p59_22_pl : PLift (powLoop2 5 16949152542372881356 scanWalkE_p59_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p59_22 : powLoop2 5 16949152542372881356 scanWalkE_p59_22 15 225 403 13 = true := cert_walkE_p59_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p59_36_pl : PLift (powLoop2 5 16949152542372881356 scanWalkE_p59_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p59_36 : powLoop2 5 16949152542372881356 scanWalkE_p59_36 15 225 403 13 = true := cert_walkE_p59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p59_56_pl : PLift (powLoop2 5 16949152542372881356 scanWalkE_p59_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p59_56 : powLoop2 5 16949152542372881356 scanWalkE_p59_56 15 225 403 13 = true := cert_walkE_p59_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p59_36_pl : PLift (powLoop2 5 16949152542372881356 scanWalkO_p59_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p59_36 : powLoop2 5 16949152542372881356 scanWalkO_p59_36 15 1125 2028 13 = true := cert_walkO_p59_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p61_pl : PLift (powLoop 5 95000000000 scanBoot_p61 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p61 : powLoop 5 95000000000 scanBoot_p61 14 45 78 13 = true := cert_boot_p61_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p61_2_pl : PLift (powLoop2 5 16393442622950819673 scanWalkE_p61_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p61_2 : powLoop2 5 16393442622950819673 scanWalkE_p61_2 15 225 403 13 = true := cert_walkE_p61_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p61_22_pl : PLift (powLoop2 5 16393442622950819673 scanWalkE_p61_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p61_22 : powLoop2 5 16393442622950819673 scanWalkE_p61_22 15 225 403 13 = true := cert_walkE_p61_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p61_36_pl : PLift (powLoop2 5 16393442622950819673 scanWalkE_p61_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p61_36 : powLoop2 5 16393442622950819673 scanWalkE_p61_36 15 225 403 13 = true := cert_walkE_p61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p61_56_pl : PLift (powLoop2 5 16393442622950819673 scanWalkE_p61_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p61_56 : powLoop2 5 16393442622950819673 scanWalkE_p61_56 15 225 403 13 = true := cert_walkE_p61_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p61_36_pl : PLift (powLoop2 5 16393442622950819673 scanWalkO_p61_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p61_36 : powLoop2 5 16393442622950819673 scanWalkO_p61_36 15 1125 2028 13 = true := cert_walkO_p61_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p67_pl : PLift (powLoop 5 95000000000 scanBoot_p67 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p67 : powLoop 5 95000000000 scanBoot_p67 14 45 78 13 = true := cert_boot_p67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p67_2_pl : PLift (powLoop2 5 14925373134328358209 scanWalkE_p67_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p67_2 : powLoop2 5 14925373134328358209 scanWalkE_p67_2 15 225 403 13 = true := cert_walkE_p67_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p67_22_pl : PLift (powLoop2 5 14925373134328358209 scanWalkE_p67_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p67_22 : powLoop2 5 14925373134328358209 scanWalkE_p67_22 15 225 403 13 = true := cert_walkE_p67_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p67_36_pl : PLift (powLoop2 5 14925373134328358209 scanWalkE_p67_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p67_36 : powLoop2 5 14925373134328358209 scanWalkE_p67_36 15 225 403 13 = true := cert_walkE_p67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p67_56_pl : PLift (powLoop2 5 14925373134328358209 scanWalkE_p67_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p67_56 : powLoop2 5 14925373134328358209 scanWalkE_p67_56 15 225 403 13 = true := cert_walkE_p67_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p67_198_pl : PLift (powLoop2 5 14925373134328358209 scanWalkE_p67_198 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p67_198 : powLoop2 5 14925373134328358209 scanWalkE_p67_198 15 225 403 13 = true := cert_walkE_p67_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p67_36_pl : PLift (powLoop2 5 14925373134328358209 scanWalkO_p67_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p67_36 : powLoop2 5 14925373134328358209 scanWalkO_p67_36 15 1125 2028 13 = true := cert_walkO_p67_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p67_198_pl : PLift (powLoop2 5 14925373134328358209 scanWalkO_p67_198 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p67_198 : powLoop2 5 14925373134328358209 scanWalkO_p67_198 15 1125 2028 13 = true := cert_walkO_p67_198_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p71_pl : PLift (powLoop 5 95000000000 scanBoot_p71 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p71 : powLoop 5 95000000000 scanBoot_p71 14 45 78 13 = true := cert_boot_p71_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p71_2_pl : PLift (powLoop2 5 14084507042253521127 scanWalkE_p71_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p71_2 : powLoop2 5 14084507042253521127 scanWalkE_p71_2 15 225 403 13 = true := cert_walkE_p71_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p71_22_pl : PLift (powLoop2 5 14084507042253521127 scanWalkE_p71_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p71_22 : powLoop2 5 14084507042253521127 scanWalkE_p71_22 15 225 403 13 = true := cert_walkE_p71_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p71_36_pl : PLift (powLoop2 5 14084507042253521127 scanWalkE_p71_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p71_36 : powLoop2 5 14084507042253521127 scanWalkE_p71_36 15 225 403 13 = true := cert_walkE_p71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p71_56_pl : PLift (powLoop2 5 14084507042253521127 scanWalkE_p71_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p71_56 : powLoop2 5 14084507042253521127 scanWalkE_p71_56 15 225 403 13 = true := cert_walkE_p71_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p71_182_pl : PLift (powLoop2 5 14084507042253521127 scanWalkE_p71_182 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p71_182 : powLoop2 5 14084507042253521127 scanWalkE_p71_182 15 225 403 13 = true := cert_walkE_p71_182_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p71_202_pl : PLift (powLoop2 5 14084507042253521127 scanWalkE_p71_202 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p71_202 : powLoop2 5 14084507042253521127 scanWalkE_p71_202 15 225 403 13 = true := cert_walkE_p71_202_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p71_36_pl : PLift (powLoop2 5 14084507042253521127 scanWalkO_p71_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p71_36 : powLoop2 5 14084507042253521127 scanWalkO_p71_36 15 1125 2028 13 = true := cert_walkO_p71_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p73_pl : PLift (powLoop 5 95000000000 scanBoot_p73 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p73 : powLoop 5 95000000000 scanBoot_p73 14 45 78 13 = true := cert_boot_p73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p73_2_pl : PLift (powLoop2 5 13698630136986301370 scanWalkE_p73_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p73_2 : powLoop2 5 13698630136986301370 scanWalkE_p73_2 15 225 403 13 = true := cert_walkE_p73_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p73_22_pl : PLift (powLoop2 5 13698630136986301370 scanWalkE_p73_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p73_22 : powLoop2 5 13698630136986301370 scanWalkE_p73_22 15 225 403 13 = true := cert_walkE_p73_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p73_36_pl : PLift (powLoop2 5 13698630136986301370 scanWalkE_p73_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p73_36 : powLoop2 5 13698630136986301370 scanWalkE_p73_36 15 225 403 13 = true := cert_walkE_p73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p73_56_pl : PLift (powLoop2 5 13698630136986301370 scanWalkE_p73_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p73_56 : powLoop2 5 13698630136986301370 scanWalkE_p73_56 15 225 403 13 = true := cert_walkE_p73_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p73_184_pl : PLift (powLoop2 5 13698630136986301370 scanWalkE_p73_184 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p73_184 : powLoop2 5 13698630136986301370 scanWalkE_p73_184 15 225 403 13 = true := cert_walkE_p73_184_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p73_204_pl : PLift (powLoop2 5 13698630136986301370 scanWalkE_p73_204 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p73_204 : powLoop2 5 13698630136986301370 scanWalkE_p73_204 15 225 403 13 = true := cert_walkE_p73_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p73_36_pl : PLift (powLoop2 5 13698630136986301370 scanWalkO_p73_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p73_36 : powLoop2 5 13698630136986301370 scanWalkO_p73_36 15 1125 2028 13 = true := cert_walkO_p73_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p73_204_pl : PLift (powLoop2 5 13698630136986301370 scanWalkO_p73_204 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p73_204 : powLoop2 5 13698630136986301370 scanWalkO_p73_204 15 1125 2028 13 = true := cert_walkO_p73_204_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p79_pl : PLift (powLoop 5 95000000000 scanBoot_p79 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p79 : powLoop 5 95000000000 scanBoot_p79 14 45 78 13 = true := cert_boot_p79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p79_2_pl : PLift (powLoop2 5 12658227848101265823 scanWalkE_p79_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p79_2 : powLoop2 5 12658227848101265823 scanWalkE_p79_2 15 225 403 13 = true := cert_walkE_p79_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p79_22_pl : PLift (powLoop2 5 12658227848101265823 scanWalkE_p79_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p79_22 : powLoop2 5 12658227848101265823 scanWalkE_p79_22 15 225 403 13 = true := cert_walkE_p79_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p79_36_pl : PLift (powLoop2 5 12658227848101265823 scanWalkE_p79_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p79_36 : powLoop2 5 12658227848101265823 scanWalkE_p79_36 15 225 403 13 = true := cert_walkE_p79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p79_56_pl : PLift (powLoop2 5 12658227848101265823 scanWalkE_p79_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p79_56 : powLoop2 5 12658227848101265823 scanWalkE_p79_56 15 225 403 13 = true := cert_walkE_p79_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p79_190_pl : PLift (powLoop2 5 12658227848101265823 scanWalkE_p79_190 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p79_190 : powLoop2 5 12658227848101265823 scanWalkE_p79_190 15 225 403 13 = true := cert_walkE_p79_190_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p79_210_pl : PLift (powLoop2 5 12658227848101265823 scanWalkE_p79_210 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p79_210 : powLoop2 5 12658227848101265823 scanWalkE_p79_210 15 225 403 13 = true := cert_walkE_p79_210_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p79_36_pl : PLift (powLoop2 5 12658227848101265823 scanWalkO_p79_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p79_36 : powLoop2 5 12658227848101265823 scanWalkO_p79_36 15 1125 2028 13 = true := cert_walkO_p79_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p79_210_pl : PLift (powLoop2 5 12658227848101265823 scanWalkO_p79_210 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p79_210 : powLoop2 5 12658227848101265823 scanWalkO_p79_210 15 1125 2028 13 = true := cert_walkO_p79_210_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p83_pl : PLift (powLoop 5 95000000000 scanBoot_p83 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p83 : powLoop 5 95000000000 scanBoot_p83 14 45 78 13 = true := cert_boot_p83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p83_2_pl : PLift (powLoop2 5 12048192771084337350 scanWalkE_p83_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p83_2 : powLoop2 5 12048192771084337350 scanWalkE_p83_2 15 225 403 13 = true := cert_walkE_p83_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p83_22_pl : PLift (powLoop2 5 12048192771084337350 scanWalkE_p83_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p83_22 : powLoop2 5 12048192771084337350 scanWalkE_p83_22 15 225 403 13 = true := cert_walkE_p83_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p83_36_pl : PLift (powLoop2 5 12048192771084337350 scanWalkE_p83_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p83_36 : powLoop2 5 12048192771084337350 scanWalkE_p83_36 15 225 403 13 = true := cert_walkE_p83_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p83_56_pl : PLift (powLoop2 5 12048192771084337350 scanWalkE_p83_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p83_56 : powLoop2 5 12048192771084337350 scanWalkE_p83_56 15 225 403 13 = true := cert_walkE_p83_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p83_194_pl : PLift (powLoop2 5 12048192771084337350 scanWalkE_p83_194 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p83_194 : powLoop2 5 12048192771084337350 scanWalkE_p83_194 15 225 403 13 = true := cert_walkE_p83_194_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p83_214_pl : PLift (powLoop2 5 12048192771084337350 scanWalkE_p83_214 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p83_214 : powLoop2 5 12048192771084337350 scanWalkE_p83_214 15 225 403 13 = true := cert_walkE_p83_214_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p83_36_pl : PLift (powLoop2 5 12048192771084337350 scanWalkO_p83_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p83_36 : powLoop2 5 12048192771084337350 scanWalkO_p83_36 15 1125 2028 13 = true := cert_walkO_p83_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p89_pl : PLift (powLoop 5 95000000000 scanBoot_p89 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p89 : powLoop 5 95000000000 scanBoot_p89 14 45 78 13 = true := cert_boot_p89_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_2_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_2 : powLoop2 5 11235955056179775281 scanWalkE_p89_2 15 225 403 13 = true := cert_walkE_p89_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_22_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_22 : powLoop2 5 11235955056179775281 scanWalkE_p89_22 15 225 403 13 = true := cert_walkE_p89_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_36_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_36 : powLoop2 5 11235955056179775281 scanWalkE_p89_36 15 225 403 13 = true := cert_walkE_p89_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_56_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_56 : powLoop2 5 11235955056179775281 scanWalkE_p89_56 15 225 403 13 = true := cert_walkE_p89_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_156_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_156 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_156 : powLoop2 5 11235955056179775281 scanWalkE_p89_156 15 225 403 13 = true := cert_walkE_p89_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_200_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_200 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_200 : powLoop2 5 11235955056179775281 scanWalkE_p89_200 15 225 403 13 = true := cert_walkE_p89_200_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p89_220_pl : PLift (powLoop2 5 11235955056179775281 scanWalkE_p89_220 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p89_220 : powLoop2 5 11235955056179775281 scanWalkE_p89_220 15 225 403 13 = true := cert_walkE_p89_220_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p89_36_pl : PLift (powLoop2 5 11235955056179775281 scanWalkO_p89_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p89_36 : powLoop2 5 11235955056179775281 scanWalkO_p89_36 15 1125 2028 13 = true := cert_walkO_p89_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p89_156_pl : PLift (powLoop2 5 11235955056179775281 scanWalkO_p89_156 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p89_156 : powLoop2 5 11235955056179775281 scanWalkO_p89_156 15 1125 2028 13 = true := cert_walkO_p89_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_p97_pl : PLift (powLoop 5 95000000000 scanBoot_p97 14 45 78 13 = true) := ⟨by decide +kernel⟩
theorem cert_boot_p97 : powLoop 5 95000000000 scanBoot_p97 14 45 78 13 = true := cert_boot_p97_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p97_2_pl : PLift (powLoop2 5 10309278350515463918 scanWalkE_p97_2 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p97_2 : powLoop2 5 10309278350515463918 scanWalkE_p97_2 15 225 403 13 = true := cert_walkE_p97_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p97_22_pl : PLift (powLoop2 5 10309278350515463918 scanWalkE_p97_22 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p97_22 : powLoop2 5 10309278350515463918 scanWalkE_p97_22 15 225 403 13 = true := cert_walkE_p97_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p97_36_pl : PLift (powLoop2 5 10309278350515463918 scanWalkE_p97_36 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p97_36 : powLoop2 5 10309278350515463918 scanWalkE_p97_36 15 225 403 13 = true := cert_walkE_p97_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p97_56_pl : PLift (powLoop2 5 10309278350515463918 scanWalkE_p97_56 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p97_56 : powLoop2 5 10309278350515463918 scanWalkE_p97_56 15 225 403 13 = true := cert_walkE_p97_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkE_p97_208_pl : PLift (powLoop2 5 10309278350515463918 scanWalkE_p97_208 15 225 403 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkE_p97_208 : powLoop2 5 10309278350515463918 scanWalkE_p97_208 15 225 403 13 = true := cert_walkE_p97_208_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walkO_p97_36_pl : PLift (powLoop2 5 10309278350515463918 scanWalkO_p97_36 15 1125 2028 13 = true) := ⟨by decide +kernel⟩
theorem cert_walkO_p97_36 : powLoop2 5 10309278350515463918 scanWalkO_p97_36 15 1125 2028 13 = true := cert_walkO_p97_36_pl.down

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

theorem solve_H234_prime_split {p v5 e : ℕ} {ys : Coordinates} {gaps : List ℕ}
    {g v_lo r_len minM mult capB capWOut mr k1 n1 last1 k2 n2 last2 : ℕ} {L1 D1 L2 D2 : List ℕ}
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
    (hseed1 : seedCheck32 gaps (225 * p) g k1 n1 last1 L1 D1 [5])
    (hseed2 : seedCheck32 gaps (225 * p * p) g k2 n2 last2 L2 D2 [5, p])
    (hnr : noRun gaps r_len = true)
    (hvlo : g < v_lo * (p + 2))
    (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (hminM_le : minM ≤ capB)
    (hsafe5_1 : 3 * ((g + 9) * 5) ≤ 2 * (225 * p))
    (hsafe5_2 : 3 * ((g + 9) * 5) ≤ 2 * (225 * p * p))
    (hsafep_2 : 3 * ((g + 9) * p) ≤ 2 * (225 * p * p))
    (hboot : powLoop 5 capB (fun m s => powers p capB m s (bootGen minM mult capB 8 (p + 2))) 14 45 78 13 = true)
    (hwalkE : ∀ z ∈ gaps, 2 ∣ z →
      powLoop2 5 capWOut (fun m s => powers p 1000000000000000000000 m s (walk z 12 mr (p + 2))) 15 225 403 13 = true)
    (hwalkO : ∀ z ∈ gaps, 2 ∣ z → 3 ∣ z →
      powLoop2 5 capWOut (fun m s => powers p 1000000000000000000000 m s (walk z 12 mr (p + 2))) 15 1125 2028 13 = true) :
    ∃ T ⊆ (9 * 5^v5 * p^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum p e * divisorSum ys - 2 * (9 * 5^v5 * p^e * number ys) := by
  have hp_pos : 0 < p := hp.pos
  have hgb : ∀ z ∈ gaps, z ≤ g := (seed_to_cov hseed1).1
  have hsc0 : Scaled32 gaps (9 * 5^v5 * p^e) := by
    by_cases he1 : e = 1
    · subst he1
      obtain ⟨_, hcov, hle, hbk⟩ := seed_to_cov hseed1
      have hbase : Scaled32 gaps (225 * p) := ⟨n1, hle, hcov⟩
      have s5 := lift_powers32 (dvd_refl _) (by positivity) hbase Nat.prime_five
        (small_reserve_gen hgb Nat.prime_five (hbk 5 (by simp)) hsafe5_1) (v5 - 2)
      have e5 : 5^v5 = 25 * 5^(v5 - 2) := by rw [show (25 : ℕ) = 5^2 by decide, ← pow_add, show 2 + (v5 - 2) = v5 by omega]
      rw [e5, pow_one]; convert s5 using 1; ring
    · have he2 : 2 ≤ e := by omega
      obtain ⟨_, hcov, hle, hbk⟩ := seed_to_cov hseed2
      have hbase : Scaled32 gaps (225 * p * p) := ⟨n2, hle, hcov⟩
      have s5 := lift_powers32 (dvd_refl _) (by positivity) hbase Nat.prime_five
        (small_reserve_gen hgb Nat.prime_five (hbk 5 (by simp)) hsafe5_2) (v5 - 2)
      have sp := lift_powers32 (dvd_mul_right (225 * p * p) (5^(v5 - 2))) (by positivity) s5 hp
        (small_reserve_gen hgb hp (hbk p (by simp)) hsafep_2) (e - 2)
      have e5 : 5^v5 = 25 * 5^(v5 - 2) := by rw [show (25 : ℕ) = 5^2 by decide, ← pow_add, show 2 + (v5 - 2) = v5 by omega]
      have ep' : p^e = p * p * p^(e - 2) := by rw [← pow_two, ← pow_add, show 2 + (e - 2) = e by omega]
      rw [e5, ep']; convert sp using 1; ring
  have hg_lt : g < 13 * 31 * (p + 1) := by
    have : 3 * (g + 9) ≤ 450 * p := Nat.le_of_mul_le_mul_right (by linarith [hsafep_2]) hp.pos
    omega
  exact solve_H234_common hp hp17 hv5 he fit rep hne hmin lu hnlt hab hprim h4E h2E h3E_odd
    hminM hcap hcap_le hfuel hcapW hcapB5 hgb hg_lt hsc0 hnr hvlo hmult hminM_le hboot hwalkE hwalkO


private theorem prime_p41 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (41 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 41^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 41^e * number ys) < 13 * powerSum 5 v5 * powerSum 41 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 41^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 41 e * divisorSum ys - 2 * (9 * 5^v5 * 41^e * number ys)) ≤ 9 * 5^v5 * 41^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 41 e * divisorSum ys - 2 * (9 * 5^v5 * 41^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 41 e * divisorSum ys - 2 * (9 * 5^v5 * 41^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 41^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 41 e * divisorSum ys - 2 * (9 * 5^v5 * 41^e * number ys) :=
  solve_H234_prime (p := 41) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p41)
    (g := 36) (v_lo := 1) (r_len := 1) (minM := 9225) (mult := 9) (capB := 95000000000)
    (capWOut := 24390243902439024391) (mr := 4) (k := 182) (n_cov := 7664) (last := 75) (L := [1, 3, 5, 9, 15, 25, 41, 45, 75]) (D := [123, 205, 225, 369, 615, 1025, 1845, 3075])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p41_pl.down norun_p41_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p41 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 := by
        simp only [gaps_p41, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p41_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p41_22
      · subst hz_ok_1; exact cert_walkE_p41_36) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p41, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p41_36)

private theorem prime_p43 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (43 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 43^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 43^e * number ys) < 13 * powerSum 5 v5 * powerSum 43 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 43^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 43 e * divisorSum ys - 2 * (9 * 5^v5 * 43^e * number ys)) ≤ 9 * 5^v5 * 43^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 43 e * divisorSum ys - 2 * (9 * 5^v5 * 43^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 43 e * divisorSum ys - 2 * (9 * 5^v5 * 43^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 43^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 43 e * divisorSum ys - 2 * (9 * 5^v5 * 43^e * number ys) :=
  solve_H234_prime (p := 43) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p43)
    (g := 36) (v_lo := 1) (r_len := 1) (minM := 9675) (mult := 9) (capB := 95000000000)
    (capWOut := 23255813953488372094) (mr := 4) (k := 184) (n_cov := 8020) (last := 75) (L := [1, 3, 5, 9, 15, 25, 43, 45, 75]) (D := [129, 215, 225, 387, 645, 1075, 1935, 3225])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p43_pl.down norun_p43_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p43 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 := by
        simp only [gaps_p43, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p43_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p43_22
      · subst hz_ok_1; exact cert_walkE_p43_36) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p43, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p43_36)

private theorem prime_p47 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (47 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 47^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 47^e * number ys) < 13 * powerSum 5 v5 * powerSum 47 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 47^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 47 e * divisorSum ys - 2 * (9 * 5^v5 * 47^e * number ys)) ≤ 9 * 5^v5 * 47^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 47 e * divisorSum ys - 2 * (9 * 5^v5 * 47^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 47 e * divisorSum ys - 2 * (9 * 5^v5 * 47^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 47^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 47 e * divisorSum ys - 2 * (9 * 5^v5 * 47^e * number ys) :=
  solve_H234_prime (p := 47) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p47)
    (g := 36) (v_lo := 1) (r_len := 1) (minM := 10575) (mult := 9) (capB := 95000000000)
    (capWOut := 21276595744680851064) (mr := 4) (k := 113) (n_cov := 8732) (last := 47) (L := [1, 3, 5, 9, 15, 25, 45, 47]) (D := [75, 141, 225, 235, 423, 705, 1175, 2115, 3525])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p47_pl.down norun_p47_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p47 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 := by
        simp only [gaps_p47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p47_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p47_22
      · subst hz_ok_1; exact cert_walkE_p47_36) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p47, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p47_36)

private theorem prime_p53 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (53 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 53^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 53^e * number ys) < 13 * powerSum 5 v5 * powerSum 53 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 53^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 53 e * divisorSum ys - 2 * (9 * 5^v5 * 53^e * number ys)) ≤ 9 * 5^v5 * 53^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 53 e * divisorSum ys - 2 * (9 * 5^v5 * 53^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 53 e * divisorSum ys - 2 * (9 * 5^v5 * 53^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 53^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 53 e * divisorSum ys - 2 * (9 * 5^v5 * 53^e * number ys) :=
  solve_H234_prime_split (p := 53) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p53)
    (g := 195) (v_lo := 4) (r_len := 1) (minM := 11925) (mult := 9) (capB := 95000000000)
    (capWOut := 18867924528301886793) (mr := 4)
    (k1 := 684) (n1 := 9641) (last1 := 265) (L1 := [1, 3, 5, 9, 15, 25, 45, 53, 75, 159, 225, 265]) (D1 := [477, 795, 1325, 2385, 3975])
    (k2 := 684) (n2 := 521568) (last2 := 265) (L2 := [1, 3, 5, 9, 15, 25, 45, 53, 75, 159, 225, 265]) (D2 := [477, 795, 1325, 2385, 2809, 3975, 8427, 11925, 14045, 25281, 42135, 70225, 126405, 210675])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p53_1_pl.down seed_p53_2_pl.down norun_p53_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p53 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 := by
        simp only [gaps_p53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p53_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p53_22
      · subst hz_ok_1; exact cert_walkE_p53_36) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p53, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p53_36)

private theorem prime_p59 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (59 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 59^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 59^e * number ys) < 13 * powerSum 5 v5 * powerSum 59 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 59^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 59 e * divisorSum ys - 2 * (9 * 5^v5 * 59^e * number ys)) ≤ 9 * 5^v5 * 59^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 59 e * divisorSum ys - 2 * (9 * 5^v5 * 59^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 59 e * divisorSum ys - 2 * (9 * 5^v5 * 59^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 59^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 59 e * divisorSum ys - 2 * (9 * 5^v5 * 59^e * number ys) :=
  solve_H234_prime (p := 59) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p59)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 13275) (mult := 9) (capB := 95000000000)
    (capWOut := 16949152542372881356) (mr := 4) (k := 357) (n_cov := 10848) (last := 177) (L := [1, 3, 5, 9, 15, 25, 45, 59, 75, 177]) (D := [225, 295, 531, 885, 1475, 2655, 4425])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p59_pl.down norun_p59_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p59 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 := by
        simp only [gaps_p59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p59_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p59_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p59_36
      · subst hz_ok_2; exact cert_walkE_p59_56) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p59, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p59_36)

private theorem prime_p61 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (61 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 61^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 61^e * number ys) < 13 * powerSum 5 v5 * powerSum 61 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 61^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 61 e * divisorSum ys - 2 * (9 * 5^v5 * 61^e * number ys)) ≤ 9 * 5^v5 * 61^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 61 e * divisorSum ys - 2 * (9 * 5^v5 * 61^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 61 e * divisorSum ys - 2 * (9 * 5^v5 * 61^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 61^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 61 e * divisorSum ys - 2 * (9 * 5^v5 * 61^e * number ys) :=
  solve_H234_prime (p := 61) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p61)
    (g := 56) (v_lo := 1) (r_len := 1) (minM := 13725) (mult := 9) (capB := 95000000000)
    (capWOut := 16393442622950819673) (mr := 4) (k := 365) (n_cov := 11204) (last := 183) (L := [1, 3, 5, 9, 15, 25, 45, 61, 75, 183]) (D := [225, 305, 549, 915, 1525, 2745, 4575])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p61_pl.down norun_p61_pl.down (by decide) (by decide) (by norm_num) (by decide) (by decide)
    cert_boot_p61 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 := by
        simp only [gaps_p61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p61_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p61_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p61_36
      · subst hz_ok_2; exact cert_walkE_p61_56) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p61, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p61_36)

private theorem prime_p67 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (67 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 67^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 67^e * number ys) < 13 * powerSum 5 v5 * powerSum 67 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 67^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 67 e * divisorSum ys - 2 * (9 * 5^v5 * 67^e * number ys)) ≤ 9 * 5^v5 * 67^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 67 e * divisorSum ys - 2 * (9 * 5^v5 * 67^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 67 e * divisorSum ys - 2 * (9 * 5^v5 * 67^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 67^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 67 e * divisorSum ys - 2 * (9 * 5^v5 * 67^e * number ys) :=
  solve_H234_prime_split (p := 67) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p67)
    (g := 223) (v_lo := 4) (r_len := 1) (minM := 15075) (mult := 9) (capB := 95000000000)
    (capWOut := 14925373134328358209) (mr := 4)
    (k1 := 1385) (n1 := 12105) (last1 := 603) (L1 := [1, 3, 5, 9, 15, 25, 45, 67, 75, 201, 225, 335, 603]) (D1 := [1005, 1675, 3015, 5025])
    (k2 := 1385) (n2 := 826222) (last2 := 603) (L2 := [1, 3, 5, 9, 15, 25, 45, 67, 75, 201, 225, 335, 603]) (D2 := [1005, 1675, 3015, 4489, 5025, 13467, 15075, 22445, 40401, 67335, 112225, 202005, 336675])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p67_1_pl.down seed_p67_2_pl.down norun_p67_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p67 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 198 := by
        simp only [gaps_p67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p67_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p67_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p67_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p67_56
      · subst hz_ok_3; exact cert_walkE_p67_198) (fun z hz h2 h3 => by
      have hz_ok : z = 36 ∨ z = 198 := by
        simp only [gaps_p67, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkO_p67_36
      · subst hz_ok_0; exact cert_walkO_p67_198)

private theorem prime_p71 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (71 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 71^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 71^e * number ys) < 13 * powerSum 5 v5 * powerSum 71 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 71^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 71 e * divisorSum ys - 2 * (9 * 5^v5 * 71^e * number ys)) ≤ 9 * 5^v5 * 71^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 71 e * divisorSum ys - 2 * (9 * 5^v5 * 71^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 71 e * divisorSum ys - 2 * (9 * 5^v5 * 71^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 71^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 71 e * divisorSum ys - 2 * (9 * 5^v5 * 71^e * number ys) :=
  solve_H234_prime_split (p := 71) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p71)
    (g := 202) (v_lo := 3) (r_len := 1) (minM := 15975) (mult := 9) (capB := 95000000000)
    (capWOut := 14084507042253521127) (mr := 4)
    (k1 := 1478) (n1 := 12838) (last1 := 639) (L1 := [1, 3, 5, 9, 15, 25, 45, 71, 75, 213, 225, 355, 639]) (D1 := [1065, 1775, 3195, 5325])
    (k2 := 1478) (n2 := 926111) (last2 := 639) (L2 := [1, 3, 5, 9, 15, 25, 45, 71, 75, 213, 225, 355, 639]) (D2 := [1065, 1775, 3195, 5041, 5325, 15123, 15975, 25205, 45369, 75615, 126025, 226845, 378075])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p71_1_pl.down seed_p71_2_pl.down norun_p71_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p71 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 182 ∨ z = 202 := by
        simp only [gaps_p71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p71_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p71_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p71_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p71_56
      rcases hz_ok_3 with rfl | hz_ok_4
      · exact cert_walkE_p71_182
      · subst hz_ok_4; exact cert_walkE_p71_202) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p71, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p71_36)

private theorem prime_p73 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (73 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 73^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 73^e * number ys) < 13 * powerSum 5 v5 * powerSum 73 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 73^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 73 e * divisorSum ys - 2 * (9 * 5^v5 * 73^e * number ys)) ≤ 9 * 5^v5 * 73^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 73 e * divisorSum ys - 2 * (9 * 5^v5 * 73^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 73 e * divisorSum ys - 2 * (9 * 5^v5 * 73^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 73^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 73 e * divisorSum ys - 2 * (9 * 5^v5 * 73^e * number ys) :=
  solve_H234_prime_split (p := 73) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p73)
    (g := 215) (v_lo := 3) (r_len := 1) (minM := 16425) (mult := 9) (capB := 95000000000)
    (capWOut := 13698630136986301370) (mr := 4)
    (k1 := 1501) (n1 := 13181) (last1 := 657) (L1 := [1, 3, 5, 9, 15, 25, 45, 73, 75, 219, 225, 365, 657]) (D1 := [1095, 1825, 3285, 5475])
    (k2 := 1501) (n2 := 978168) (last2 := 657) (L2 := [1, 3, 5, 9, 15, 25, 45, 73, 75, 219, 225, 365, 657]) (D2 := [1095, 1825, 3285, 5329, 5475, 15987, 16425, 26645, 47961, 79935, 133225, 239805, 399675])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p73_1_pl.down seed_p73_2_pl.down norun_p73_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p73 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 184 ∨ z = 204 := by
        simp only [gaps_p73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p73_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p73_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p73_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p73_56
      rcases hz_ok_3 with rfl | hz_ok_4
      · exact cert_walkE_p73_184
      · subst hz_ok_4; exact cert_walkE_p73_204) (fun z hz h2 h3 => by
      have hz_ok : z = 36 ∨ z = 204 := by
        simp only [gaps_p73, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkO_p73_36
      · subst hz_ok_0; exact cert_walkO_p73_204)

private theorem prime_p79 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (79 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 79^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 79^e * number ys) < 13 * powerSum 5 v5 * powerSum 79 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 79^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 79 e * divisorSum ys - 2 * (9 * 5^v5 * 79^e * number ys)) ≤ 9 * 5^v5 * 79^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 79 e * divisorSum ys - 2 * (9 * 5^v5 * 79^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 79 e * divisorSum ys - 2 * (9 * 5^v5 * 79^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 79^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 79 e * divisorSum ys - 2 * (9 * 5^v5 * 79^e * number ys) :=
  solve_H234_prime_split (p := 79) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p79)
    (g := 221) (v_lo := 3) (r_len := 1) (minM := 17775) (mult := 9) (capB := 95000000000)
    (capWOut := 12658227848101265823) (mr := 4)
    (k1 := 1603) (n1 := 14243) (last1 := 711) (L1 := [1, 3, 5, 9, 15, 25, 45, 75, 79, 225, 237, 395, 711]) (D1 := [1185, 1975, 3555, 5925])
    (k2 := 1603) (n2 := 1142916) (last2 := 711) (L2 := [1, 3, 5, 9, 15, 25, 45, 75, 79, 225, 237, 395, 711]) (D2 := [1185, 1975, 3555, 5925, 6241, 17775, 18723, 31205, 56169, 93615, 156025, 280845, 468075])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p79_1_pl.down seed_p79_2_pl.down norun_p79_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p79 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 190 ∨ z = 210 := by
        simp only [gaps_p79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p79_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p79_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p79_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p79_56
      rcases hz_ok_3 with rfl | hz_ok_4
      · exact cert_walkE_p79_190
      · subst hz_ok_4; exact cert_walkE_p79_210) (fun z hz h2 h3 => by
      have hz_ok : z = 36 ∨ z = 210 := by
        simp only [gaps_p79, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkO_p79_36
      · subst hz_ok_0; exact cert_walkO_p79_210)

private theorem prime_p83 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (83 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 83^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 83^e * number ys) < 13 * powerSum 5 v5 * powerSum 83 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 83^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 83 e * divisorSum ys - 2 * (9 * 5^v5 * 83^e * number ys)) ≤ 9 * 5^v5 * 83^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 83 e * divisorSum ys - 2 * (9 * 5^v5 * 83^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 83 e * divisorSum ys - 2 * (9 * 5^v5 * 83^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 83^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 83 e * divisorSum ys - 2 * (9 * 5^v5 * 83^e * number ys) :=
  solve_H234_prime_split (p := 83) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p83)
    (g := 214) (v_lo := 3) (r_len := 1) (minM := 18675) (mult := 9) (capB := 95000000000)
    (capWOut := 12048192771084337350) (mr := 4)
    (k1 := 1682) (n1 := 14962) (last1 := 747) (L1 := [1, 3, 5, 9, 15, 25, 45, 75, 83, 225, 249, 415, 747]) (D1 := [1245, 2075, 3735, 6225])
    (k2 := 1682) (n2 := 1259879) (last2 := 747) (L2 := [1, 3, 5, 9, 15, 25, 45, 75, 83, 225, 249, 415, 747]) (D2 := [1245, 2075, 3735, 6225, 6889, 18675, 20667, 34445, 62001, 103335, 172225, 310005, 516675])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p83_1_pl.down seed_p83_2_pl.down norun_p83_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p83 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 194 ∨ z = 214 := by
        simp only [gaps_p83, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p83_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p83_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p83_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p83_56
      rcases hz_ok_3 with rfl | hz_ok_4
      · exact cert_walkE_p83_194
      · subst hz_ok_4; exact cert_walkE_p83_214) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p83, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p83_36)

private theorem prime_p89 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (89 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 89^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 89^e * number ys) < 13 * powerSum 5 v5 * powerSum 89 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 89^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 89 e * divisorSum ys - 2 * (9 * 5^v5 * 89^e * number ys)) ≤ 9 * 5^v5 * 89^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 89 e * divisorSum ys - 2 * (9 * 5^v5 * 89^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 89 e * divisorSum ys - 2 * (9 * 5^v5 * 89^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 89^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 89 e * divisorSum ys - 2 * (9 * 5^v5 * 89^e * number ys) :=
  solve_H234_prime_split (p := 89) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p89)
    (g := 220) (v_lo := 3) (r_len := 1) (minM := 20025) (mult := 9) (capB := 95000000000)
    (capWOut := 11235955056179775281) (mr := 4)
    (k1 := 1784) (n1 := 16024) (last1 := 801) (L1 := [1, 3, 5, 9, 15, 25, 45, 75, 89, 225, 267, 445, 801]) (D1 := [1335, 2225, 4005, 6675])
    (k2 := 1784) (n2 := 1445987) (last2 := 801) (L2 := [1, 3, 5, 9, 15, 25, 45, 75, 89, 225, 267, 445, 801]) (D2 := [1335, 2225, 4005, 6675, 7921, 20025, 23763, 39605, 71289, 118815, 198025, 356445, 594075])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p89_1_pl.down seed_p89_2_pl.down norun_p89_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p89 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 156 ∨ z = 200 ∨ z = 220 := by
        simp only [gaps_p89, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p89_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p89_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p89_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p89_56
      rcases hz_ok_3 with rfl | hz_ok_4
      · exact cert_walkE_p89_156
      rcases hz_ok_4 with rfl | hz_ok_5
      · exact cert_walkE_p89_200
      · subst hz_ok_5; exact cert_walkE_p89_220) (fun z hz h2 h3 => by
      have hz_ok : z = 36 ∨ z = 156 := by
        simp only [gaps_p89, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkO_p89_36
      · subst hz_ok_0; exact cert_walkO_p89_156)

private theorem prime_p97 (v5 e : ℕ) (ys : Coordinates)
    (hv5 : 2 ≤ v5) (he : 1 ≤ e) (fit : TailFits (97 + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 4 ≤ ys.length) (lu : ys.length ≤ 12)
    (hnlt : 9 * 5^v5 * 97^e * number ys < 10^21)
    (hab : 2 * (9 * 5^v5 * 97^e * number ys) < 13 * powerSum 5 v5 * powerSum 97 e * divisorSum ys)
    (hprim : ∀ d ∈ (9 * 5^v5 * 97^e * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (13 * powerSum 5 v5 * powerSum 97 e * divisorSum ys - 2 * (9 * 5^v5 * 97^e * number ys)) ≤ 9 * 5^v5 * 97^e * number ys)
    (h2E : 2 ∣ (13 * powerSum 5 v5 * powerSum 97 e * divisorSum ys - 2 * (9 * 5^v5 * 97^e * number ys)))
    (h3E_odd : Odd v5 → 3 ∣ (13 * powerSum 5 v5 * powerSum 97 e * divisorSum ys - 2 * (9 * 5^v5 * 97^e * number ys))) :
    ∃ T ⊆ (9 * 5^v5 * 97^e * number ys).properDivisors,
      ∑ d ∈ T, d = 13 * powerSum 5 v5 * powerSum 97 e * divisorSum ys - 2 * (9 * 5^v5 * 97^e * number ys) :=
  solve_H234_prime_split (p := 97) (v5 := v5) (e := e) (ys := ys) (gaps := gaps_p97)
    (g := 281) (v_lo := 3) (r_len := 1) (minM := 21825) (mult := 9) (capB := 95000000000)
    (capWOut := 10309278350515463918) (mr := 4)
    (k1 := 1867) (n1 := 17387) (last1 := 873) (L1 := [1, 3, 5, 9, 15, 25, 45, 75, 97, 225, 291, 485, 873]) (D1 := [1455, 2425, 4365, 7275])
    (k2 := 1867) (n2 := 1714014) (last2 := 873) (L2 := [1, 3, 5, 9, 15, 25, 45, 75, 97, 225, 291, 485, 873]) (D2 := [1455, 2425, 4365, 7275, 9409, 21825, 28227, 47045, 84681, 141135, 235225, 423405, 705675])
    (by decide) (by decide) hv5 he fit rep hne hmin lu
    hnlt hab hprim h4E h2E h3E_odd rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_p97_1_pl.down seed_p97_2_pl.down norun_p97_pl.down (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)
    cert_boot_p97 (fun z hz h2 => by
      have hz_ok : z = 2 ∨ z = 22 ∨ z = 36 ∨ z = 56 ∨ z = 208 := by
        simp only [gaps_p97, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; omega
      rcases hz_ok with rfl | hz_ok_0
      · exact cert_walkE_p97_2
      rcases hz_ok_0 with rfl | hz_ok_1
      · exact cert_walkE_p97_22
      rcases hz_ok_1 with rfl | hz_ok_2
      · exact cert_walkE_p97_36
      rcases hz_ok_2 with rfl | hz_ok_3
      · exact cert_walkE_p97_56
      · subst hz_ok_3; exact cert_walkE_p97_208) (fun z hz h2 h3 => by
      have hz_ok : z = 36 := by
        simp only [gaps_p97, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩; omega
      subst hz_ok; exact cert_walkO_p97_36)

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b)
    (hb5 : 2 ≤ b.factorization 5) (hn17b : ¬ 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b) (hn29b : ¬ 29 ∣ b) (hn31b : ¬ 31 ∣ b) (hn37b : ¬ 37 ∣ b)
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
  have hp_ge41 : 41 ≤ p := by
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
    have : p ≠ 29 := fun h => hn29b (h ▸ hpb)
    have : p ≠ 31 := fun h => hn31b (h ▸ hpb)
    have : p ≠ 37 := fun h => hn37b (h ▸ hpb)
    have hchk : ∀ x < 41, 17 ≤ x → x.Prime → x ∈ ([17, 19, 23, 29, 31, 37] : List ℕ) := by decide +kernel
    by_contra! hlt
    have hm := hchk p hlt hp_ge17 hp_pr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h <;> omega
  have hp_lt99 : p < 99 := by
    have hps_lt := powerSum_mul_pred_lt (by decide : 2 ≤ 5) v5
    have hdf : 13 * powerSum 5 v5 < 2 * (9 * 5^v5) := by
      have : 13 * (powerSum 5 v5 * 4) < 13 * (5 * 5^v5) := Nat.mul_lt_mul_of_pos_left hps_lt (by decide)
      omega
    have hsu := (single_upper tail1 (by rwa [← ne, ← sig]) hdf rfl).1
    have hdiv_le : 13 * powerSum 5 v5 / (2 * (9 * 5^v5) - 13 * powerSum 5 v5) ≤ 9 := by
      have hdp : 0 < 2 * (9 * 5^v5) - 13 * powerSum 5 v5 := by omega
      have : 13 * (powerSum 5 v5 * 4) < 13 * (5 * 5^v5) := Nat.mul_lt_mul_of_pos_left hps_lt (by decide)
      have hlt10 : 13 * powerSum 5 v5 < 10 * (2 * (9 * 5^v5) - 13 * powerSum 5 v5) := by omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdp).mpr hlt10)
    by_cases hv5_2eq : v5 = 2
    · subst hv5_2eq
      have hpow_lim : 225 * p ^ (xs2.length + 1) < 10^21 := by
        have h1 : 225 * p ^ (xs2.length + 1) ≤ 9 * 5^2 * number ((p, e) :: xs2) := by
          rw [show (9 * 5^2 : ℕ) = 225 by decide]; exact Nat.mul_le_mul_left 225 (power_min tail1)
        exact h1.trans_lt (by rwa [← ne])
      have hsu10 : p < (xs2.length + 1) * 10 := by
        have : 13 * powerSum 5 2 / (2 * (9 * 5^2) - 13 * powerSum 5 2) + 1 + 1 = 10 := by decide
        rwa [this] at hsu
      have hcup := ceiling_bound lu1 hp_pr.pos hpow_lim hsu10
      have hc90 : ceiling 225 10 12 = 90 := by decide +kernel
      rw [hc90] at hcup; omega
    · have hv5_3 : 3 ≤ v5 := by omega
      have hpow_lim : 1125 * p ^ (xs2.length + 1) < 10^21 := by
        have h5p : 125 ≤ 5^v5 := by rw [show (125 : ℕ) = 5^3 by decide]; exact Nat.pow_le_pow_right (by decide) hv5_3
        have h1 : 1125 * p ^ (xs2.length + 1) ≤ 9 * 5^v5 * number ((p, e) :: xs2) := by
          have : 1125 ≤ 9 * 5^v5 := by linarith [Nat.mul_le_mul_left 9 h5p]
          exact Nat.mul_le_mul this (power_min tail1)
        exact h1.trans_lt (by rwa [← ne])
      have hsu11 : p < (xs2.length + 1) * 11 := hsu.trans_le (Nat.mul_le_mul_left _ (by omega))
      have hcup := ceiling_bound lu1 hp_pr.pos hpow_lim hsu11
      have hc99 : ceiling 1125 11 12 = 99 := by decide +kernel
      rwa [hc99] at hcup
  have hp_mem : p ∈ ([41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
    have hchk : ∀ x < 99, 41 ≤ x → x.Prime → x ∈ ([41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by decide +kernel
    exact hchk p hp_lt99 hp_ge41 hp_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  rw [hsig_p, hne_p]
  rcases hp_mem with rfl | hp_m_0
  · exact prime_p41 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_0 with rfl | hp_m_1
  · exact prime_p43 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_1 with rfl | hp_m_2
  · exact prime_p47 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_2 with rfl | hp_m_3
  · exact prime_p53 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_3 with rfl | hp_m_4
  · exact prime_p59 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_4 with rfl | hp_m_5
  · exact prime_p61 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_5 with rfl | hp_m_6
  · exact prime_p67 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_6 with rfl | hp_m_7
  · exact prime_p71 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_7 with rfl | hp_m_8
  · exact prime_p73 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_8 with rfl | hp_m_9
  · exact prime_p79 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_9 with rfl | hp_m_10
  · exact prime_p83 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  rcases hp_m_10 with rfl | hp_m_11
  · exact prime_p89 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p
  · subst hp_m_11; exact prime_p97 v5 e xs2 hv5_2 he_pos tail2 single2 hxs2_ne (by simpa using hmin_xs2) hlu_xs2 hnlt_p hab_p hprim_p h4E_p h2E_p h3E_odd_p

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hn17b hn19b hn23b hn29b hn31b hn37b hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 hn17b hn19b hn23b hn29b hn31b hn37b hb hq largest bound odd abundant primitive three_n hgt4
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
