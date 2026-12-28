import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4: v_3=2, 5∤, 7∣, 11∣, omega >= 11
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.NineSevenElevenSieve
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

theorem primeCoordinates_693 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 13 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 13 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 13).trans (ht3 p hp')
  have hlo7 : ∀ p ∈ t2, 7 ≤ p := by
    intro p hp'; by_cases h : p = 11; · omega
    exact (by decide : 7 ≤ 11).trans (hlo11 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo3 : ∀ p ∈ t1, 3 ≤ p := by
    intro p hp'; by_cases h : p = 7; · omega
    exact (by decide : 3 ≤ 7).trans (hlo7 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  refine ⟨t3.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp3, Finset.sort_insert (· ≤ ·) hlo3 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h7t1, Finset.sort_insert (· ≤ ·) hlo7 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h11t2, Finset.sort_insert (· ≤ ·) hlo11 (Finset.notMem_erase _ _)]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ht3 p ((Finset.mem_sort (· ≤ ·)).mp hp)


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
    testRange lo (ceiling m (a+1) 11) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, minRem, q, m, s =>
    if Nat.beq k 0 then
      Nat.ble (2*m) s ||
      (let d := 2*m - s
       Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d)))
    else
      step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    bootstrap 8 (C.p+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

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

def bootBody (C : Case) (m s : ℕ) : Bool :=
  bootstrap 8 (C.p+2) m s

def bootP (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (bootBody C)

def boot11 (C : Case) (m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (bootP C)

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (gapBody C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (gapP C z)

def bootStepPred (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))

theorem boot_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred i m s) count start = true) :
    bootstrap (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))) = true := by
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
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 11 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z (k+1) minRem m s) count start = true) :
    walk z (k + 2) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 11)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z (k+1) (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk
  change step z minRem (walk z (k+1) (minRem - 1)) q m s = true
  unfold step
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
    (len : xs.length+1≤11) (fuel : xs.length+1≤k)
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
      by_cases hk : k = 0
      · subst hk
        simp only [walk, Nat.beq_refl, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
      · simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
    | cons x xs =>
      have hk : k ≠ 0 := by simp only [List.length_cons] at fuel; omega
      simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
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

theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) : 9009 ≤ m ∧ (s+1152≤2*m ∨ 24 * ceiling m (s/(2*m-s)+1+1) 11 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 11)
    (le : m*t^e<220000000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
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
def Case.base (C : Case) := 693*C.p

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
  lower : 13 ≤ C.p
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 2*(C.p+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (13 ≤ C.p) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 2*(C.p+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p], bankOK ((L++D).take 12) C.base p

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
    (mem : p ∈ [7,11,C.p]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (size : 4*((a+3)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 3, z/p-(a+2)+i ∉ C.gaps := by
    by_cases h : z/p-(a+2) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+2-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+2-i≤a+2 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+3*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+2-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+2-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+2-i)=z/p-(a+2)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.p+2≤p) (size : 9009 ≤ B ∧ 24*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz; omega)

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

def case13 : Case := ⟨13,[2, 5, 6]⟩
def case17 : Case := ⟨17,[2, 5, 6]⟩
def case19 : Case := ⟨19,[2, 5, 6]⟩
def case23 : Case := ⟨23,[2, 5, 6]⟩
def case29 : Case := ⟨29,[2, 5, 6, 26]⟩
def case31 : Case := ⟨31,[2, 5, 6, 26]⟩
def case37 : Case := ⟨37,[2, 5, 6, 26]⟩
def case41 : Case := ⟨41,[2, 5, 6, 26]⟩
def case43 : Case := ⟨43,[2, 5, 6, 26]⟩
def case47 : Case := ⟨47,[2, 5, 6, 26]⟩
def case53 : Case := ⟨53,[2, 5, 6, 26, 59]⟩
def case59 : Case := ⟨59,[2, 5, 6, 26]⟩
def case61 : Case := ⟨61,[2, 5, 6, 26, 59]⟩
def case67 : Case := ⟨67,[2, 5, 6, 26, 59]⟩
def case71 : Case := ⟨71,[2, 5, 6, 26, 59]⟩
def case73 : Case := ⟨73,[2, 5, 6, 26, 59]⟩
def case79 : Case := ⟨79,[2, 5, 6, 26, 59]⟩
def case83 : Case := ⟨83,[2, 5, 6, 26, 59]⟩
def case89 : Case := ⟨89,[2, 5, 6, 26, 59]⟩
def casesList := [case19]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤11) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 9009 ≤ m ∧ 24*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 9009 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 24 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have hlen12 : xs.length + 1 ≤ 12 := by omega
    have h48 : m < 48 * t := by omega
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) hlen12]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 24 * t ≤ 24 * ceiling m (s/(2*m-s)+1+1) 11 := Nat.mul_le_mul_left 24 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.p+2≤b)
    (fit : TailFits b xs) (len : xs.length≤11)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower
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
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possibleP (a c : ℕ) := ∃ r ∈ List.range 12, 3 ≤ r ∧
    693*a*pMin c r < 10^21 ∧
    1080*((a-1)*pDen c r) < 1001*(a*pNum c r)

instance (a c : ℕ) : Decidable (possibleP a c) := by unfold possibleP; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p i : ℕ} {xs : Coordinates}
    (pp : p.Prime) (ip : 0 < i)
    (len : 3 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::xs))
    (cap : 693*number ((p,i)::xs) < 10^21)
    (hi : 1080*number ((p,i)::xs) < 1001*divisorSum ((p,i)::xs))
    {a c : ℕ} (ap : 1 < a) (ac : 1 < c)
    (pl : a ≤ p) (fit : TailFits c xs) : possibleP a c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 693*(p^i*number xs) < 10^21 at cap
    have h1 : a*pMin c xs.length ≤ p^i*number xs :=
      Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)
    have h2 : 693*a*pMin c xs.length = 693*(a*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 693 h1).trans_lt cap
  let ys := (p,i)::xs
  have low : (1080:ℚ)/1001 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 1001]; exact hi : 1080*number ys < divisorSum ys*1001)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<a-1) (pDen_pos ac xs.length)
  have ub : (1080:ℚ)/1001 < (↑a*↑(pNum c xs.length))/(↑(a-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (1001:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p : ℕ} (hpeq : p = 19) :
    ∃ C ∈ casesList, p = C.p := by
  exact ⟨case19, by simp [casesList], hpeq⟩

theorem powerSum_lt_lim (p a : ℕ) (hp : 1 < p) : (p - 1) * powerSum p a < p * p^a := by
  have h : (p - 1) * powerSum p a + 1 = p^(a + 1) := by
    induction a with
    | zero => simp [powerSum]; omega
    | succ a ih =>
      rw [powerSum_succ_mul, mul_add, mul_one, pow_succ]
      have : (p - 1) * (p * powerSum p a) = p * ((p - 1) * powerSum p a) := by ring
      rw [this]
      have : (p - 1) + 1 = p := by omega
      nlinarith
  rw [pow_succ'] at h
  omega

theorem cofactor_facts {b q : ℕ} (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (h7b : 7 ∣ b)
    (hn : b*q < 10^21) (ha : (b*q).Abundant) (hprim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 9 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 693 * number xs < 10^21 ∧ 1080 * number xs < 1001 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 9 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^2 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 2 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 2 = 13 by decide] at h
    linarith
  have abundant : 2 * (9 * 7^a7 * 11^a11 * number xs) <
      13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 693 * number xs < 10^21 := by
    have hle : 693 ≤ 9 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 1080 * number xs < 1001 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        13 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 13 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (7^a7 * 11^a11) * (1001 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (9 * 7^a7 * 11^a11 * number xs)) =
        (7^a7 * 11^a11) * (1080 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 13 gprod)
    rw [h3', h1] at hmul
    have hlt := hmul.trans_le (hle.trans_eq h2)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have half : 4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
    have bprop : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right b q,
      by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (by omega : 0 < b)⟩
    have bdef := hprim b bprop
    have bsig : ∑ d ∈ b.divisors, d < 2 * b := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at bdef
      omega
    have nsig : ∑ d ∈ n.divisors, d = (∑ d ∈ b.divisors, d) * (q + 1) := by
      dsimp only [n]
      rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
      ring
    have hq8 : 8 ≤ q := by
      have h7lt := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, by omega⟩)
      omega
    have hdiff : (∑ d ∈ n.divisors, d) - 2 * n ≤ 2 * b := by
      rw [nsig]; dsimp only [n]; exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    have h4 : 4 * (2 * b) ≤ b * q := by nlinarith
    exact (Nat.mul_le_mul_left 4 hdiff).trans h4
  exact ⟨nEq, mp, cap, low, sigmaEq, half⟩

theorem first_lift {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) :
    Scaled C (9*7^a7*11^a11*C.p^i) := by
  have bp : 0 < C.base := Nat.mul_pos (by decide) pp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  rw [e7, e11, ep]
  unfold Case.base at sp
  convert sp using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (lt : 9*7^a7*11^a11*C.p^i*C.p^7 < 10^21) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    bootstrap 8 (C.p+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 7 (C.p+2) m s = true := by
  have pl := hm.lower
  have qpow : 0 < C.p^7 := by positivity
  have cap : (10^21-1)/C.p^7+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) (C.p^7); omega
  have small : 9*7^a7*11^a11*C.p^i < (10^21-1)/C.p^7+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small b₁
  refine ⟨b₂, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) g₀
  have x := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (fit : TailFits (C.p+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (9*7^a7*11^a11*C.p^i*number ((t,e)::xs))) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  have pl := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.p+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=2) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    simpa only [one_mul, show (3:ℕ)^2 = 9 by decide, show powerSum 3 2 = 13 by decide] using hp
  have cap : m*C.p^7 < 10^21 := by
    have lb := fit.1
    have pc : C.p^7 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.p ≤ t) 7).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 7 ≤ xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip cap
  have init := first_lift hm pp h7 h11 ip
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 13 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have h : 9009 ≤ m := by
      dsimp only [m]
      calc 9009 = 9 * 7 * 11 * 13 := by decide
        _ ≤ 9 * 7^a7 * 11^a11 * C.p^i := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 13*7 ≤ 13*powerSum 7 a7 := Nat.mul_le_mul_left 13 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 13*7*11 ≤ 13*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (13*powerSum 7 a7*powerSum 11 a11) (sPos pp.pos i)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v, hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u, hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p t i e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(t,e)::xs)
    (fit : TailFits 13 ((p,i)::(t,e)::xs)) (hpeq : p = 19) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  obtain ⟨pl, _, pp, _, ip, tl⟩ := fit
  obtain ⟨C, mem, rfl⟩ := chooseCase hpeq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 9*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp h7 h11 ip tl rep ll lu zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3eq : b.factorization 3 = 2) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (hnd13 : ¬ 13 ∣ b) (hnd17 : ¬ 17 ∣ b) (hd19 : 19 ∣ b)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (hcard_lb : 11 ≤ (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left h3b _
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; omega
  obtain ⟨xs, coords, h13⟩ := primeCoordinates_693 odd h3n h5n h7n h11n
  have h3eq' : n.factorization 3 = 2 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq
  have h7pos : 0 < n.factorization 7 := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization np.ne').mp h7n
  have h11pos : 0 < n.factorization 11 := ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization np.ne').mp h11n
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
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change q = 7 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change q = 11 at this; omega
        · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 13 xs := tailFits_of_sorted (by decide) h13 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs
  · simp at len
  have hlen_lo : 7 ≤ ys.length + 1 := by
    have h := primeCoordinates_length n
    rw [coords] at h; simp only [List.length_cons] at h; dsimp only [n] at h; omega
  have hlen_hi : ys.length + 1 ≤ 11 := by
    by_contra! bad
    obtain ⟨_, _, cap, _, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
    have ub := pMin_le tail
    have ld : 13 ≤ ((p,i)::(t,e)::ys).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans ub
    have h693 := Nat.mul_le_mul_left 693 h
    have hbig : 10^21 ≤ 693 * pMin 13 13 := by decide +kernel
    omega
  have hp_eq : p = 19 := by
    have h19q : 19 < q := largest 19 (Nat.mem_primeFactors.mpr ⟨by decide, hd19, by omega⟩)
    have h13n : ¬ 13 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 13).dvd_mul.mp h with hb13 | hq13
      · exact hnd13 hb13
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq13; linarith
    have h17n : ¬ 17 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 17).dvd_mul.mp h with hb17 | hq17
      · exact hnd17 hb17
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq17; linarith
    have h19n : 19 ∣ n := dvd_mul_of_dvd_left hd19 q
    have h19m : (19, n.factorization 19) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h19n, odd.pos.ne'⟩, rfl⟩
    rw [coords] at h19m
    rcases List.mem_cons.mp h19m with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : p < 19 := (List.pairwise_cons.mp sorted).1 _ h
            have hge : 13 ≤ p := tail.1
            have hpm : (p, i) ∈ primeCoordinates n := by
              rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hppr : Nat.Prime p := (primeCoordinates_prime_pos hpm).1
            have hpdvd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpm).1
            have hpne13 : p ≠ 13 := fun h13 => h13n (h13 ▸ hpdvd)
            have hpne15 : p ≠ 15 := fun h15 => by subst h15; exact absurd hppr (by decide)
            have hpne17 : p ≠ 17 := fun h17 => h17n (h17 ▸ hpdvd)
            obtain ⟨k, hk⟩ := primeCoordinates_odd odd hpm
            clear h7b h11b hd19; omega
  exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq single hlen_lo hlen_hi

set_option maxHeartbeats 40000000 in
private def seed19_pl : PLift (Seeded case19) := ⟨
  start (g:=6) (k:=64) (n:=4053) (last:=21)
    (L:=[1, 3, 7, 9, 11, 19, 21]) (D:=[33, 57, 63, 77, 99, 133, 171, 209, 231, 399, 627, 693, 1197]) (by decide +kernel)⟩
theorem seed19 : Seeded case19 := seed19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_8_pl : PLift (testOdd (bootStepPred 7 13167 24960) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_8 : testOdd (bootStepPred 7 13167 24960) 1 21 = true := boot19_bodd_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_13_pl : PLift (testOdd (bootStepPred 6 302841 599040) 50 25 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_13 : testOdd (bootStepPred 6 302841 599040) 50 25 = true := boot19_bodd_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_14_pl : PLift (testOdd (bootStepPred 6 302841 599040) 57 125 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_14 : testOdd (bootStepPred 6 302841 599040) 57 125 = true := boot19_bodd_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_15_pl : PLift (testOdd (bootStepPred 6 302841 599040) 111 239 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_15 : testOdd (bootStepPred 6 302841 599040) 111 239 = true := boot19_bodd_15_pl.down

theorem boot19_bcomb_16 : testOdd (bootStepPred 6 302841 599040) 107 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_13 boot19_bodd_14

theorem boot19_bcomb_17 : testOdd (bootStepPred 6 302841 599040) 218 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_16 boot19_bodd_15

theorem boot19_bt_12 : bootstrap 7 (23+2) 302841 599040 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_17

theorem boot19_bh1_11 : (Nat.ble 220000000000 302841 || bootstrap 7 (23+2) 302841 599040) = true :=
  or_right_true boot19_bt_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bh2_18_pl : PLift (powLoop 23 220000000000 (bootstrap 7 (23+2)) 29 302841 599040 24960 = true) := ⟨by decide +kernel⟩
theorem boot19_bh2_18 : powLoop 23 220000000000 (bootstrap 7 (23+2)) 29 302841 599040 24960 = true := boot19_bh2_18_pl.down

theorem boot19_bpt23_10 : powLoop 23 220000000000 (bootstrap 7 (23+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_bh1_11 boot19_bh2_18

theorem boot19_bodd_9 : testOdd (bootStepPred 7 13167 24960) 1 23 = true :=
  testOdd_one (or_right_true boot19_bpt23_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_19_pl : PLift (testOdd (bootStepPred 7 13167 24960) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_19 : testOdd (bootStepPred 7 13167 24960) 2 25 = true := boot19_bodd_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_24_pl : PLift (testOdd (bootStepPred 6 381843 748800) 59 31 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_24 : testOdd (bootStepPred 6 381843 748800) 59 31 = true := boot19_bodd_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_25_pl : PLift (testOdd (bootStepPred 6 381843 748800) 82 149 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_25 : testOdd (bootStepPred 6 381843 748800) 82 149 = true := boot19_bodd_25_pl.down

theorem boot19_bcomb_26 : testOdd (bootStepPred 6 381843 748800) 141 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_24 boot19_bodd_25

theorem boot19_bt_23 : bootstrap 7 (29+2) 381843 748800 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_26

theorem boot19_bh1_22 : (Nat.ble 220000000000 381843 || bootstrap 7 (29+2) 381843 748800) = true :=
  or_right_true boot19_bt_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bh2_27_pl : PLift (powLoop 29 220000000000 (bootstrap 7 (29+2)) 29 381843 748800 24960 = true) := ⟨by decide +kernel⟩
theorem boot19_bh2_27 : powLoop 29 220000000000 (bootstrap 7 (29+2)) 29 381843 748800 24960 = true := boot19_bh2_27_pl.down

theorem boot19_bpt29_21 : powLoop 29 220000000000 (bootstrap 7 (29+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_bh1_22 boot19_bh2_27

theorem boot19_bodd_20 : testOdd (bootStepPred 7 13167 24960) 1 29 = true :=
  testOdd_one (or_right_true boot19_bpt29_21)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_32_pl : PLift (testOdd (bootStepPred 6 408177 798720) 59 33 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_32 : testOdd (bootStepPred 6 408177 798720) 59 33 = true := boot19_bodd_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_33_pl : PLift (testOdd (bootStepPred 6 408177 798720) 66 151 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_33 : testOdd (bootStepPred 6 408177 798720) 66 151 = true := boot19_bodd_33_pl.down

theorem boot19_bcomb_34 : testOdd (bootStepPred 6 408177 798720) 125 33 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_32 boot19_bodd_33

theorem boot19_bt_31 : bootstrap 7 (31+2) 408177 798720 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_34

theorem boot19_bh1_30 : (Nat.ble 220000000000 408177 || bootstrap 7 (31+2) 408177 798720) = true :=
  or_right_true boot19_bt_31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bh2_35_pl : PLift (powLoop 31 220000000000 (bootstrap 7 (31+2)) 29 408177 798720 24960 = true) := ⟨by decide +kernel⟩
theorem boot19_bh2_35 : powLoop 31 220000000000 (bootstrap 7 (31+2)) 29 408177 798720 24960 = true := boot19_bh2_35_pl.down

theorem boot19_bpt31_29 : powLoop 31 220000000000 (bootstrap 7 (31+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_bh1_30 boot19_bh2_35

theorem boot19_bodd_28 : testOdd (bootStepPred 7 13167 24960) 1 31 = true :=
  testOdd_one (or_right_true boot19_bpt31_29)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_36_pl : PLift (testOdd (bootStepPred 7 13167 24960) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_36 : testOdd (bootStepPred 7 13167 24960) 2 33 = true := boot19_bodd_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bh1_39_pl : PLift ((Nat.ble 220000000000 487179 || bootstrap 7 (37+2) 487179 948480) = true) := ⟨by decide +kernel⟩
theorem boot19_bh1_39 : (Nat.ble 220000000000 487179 || bootstrap 7 (37+2) 487179 948480) = true := boot19_bh1_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bh2_40_pl : PLift (powLoop 37 220000000000 (bootstrap 7 (37+2)) 29 487179 948480 24960 = true) := ⟨by decide +kernel⟩
theorem boot19_bh2_40 : powLoop 37 220000000000 (bootstrap 7 (37+2)) 29 487179 948480 24960 = true := boot19_bh2_40_pl.down

theorem boot19_bpt37_38 : powLoop 37 220000000000 (bootstrap 7 (37+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_bh1_39 boot19_bh2_40

theorem boot19_bodd_37 : testOdd (bootStepPred 7 13167 24960) 1 37 = true :=
  testOdd_one (or_right_true boot19_bpt37_38)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_41_pl : PLift (testOdd (bootStepPred 7 13167 24960) 2 39 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_41 : testOdd (bootStepPred 7 13167 24960) 2 39 = true := boot19_bodd_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_42_pl : PLift (testOdd (bootStepPred 7 13167 24960) 5 43 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_42 : testOdd (bootStepPred 7 13167 24960) 5 43 = true := boot19_bodd_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_43_pl : PLift (testOdd (bootStepPred 7 13167 24960) 15 53 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_43 : testOdd (bootStepPred 7 13167 24960) 15 53 = true := boot19_bodd_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_44_pl : PLift (testOdd (bootStepPred 7 13167 24960) 29 83 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_44 : testOdd (bootStepPred 7 13167 24960) 29 83 = true := boot19_bodd_44_pl.down

theorem boot19_bcomb_45 : testOdd (bootStepPred 7 13167 24960) 2 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_8 boot19_bodd_9

theorem boot19_bcomb_46 : testOdd (bootStepPred 7 13167 24960) 4 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_45 boot19_bodd_19

theorem boot19_bcomb_47 : testOdd (bootStepPred 7 13167 24960) 5 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_46 boot19_bodd_20

theorem boot19_bcomb_48 : testOdd (bootStepPred 7 13167 24960) 6 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_47 boot19_bodd_28

theorem boot19_bcomb_49 : testOdd (bootStepPred 7 13167 24960) 8 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_48 boot19_bodd_36

theorem boot19_bcomb_50 : testOdd (bootStepPred 7 13167 24960) 9 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_49 boot19_bodd_37

theorem boot19_bcomb_51 : testOdd (bootStepPred 7 13167 24960) 11 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_50 boot19_bodd_41

theorem boot19_bcomb_52 : testOdd (bootStepPred 7 13167 24960) 16 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_51 boot19_bodd_42

theorem boot19_bcomb_53 : testOdd (bootStepPred 7 13167 24960) 31 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_52 boot19_bodd_43

theorem boot19_bcomb_54 : testOdd (bootStepPred 7 13167 24960) 60 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_53 boot19_bodd_44

theorem boot19_b8_7 : bootstrap 8 (case19.p+2) 13167 24960 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_54

theorem boot19_BL2h1_6 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 13167 || (bootBody case19) 13167 24960) = true :=
  or_right_true boot19_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_58_pl : PLift (testOdd (bootStepPred 7 250173 475488) 5 21 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_58 : testOdd (bootStepPred 7 250173 475488) 5 21 = true := boot19_bodd_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_59_pl : PLift (testOdd (bootStepPred 7 250173 475488) 5 31 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_59 : testOdd (bootStepPred 7 250173 475488) 5 31 = true := boot19_bodd_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_60_pl : PLift (testOdd (bootStepPred 7 250173 475488) 6 41 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_60 : testOdd (bootStepPred 7 250173 475488) 6 41 = true := boot19_bodd_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_61_pl : PLift (testOdd (bootStepPred 7 250173 475488) 47 53 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_61 : testOdd (bootStepPred 7 250173 475488) 47 53 = true := boot19_bodd_61_pl.down

theorem boot19_bcomb_62 : testOdd (bootStepPred 7 250173 475488) 10 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_58 boot19_bodd_59

theorem boot19_bcomb_63 : testOdd (bootStepPred 7 250173 475488) 16 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_62 boot19_bodd_60

theorem boot19_bcomb_64 : testOdd (bootStepPred 7 250173 475488) 63 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_63 boot19_bodd_61

theorem boot19_b8_57 : bootstrap 8 (case19.p+2) 250173 475488 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_64

theorem boot19_BL2h1_56 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 250173 || (bootBody case19) 250173 475488) = true :=
  or_right_true boot19_b8_57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL2h2_65_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 28 250173 475488 1248 = true) := ⟨by decide +kernel⟩
theorem boot19_BL2h2_65 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 28 250173 475488 1248 = true := boot19_BL2h2_65_pl.down

theorem boot19_BL2h2_55 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 13167 24960 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL2h1_56 boot19_BL2h2_65

theorem boot19_BL2_5 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL2h1_6 boot19_BL2h2_55

theorem boot19_BL1h1_4 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 693 || (bootP case19) 693 1248) = true :=
  or_right_true boot19_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_71_pl : PLift (testOdd (bootStepPred 7 144837 276640) 5 21 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_71 : testOdd (bootStepPred 7 144837 276640) 5 21 = true := boot19_bodd_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_72_pl : PLift (testOdd (bootStepPred 7 144837 276640) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_72 : testOdd (bootStepPred 7 144837 276640) 3 31 = true := boot19_bodd_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_73_pl : PLift (testOdd (bootStepPred 7 144837 276640) 2 37 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_73 : testOdd (bootStepPred 7 144837 276640) 2 37 = true := boot19_bodd_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_74_pl : PLift (testOdd (bootStepPred 7 144837 276640) 1 41 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_74 : testOdd (bootStepPred 7 144837 276640) 1 41 = true := boot19_bodd_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_75_pl : PLift (testOdd (bootStepPred 7 144837 276640) 5 43 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_75 : testOdd (bootStepPred 7 144837 276640) 5 43 = true := boot19_bodd_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_76_pl : PLift (testOdd (bootStepPred 7 144837 276640) 7 53 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_76 : testOdd (bootStepPred 7 144837 276640) 7 53 = true := boot19_bodd_76_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_77_pl : PLift (testOdd (bootStepPred 7 144837 276640) 47 67 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_77 : testOdd (bootStepPred 7 144837 276640) 47 67 = true := boot19_bodd_77_pl.down

theorem boot19_bcomb_78 : testOdd (bootStepPred 7 144837 276640) 8 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_71 boot19_bodd_72

theorem boot19_bcomb_79 : testOdd (bootStepPred 7 144837 276640) 10 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_78 boot19_bodd_73

theorem boot19_bcomb_80 : testOdd (bootStepPred 7 144837 276640) 11 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_79 boot19_bodd_74

theorem boot19_bcomb_81 : testOdd (bootStepPred 7 144837 276640) 16 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_80 boot19_bodd_75

theorem boot19_bcomb_82 : testOdd (bootStepPred 7 144837 276640) 23 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_81 boot19_bodd_76

theorem boot19_bcomb_83 : testOdd (bootStepPred 7 144837 276640) 70 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_82 boot19_bodd_77

theorem boot19_b8_70 : bootstrap 8 (case19.p+2) 144837 276640 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_83

theorem boot19_BL2h1_69 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 144837 || (bootBody case19) 144837 276640) = true :=
  or_right_true boot19_b8_70

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL2h2_84_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 144837 276640 13832 = true) := ⟨by decide +kernel⟩
theorem boot19_BL2h2_84 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 144837 276640 13832 = true := boot19_BL2h2_84_pl.down

theorem boot19_BL2_68 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 30 7623 13832 13832 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL2h1_69 boot19_BL2h2_84

theorem boot19_BL1h1_67 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 7623 || (bootP case19) 7623 13832) = true :=
  or_right_true boot19_BL2_68

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL1h2_85_pl : PLift (powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 28 7623 13832 104 = true) := ⟨by decide +kernel⟩
theorem boot19_BL1h2_85 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 28 7623 13832 104 = true := boot19_BL1h2_85_pl.down

theorem boot19_BL1h2_66 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 29 693 1248 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL1h1_67 boot19_BL1h2_85

theorem boot19_BL1_3 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL1h1_4 boot19_BL1h2_66

theorem boot19_BL0h1_2 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 63 || (boot11 case19) 63 104) = true :=
  or_right_true boot19_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_93_pl : PLift (testOdd (bootStepPred 7 92169 177840) 8 21 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_93 : testOdd (bootStepPred 7 92169 177840) 8 21 = true := boot19_bodd_93_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_94_pl : PLift (testOdd (bootStepPred 7 92169 177840) 2 37 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_94 : testOdd (bootStepPred 7 92169 177840) 2 37 = true := boot19_bodd_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_95_pl : PLift (testOdd (bootStepPred 7 92169 177840) 1 41 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_95 : testOdd (bootStepPred 7 92169 177840) 1 41 = true := boot19_bodd_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_96_pl : PLift (testOdd (bootStepPred 7 92169 177840) 2 43 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_96 : testOdd (bootStepPred 7 92169 177840) 2 43 = true := boot19_bodd_96_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_97_pl : PLift (testOdd (bootStepPred 7 92169 177840) 3 47 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_97 : testOdd (bootStepPred 7 92169 177840) 3 47 = true := boot19_bodd_97_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_98_pl : PLift (testOdd (bootStepPred 7 92169 177840) 3 53 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_98 : testOdd (bootStepPred 7 92169 177840) 3 53 = true := boot19_bodd_98_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_99_pl : PLift (testOdd (bootStepPred 7 92169 177840) 1 59 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_99 : testOdd (bootStepPred 7 92169 177840) 1 59 = true := boot19_bodd_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_100_pl : PLift (testOdd (bootStepPred 7 92169 177840) 5 61 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_100 : testOdd (bootStepPred 7 92169 177840) 5 61 = true := boot19_bodd_100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_101_pl : PLift (testOdd (bootStepPred 7 92169 177840) 9 71 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_101 : testOdd (bootStepPred 7 92169 177840) 9 71 = true := boot19_bodd_101_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_bodd_102_pl : PLift (testOdd (bootStepPred 7 92169 177840) 57 89 = true) := ⟨by decide +kernel⟩
theorem boot19_bodd_102 : testOdd (bootStepPred 7 92169 177840) 57 89 = true := boot19_bodd_102_pl.down

theorem boot19_bcomb_103 : testOdd (bootStepPred 7 92169 177840) 10 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bodd_93 boot19_bodd_94

theorem boot19_bcomb_104 : testOdd (bootStepPred 7 92169 177840) 11 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_103 boot19_bodd_95

theorem boot19_bcomb_105 : testOdd (bootStepPred 7 92169 177840) 13 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_104 boot19_bodd_96

theorem boot19_bcomb_106 : testOdd (bootStepPred 7 92169 177840) 16 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_105 boot19_bodd_97

theorem boot19_bcomb_107 : testOdd (bootStepPred 7 92169 177840) 19 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_106 boot19_bodd_98

theorem boot19_bcomb_108 : testOdd (bootStepPred 7 92169 177840) 20 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_107 boot19_bodd_99

theorem boot19_bcomb_109 : testOdd (bootStepPred 7 92169 177840) 25 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_108 boot19_bodd_100

theorem boot19_bcomb_110 : testOdd (bootStepPred 7 92169 177840) 34 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_109 boot19_bodd_101

theorem boot19_bcomb_111 : testOdd (bootStepPred 7 92169 177840) 91 21 = true :=
  testOdd_split_eq (by decide) (by decide) boot19_bcomb_110 boot19_bodd_102

theorem boot19_b8_92 : bootstrap 8 (case19.p+2) 92169 177840 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot19_bcomb_111

theorem boot19_BL2h1_91 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 92169 || (bootBody case19) 92169 177840) = true :=
  or_right_true boot19_b8_92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL2h2_112_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 92169 177840 8892 = true) := ⟨by decide +kernel⟩
theorem boot19_BL2h2_112 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 92169 177840 8892 = true := boot19_BL2h2_112_pl.down

theorem boot19_BL2_90 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 30 4851 8892 8892 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL2h1_91 boot19_BL2h2_112

theorem boot19_BL1h1_89 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 4851 || (bootP case19) 4851 8892) = true :=
  or_right_true boot19_BL2_90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL1h1_114_pl : PLift ((Nat.ble ((10^21-1)/(case19.p^7)+1) 53361 || (bootP case19) 53361 98553) = true) := ⟨by decide +kernel⟩
theorem boot19_BL1h1_114 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 53361 || (bootP case19) 53361 98553) = true := boot19_BL1h1_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL1h2_115_pl : PLift (powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 28 53361 98553 741 = true) := ⟨by decide +kernel⟩
theorem boot19_BL1h2_115 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 28 53361 98553 741 = true := boot19_BL1h2_115_pl.down

theorem boot19_BL1h2_113 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 29 4851 8892 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL1h1_114 boot19_BL1h2_115

theorem boot19_BL1_88 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 30 441 741 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL1h1_89 boot19_BL1h2_113

theorem boot19_BL0h1_87 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 441 || (boot11 case19) 441 741) = true :=
  or_right_true boot19_BL1_88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL2h1_121_pl : PLift ((Nat.ble ((10^21-1)/(case19.p^7)+1) 645183 || (bootBody case19) 645183 1248000) = true) := ⟨by decide +kernel⟩
theorem boot19_BL2h1_121 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 645183 || (bootBody case19) 645183 1248000) = true := boot19_BL2h1_121_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL2h2_122_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 645183 1248000 62400 = true) := ⟨by decide +kernel⟩
theorem boot19_BL2h2_122 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 29 645183 1248000 62400 = true := boot19_BL2h2_122_pl.down

theorem boot19_BL2_120 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (bootBody case19) 30 33957 62400 62400 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL2h1_121 boot19_BL2h2_122

theorem boot19_BL1h1_119 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 33957 || (bootP case19) 33957 62400) = true :=
  or_right_true boot19_BL2_120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL1h2_123_pl : PLift (powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 29 33957 62400 5200 = true) := ⟨by decide +kernel⟩
theorem boot19_BL1h2_123 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 29 33957 62400 5200 = true := boot19_BL1h2_123_pl.down

theorem boot19_BL1_118 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (bootP case19) 30 3087 5200 5200 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL1h1_119 boot19_BL1h2_123

theorem boot19_BL0h1_117 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 3087 || (boot11 case19) 3087 5200) = true :=
  or_right_true boot19_BL1_118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot19_BL0h2_124_pl : PLift (powLoop 7 ((10^21-1)/(case19.p^7)+1) (boot11 case19) 27 3087 5200 13 = true) := ⟨by decide +kernel⟩
theorem boot19_BL0h2_124 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (boot11 case19) 27 3087 5200 13 = true := boot19_BL0h2_124_pl.down

theorem boot19_BL0h2_116 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (boot11 case19) 28 441 741 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL0h1_117 boot19_BL0h2_124

theorem boot19_BL0h2_86 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (boot11 case19) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL0h1_87 boot19_BL0h2_116

theorem boot19_btop_1 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (boot11 case19) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot19_BL0h1_2 boot19_BL0h2_86

theorem boot19 : scanBoot case19 = true := boot19_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_2_1_pl : PLift (scanGap1 case19 2 = true) := ⟨by decide +kernel⟩
theorem gap19_2_1 : scanGap1 case19 2 = true := gap19_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_2_2_pl : PLift (scanGap2 case19 2 = true) := ⟨by decide +kernel⟩
theorem gap19_2_2 : scanGap2 case19 2 = true := gap19_2_2_pl.down

theorem gap19_2 : scanGap case19 2 = true := powers_split gap19_2_1 gap19_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_5_1_pl : PLift (scanGap1 case19 5 = true) := ⟨by decide +kernel⟩
theorem gap19_5_1 : scanGap1 case19 5 = true := gap19_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_5_2_pl : PLift (scanGap2 case19 5 = true) := ⟨by decide +kernel⟩
theorem gap19_5_2 : scanGap2 case19 5 = true := gap19_5_2_pl.down

theorem gap19_5 : scanGap case19 5 = true := powers_split gap19_5_1 gap19_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_8_pl : PLift (testOdd (walkStepPred 6 10 7 13167 24960) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_8 : testOdd (walkStepPred 6 10 7 13167 24960) 4 21 = true := gap19_6_wodd_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh1_11_pl : PLift ((Nat.ble ((10^21-1)/29+1) 381843 || walk 6 10 6 (29+2) 381843 748800) = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh1_11 : (Nat.ble ((10^21-1)/29+1) 381843 || walk 6 10 6 (29+2) 381843 748800) = true := gap19_6_wh1_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_15_pl : PLift (testOdd (walkStepPred 6 9 6 11073447 21740160) 24 55 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_15 : testOdd (walkStepPred 6 9 6 11073447 21740160) 24 55 = true := gap19_6_wodd_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_16_pl : PLift (testOdd (walkStepPred 6 9 6 11073447 21740160) 86 103 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_16 : testOdd (walkStepPred 6 9 6 11073447 21740160) 86 103 = true := gap19_6_wodd_16_pl.down

theorem gap19_6_wcomb_17 : testOdd (walkStepPred 6 9 6 11073447 21740160) 110 55 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_15 gap19_6_wodd_16

theorem gap19_6_wk_14 : walk 6 10 6 (29+2) 11073447 21740160 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_17

theorem gap19_6_wh1_13 : (Nat.ble ((10^21-1)/29+1) 11073447 || walk 6 10 6 (29+2) 11073447 21740160) = true :=
  or_right_true gap19_6_wk_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_18_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 6 10 6 (29+2)) 28 11073447 21740160 24960 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_18 : powLoop 29 ((10^21-1)/29+1) (walk 6 10 6 (29+2)) 28 11073447 21740160 24960 = true := gap19_6_wh2_18_pl.down

theorem gap19_6_wh2_12 : powLoop 29 ((10^21-1)/29+1) (walk 6 10 6 (29+2)) 29 381843 748800 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_13 gap19_6_wh2_18

theorem gap19_6_wpt29_10 : powLoop 29 ((10^21-1)/29+1) (walk 6 10 6 (29+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_11 gap19_6_wh2_12

theorem gap19_6_wodd_9 : testOdd (walkStepPred 6 10 7 13167 24960) 1 29 = true :=
  testOdd_one (or_right_true gap19_6_wpt29_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_23_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 10 47 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_23 : testOdd (walkStepPred 6 9 6 408177 798720) 10 47 = true := gap19_6_wodd_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_28_pl : PLift (testOdd (walkStepPred 6 8 5 27347859 54312960) 34 143 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_28 : testOdd (walkStepPred 6 8 5 27347859 54312960) 34 143 = true := gap19_6_wodd_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_29_pl : PLift (testOdd (walkStepPred 6 8 5 27347859 54312960) 95 211 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_29 : testOdd (walkStepPred 6 8 5 27347859 54312960) 95 211 = true := gap19_6_wodd_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_30_pl : PLift (testOdd (walkStepPred 6 8 5 27347859 54312960) 86 401 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_30 : testOdd (walkStepPred 6 8 5 27347859 54312960) 86 401 = true := gap19_6_wodd_30_pl.down

theorem gap19_6_wcomb_31 : testOdd (walkStepPred 6 8 5 27347859 54312960) 129 143 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_28 gap19_6_wodd_29

theorem gap19_6_wcomb_32 : testOdd (walkStepPred 6 8 5 27347859 54312960) 215 143 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_31 gap19_6_wodd_30

theorem gap19_6_wk_27 : walk 6 9 5 (67+2) 27347859 54312960 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_32

theorem gap19_6_wh1_26 : (Nat.ble ((10^21-1)/67+1) 27347859 || walk 6 9 5 (67+2) 27347859 54312960) = true :=
  or_right_true gap19_6_wk_27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_33_pl : PLift (powLoop 67 ((10^21-1)/67+1) (walk 6 9 5 (67+2)) 29 27347859 54312960 798720 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_33 : powLoop 67 ((10^21-1)/67+1) (walk 6 9 5 (67+2)) 29 27347859 54312960 798720 = true := gap19_6_wh2_33_pl.down

theorem gap19_6_wpt67_25 : powLoop 67 ((10^21-1)/67+1) (walk 6 9 5 (67+2)) 30 408177 798720 798720 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_26 gap19_6_wh2_33

theorem gap19_6_wodd_24 : testOdd (walkStepPred 6 9 6 408177 798720) 1 67 = true :=
  testOdd_one (or_right_true gap19_6_wpt67_25)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_34_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 2 69 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_34 : testOdd (walkStepPred 6 9 6 408177 798720) 2 69 = true := gap19_6_wodd_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_39_pl : PLift (testOdd (walkStepPred 6 8 5 29796921 59105280) 39 121 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_39 : testOdd (walkStepPred 6 8 5 29796921 59105280) 39 121 = true := gap19_6_wodd_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_40_pl : PLift (testOdd (walkStepPred 6 8 5 29796921 59105280) 111 199 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_40 : testOdd (walkStepPred 6 8 5 29796921 59105280) 111 199 = true := gap19_6_wodd_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_41_pl : PLift (testOdd (walkStepPred 6 8 5 29796921 59105280) 95 421 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_41 : testOdd (walkStepPred 6 8 5 29796921 59105280) 95 421 = true := gap19_6_wodd_41_pl.down

theorem gap19_6_wcomb_42 : testOdd (walkStepPred 6 8 5 29796921 59105280) 150 121 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_39 gap19_6_wodd_40

theorem gap19_6_wcomb_43 : testOdd (walkStepPred 6 8 5 29796921 59105280) 245 121 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_42 gap19_6_wodd_41

theorem gap19_6_wk_38 : walk 6 9 5 (73+2) 29796921 59105280 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_43

theorem gap19_6_wh1_37 : (Nat.ble ((10^21-1)/73+1) 29796921 || walk 6 9 5 (73+2) 29796921 59105280) = true :=
  or_right_true gap19_6_wk_38

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_44_pl : PLift (powLoop 73 ((10^21-1)/73+1) (walk 6 9 5 (73+2)) 29 29796921 59105280 798720 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_44 : powLoop 73 ((10^21-1)/73+1) (walk 6 9 5 (73+2)) 29 29796921 59105280 798720 = true := gap19_6_wh2_44_pl.down

theorem gap19_6_wpt73_36 : powLoop 73 ((10^21-1)/73+1) (walk 6 9 5 (73+2)) 30 408177 798720 798720 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_37 gap19_6_wh2_44

theorem gap19_6_wodd_35 : testOdd (walkStepPred 6 9 6 408177 798720) 1 73 = true :=
  testOdd_one (or_right_true gap19_6_wpt73_36)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_45_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 2 75 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_45 : testOdd (walkStepPred 6 9 6 408177 798720) 2 75 = true := gap19_6_wodd_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_50_pl : PLift (testOdd (walkStepPred 6 8 5 32245983 63897600) 87 109 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_50 : testOdd (walkStepPred 6 8 5 32245983 63897600) 87 109 = true := gap19_6_wodd_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_51_pl : PLift (testOdd (walkStepPred 6 8 5 32245983 63897600) 131 283 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_51 : testOdd (walkStepPred 6 8 5 32245983 63897600) 131 283 = true := gap19_6_wodd_51_pl.down

theorem gap19_6_wcomb_52 : testOdd (walkStepPred 6 8 5 32245983 63897600) 218 109 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_50 gap19_6_wodd_51

theorem gap19_6_wk_49 : walk 6 9 5 (79+2) 32245983 63897600 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_52

theorem gap19_6_wh1_48 : (Nat.ble ((10^21-1)/79+1) 32245983 || walk 6 9 5 (79+2) 32245983 63897600) = true :=
  or_right_true gap19_6_wk_49

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_53_pl : PLift (powLoop 79 ((10^21-1)/79+1) (walk 6 9 5 (79+2)) 29 32245983 63897600 798720 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_53 : powLoop 79 ((10^21-1)/79+1) (walk 6 9 5 (79+2)) 29 32245983 63897600 798720 = true := gap19_6_wh2_53_pl.down

theorem gap19_6_wpt79_47 : powLoop 79 ((10^21-1)/79+1) (walk 6 9 5 (79+2)) 30 408177 798720 798720 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_48 gap19_6_wh2_53

theorem gap19_6_wodd_46 : testOdd (walkStepPred 6 9 6 408177 798720) 1 79 = true :=
  testOdd_one (or_right_true gap19_6_wpt79_47)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_54_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 11 81 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_54 : testOdd (walkStepPred 6 9 6 408177 798720) 11 81 = true := gap19_6_wodd_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_55_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 5 103 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_55 : testOdd (walkStepPred 6 9 6 408177 798720) 5 103 = true := gap19_6_wodd_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_56_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 22 113 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_56 : testOdd (walkStepPred 6 9 6 408177 798720) 22 113 = true := gap19_6_wodd_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_57_pl : PLift (testOdd (walkStepPred 6 9 6 408177 798720) 63 157 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_57 : testOdd (walkStepPred 6 9 6 408177 798720) 63 157 = true := gap19_6_wodd_57_pl.down

theorem gap19_6_wcomb_58 : testOdd (walkStepPred 6 9 6 408177 798720) 11 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_23 gap19_6_wodd_24

theorem gap19_6_wcomb_59 : testOdd (walkStepPred 6 9 6 408177 798720) 13 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_58 gap19_6_wodd_34

theorem gap19_6_wcomb_60 : testOdd (walkStepPred 6 9 6 408177 798720) 14 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_59 gap19_6_wodd_35

theorem gap19_6_wcomb_61 : testOdd (walkStepPred 6 9 6 408177 798720) 16 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_60 gap19_6_wodd_45

theorem gap19_6_wcomb_62 : testOdd (walkStepPred 6 9 6 408177 798720) 17 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_61 gap19_6_wodd_46

theorem gap19_6_wcomb_63 : testOdd (walkStepPred 6 9 6 408177 798720) 28 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_62 gap19_6_wodd_54

theorem gap19_6_wcomb_64 : testOdd (walkStepPred 6 9 6 408177 798720) 33 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_63 gap19_6_wodd_55

theorem gap19_6_wcomb_65 : testOdd (walkStepPred 6 9 6 408177 798720) 55 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_64 gap19_6_wodd_56

theorem gap19_6_wcomb_66 : testOdd (walkStepPred 6 9 6 408177 798720) 118 47 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_65 gap19_6_wodd_57

theorem gap19_6_wk_22 : walk 6 10 6 (31+2) 408177 798720 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_66

theorem gap19_6_wh1_21 : (Nat.ble ((10^21-1)/31+1) 408177 || walk 6 10 6 (31+2) 408177 798720) = true :=
  or_right_true gap19_6_wk_22

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_67_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 29 408177 798720 24960 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_67 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 29 408177 798720 24960 = true := gap19_6_wh2_67_pl.down

theorem gap19_6_wpt31_20 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_21 gap19_6_wh2_67

theorem gap19_6_wodd_19 : testOdd (walkStepPred 6 10 7 13167 24960) 1 31 = true :=
  testOdd_one (or_right_true gap19_6_wpt31_20)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_68_pl : PLift (testOdd (walkStepPred 6 10 7 13167 24960) 4 33 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_68 : testOdd (walkStepPred 6 10 7 13167 24960) 4 33 = true := gap19_6_wodd_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh1_71_pl : PLift ((Nat.ble ((10^21-1)/41+1) 539847 || walk 6 10 6 (41+2) 539847 1048320) = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh1_71 : (Nat.ble ((10^21-1)/41+1) 539847 || walk 6 10 6 (41+2) 539847 1048320) = true := gap19_6_wh1_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_75_pl : PLift (testOdd (walkStepPred 6 9 6 22133727 43006080) 18 43 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_75 : testOdd (walkStepPred 6 9 6 22133727 43006080) 18 43 = true := gap19_6_wodd_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_76_pl : PLift (testOdd (walkStepPred 6 9 6 22133727 43006080) 69 79 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_76 : testOdd (walkStepPred 6 9 6 22133727 43006080) 69 79 = true := gap19_6_wodd_76_pl.down

theorem gap19_6_wcomb_77 : testOdd (walkStepPred 6 9 6 22133727 43006080) 87 43 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_75 gap19_6_wodd_76

theorem gap19_6_wk_74 : walk 6 10 6 (41+2) 22133727 43006080 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_77

theorem gap19_6_wh1_73 : (Nat.ble ((10^21-1)/41+1) 22133727 || walk 6 10 6 (41+2) 22133727 43006080) = true :=
  or_right_true gap19_6_wk_74

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_78_pl : PLift (powLoop 41 ((10^21-1)/41+1) (walk 6 10 6 (41+2)) 28 22133727 43006080 24960 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_78 : powLoop 41 ((10^21-1)/41+1) (walk 6 10 6 (41+2)) 28 22133727 43006080 24960 = true := gap19_6_wh2_78_pl.down

theorem gap19_6_wh2_72 : powLoop 41 ((10^21-1)/41+1) (walk 6 10 6 (41+2)) 29 539847 1048320 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_73 gap19_6_wh2_78

theorem gap19_6_wpt41_70 : powLoop 41 ((10^21-1)/41+1) (walk 6 10 6 (41+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_71 gap19_6_wh2_72

theorem gap19_6_wodd_69 : testOdd (walkStepPred 6 10 7 13167 24960) 1 41 = true :=
  testOdd_one (or_right_true gap19_6_wpt41_70)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_79_pl : PLift (testOdd (walkStepPred 6 10 7 13167 24960) 9 43 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_79 : testOdd (walkStepPred 6 10 7 13167 24960) 9 43 = true := gap19_6_wodd_79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_84_pl : PLift (testOdd (walkStepPred 6 9 6 803187 1547520) 23 63 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_84 : testOdd (walkStepPred 6 9 6 803187 1547520) 23 63 = true := gap19_6_wodd_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_85_pl : PLift (testOdd (walkStepPred 6 9 6 803187 1547520) 30 109 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_85 : testOdd (walkStepPred 6 9 6 803187 1547520) 30 109 = true := gap19_6_wodd_85_pl.down

theorem gap19_6_wcomb_86 : testOdd (walkStepPred 6 9 6 803187 1547520) 53 63 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_84 gap19_6_wodd_85

theorem gap19_6_wk_83 : walk 6 10 6 (61+2) 803187 1547520 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_86

theorem gap19_6_wh1_82 : (Nat.ble ((10^21-1)/61+1) 803187 || walk 6 10 6 (61+2) 803187 1547520) = true :=
  or_right_true gap19_6_wk_83

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_87_pl : PLift (powLoop 61 ((10^21-1)/61+1) (walk 6 10 6 (61+2)) 29 803187 1547520 24960 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_87 : powLoop 61 ((10^21-1)/61+1) (walk 6 10 6 (61+2)) 29 803187 1547520 24960 = true := gap19_6_wh2_87_pl.down

theorem gap19_6_wpt61_81 : powLoop 61 ((10^21-1)/61+1) (walk 6 10 6 (61+2)) 30 13167 24960 24960 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_82 gap19_6_wh2_87

theorem gap19_6_wodd_80 : testOdd (walkStepPred 6 10 7 13167 24960) 1 61 = true :=
  testOdd_one (or_right_true gap19_6_wpt61_81)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_88_pl : PLift (testOdd (walkStepPred 6 10 7 13167 24960) 5 63 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_88 : testOdd (walkStepPred 6 10 7 13167 24960) 5 63 = true := gap19_6_wodd_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_89_pl : PLift (testOdd (walkStepPred 6 10 7 13167 24960) 34 73 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_89 : testOdd (walkStepPred 6 10 7 13167 24960) 34 73 = true := gap19_6_wodd_89_pl.down

theorem gap19_6_wcomb_90 : testOdd (walkStepPred 6 10 7 13167 24960) 5 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_8 gap19_6_wodd_9

theorem gap19_6_wcomb_91 : testOdd (walkStepPred 6 10 7 13167 24960) 6 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_90 gap19_6_wodd_19

theorem gap19_6_wcomb_92 : testOdd (walkStepPred 6 10 7 13167 24960) 10 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_91 gap19_6_wodd_68

theorem gap19_6_wcomb_93 : testOdd (walkStepPred 6 10 7 13167 24960) 11 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_92 gap19_6_wodd_69

theorem gap19_6_wcomb_94 : testOdd (walkStepPred 6 10 7 13167 24960) 20 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_93 gap19_6_wodd_79

theorem gap19_6_wcomb_95 : testOdd (walkStepPred 6 10 7 13167 24960) 21 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_94 gap19_6_wodd_80

theorem gap19_6_wcomb_96 : testOdd (walkStepPred 6 10 7 13167 24960) 26 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_95 gap19_6_wodd_88

theorem gap19_6_wcomb_97 : testOdd (walkStepPred 6 10 7 13167 24960) 60 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_96 gap19_6_wodd_89

theorem gap19_6_wtop_7 : walk 6 11 7 (case19.p+2) 13167 24960 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_97

theorem gap19_6_GL2h1_6 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 13167 || (gapBody case19 6) 13167 24960) = true :=
  or_right_true (or_right_true gap19_6_wtop_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL2h1_99_pl : PLift ((Nat.ble ((10^21-1)/(case19.p^7)+1) 250173 || (gapBody case19 6) 250173 475488) = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL2h1_99 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 250173 || (gapBody case19 6) 250173 475488) = true := gap19_6_GL2h1_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_103_pl : PLift (testOdd (walkStepPred 6 10 7 4753287 9035520) 20 21 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_103 : testOdd (walkStepPred 6 10 7 4753287 9035520) 20 21 = true := gap19_6_wodd_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_104_pl : PLift (testOdd (walkStepPred 6 10 7 4753287 9035520) 33 61 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_104 : testOdd (walkStepPred 6 10 7 4753287 9035520) 33 61 = true := gap19_6_wodd_104_pl.down

theorem gap19_6_wcomb_105 : testOdd (walkStepPred 6 10 7 4753287 9035520) 53 21 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_103 gap19_6_wodd_104

theorem gap19_6_wtop_102 : walk 6 11 7 (case19.p+2) 4753287 9035520 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_105

theorem gap19_6_GL2h1_101 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 4753287 || (gapBody case19 6) 4753287 9035520) = true :=
  or_right_true (or_right_true gap19_6_wtop_102)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL2h2_106_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 27 4753287 9035520 1248 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL2h2_106 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 27 4753287 9035520 1248 = true := gap19_6_GL2h2_106_pl.down

theorem gap19_6_GL2h2_100 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 28 250173 475488 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_101 gap19_6_GL2h2_106

theorem gap19_6_GL2h2_98 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 13167 24960 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_99 gap19_6_GL2h2_100

theorem gap19_6_GL2_5 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_6 gap19_6_GL2h2_98

theorem gap19_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 693 || (gapP case19 6) 693 1248) = true :=
  or_right_true gap19_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL1h1_108_pl : PLift ((Nat.ble ((10^21-1)/(case19.p^7)+1) 7623 || (gapP case19 6) 7623 13832) = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL1h1_108 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 7623 || (gapP case19 6) 7623 13832) = true := gap19_6_GL1h1_108_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_114_pl : PLift (testOdd (walkStepPred 6 10 7 1593207 3045120) 4 23 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_114 : testOdd (walkStepPred 6 10 7 1593207 3045120) 4 23 = true := gap19_6_wodd_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_119_pl : PLift (testOdd (walkStepPred 6 9 6 49389417 97443840) 102 73 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_119 : testOdd (walkStepPred 6 9 6 49389417 97443840) 102 73 = true := gap19_6_wodd_119_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_120_pl : PLift (testOdd (walkStepPred 6 9 6 49389417 97443840) 47 277 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_120 : testOdd (walkStepPred 6 9 6 49389417 97443840) 47 277 = true := gap19_6_wodd_120_pl.down

theorem gap19_6_wcomb_121 : testOdd (walkStepPred 6 9 6 49389417 97443840) 149 73 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_119 gap19_6_wodd_120

theorem gap19_6_wk_118 : walk 6 10 6 (31+2) 49389417 97443840 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_121

theorem gap19_6_wh1_117 : (Nat.ble ((10^21-1)/31+1) 49389417 || walk 6 10 6 (31+2) 49389417 97443840) = true :=
  or_right_true gap19_6_wk_118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_122_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 29 49389417 97443840 3045120 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_122 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 29 49389417 97443840 3045120 = true := gap19_6_wh2_122_pl.down

theorem gap19_6_wpt31_116 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 30 1593207 3045120 3045120 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_117 gap19_6_wh2_122

theorem gap19_6_wodd_115 : testOdd (walkStepPred 6 10 7 1593207 3045120) 1 31 = true :=
  testOdd_one (or_right_true gap19_6_wpt31_116)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_123_pl : PLift (testOdd (walkStepPred 6 10 7 1593207 3045120) 53 33 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_123 : testOdd (walkStepPred 6 10 7 1593207 3045120) 53 33 = true := gap19_6_wodd_123_pl.down

theorem gap19_6_wcomb_124 : testOdd (walkStepPred 6 10 7 1593207 3045120) 5 23 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_114 gap19_6_wodd_115

theorem gap19_6_wcomb_125 : testOdd (walkStepPred 6 10 7 1593207 3045120) 58 23 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_124 gap19_6_wodd_123

theorem gap19_6_wtop_113 : walk 6 11 7 (case19.p+2) 1593207 3045120 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_125

theorem gap19_6_GL2h1_112 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 1593207 || (gapBody case19 6) 1593207 3045120) = true :=
  or_right_true (or_right_true gap19_6_wtop_113)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL2h2_126_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 1593207 3045120 152256 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL2h2_126 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 1593207 3045120 152256 = true := gap19_6_GL2h2_126_pl.down

theorem gap19_6_GL2_111 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 30 83853 152256 152256 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_112 gap19_6_GL2h2_126

theorem gap19_6_GL1h1_110 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 83853 || (gapP case19 6) 83853 152256) = true :=
  or_right_true gap19_6_GL2_111

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_132_pl : PLift (testOdd (walkStepPred 6 10 7 17525277 33498400) 18 23 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_132 : testOdd (walkStepPred 6 10 7 17525277 33498400) 18 23 = true := gap19_6_wodd_132_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_133_pl : PLift (testOdd (walkStepPred 6 10 7 17525277 33498400) 40 59 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_133 : testOdd (walkStepPred 6 10 7 17525277 33498400) 40 59 = true := gap19_6_wodd_133_pl.down

theorem gap19_6_wcomb_134 : testOdd (walkStepPred 6 10 7 17525277 33498400) 58 23 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_132 gap19_6_wodd_133

theorem gap19_6_wtop_131 : walk 6 11 7 (case19.p+2) 17525277 33498400 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_134

theorem gap19_6_GL2h1_130 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 17525277 || (gapBody case19 6) 17525277 33498400) = true :=
  or_right_true (or_right_true gap19_6_wtop_131)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL2h2_135_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 17525277 33498400 1674920 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL2h2_135 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 17525277 33498400 1674920 = true := gap19_6_GL2h2_135_pl.down

theorem gap19_6_GL2_129 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 30 922383 1674920 1674920 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_130 gap19_6_GL2h2_135

theorem gap19_6_GL1h1_128 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 922383 || (gapP case19 6) 922383 1674920) = true :=
  or_right_true gap19_6_GL2_129

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL1h2_136_pl : PLift (powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 26 922383 1674920 104 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL1h2_136 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 26 922383 1674920 104 = true := gap19_6_GL1h2_136_pl.down

theorem gap19_6_GL1h2_127 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 27 83853 152256 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL1h1_128 gap19_6_GL1h2_136

theorem gap19_6_GL1h2_109 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 28 7623 13832 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL1h1_110 gap19_6_GL1h2_127

theorem gap19_6_GL1h2_107 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 29 693 1248 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL1h1_108 gap19_6_GL1h2_109

theorem gap19_6_GL1_3 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL1h1_4 gap19_6_GL1h2_107

theorem gap19_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 63 || (gap11 case19 6) 63 104) = true :=
  or_right_true gap19_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL0h1_138_pl : PLift ((Nat.ble ((10^21-1)/(case19.p^7)+1) 441 || (gap11 case19 6) 441 741) = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL0h1_138 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 441 || (gap11 case19 6) 441 741) = true := gap19_6_GL0h1_138_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_154_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 202487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_154 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 202487 = true := gap19_6_wodd_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_155_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 204887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_155 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 204887 = true := gap19_6_wodd_155_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_156_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 207287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_156 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 207287 = true := gap19_6_wodd_156_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_157_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 209687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_157 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 209687 = true := gap19_6_wodd_157_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_158_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 212087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_158 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 212087 = true := gap19_6_wodd_158_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_159_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 214487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_159 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 214487 = true := gap19_6_wodd_159_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_160_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 216887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_160 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 216887 = true := gap19_6_wodd_160_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_161_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 219287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_161 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 219287 = true := gap19_6_wodd_161_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_162_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 221687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_162 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 221687 = true := gap19_6_wodd_162_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_163_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 224087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_163 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 224087 = true := gap19_6_wodd_163_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_164_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 226487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_164 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 226487 = true := gap19_6_wodd_164_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_165_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 228887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_165 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 228887 = true := gap19_6_wodd_165_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_166_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 231287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_166 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 231287 = true := gap19_6_wodd_166_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_167_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 233687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_167 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 233687 = true := gap19_6_wodd_167_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_168_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 236087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_168 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 236087 = true := gap19_6_wodd_168_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_169_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 238487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_169 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 238487 = true := gap19_6_wodd_169_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_170_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 240887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_170 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 240887 = true := gap19_6_wodd_170_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_171_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 243287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_171 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 243287 = true := gap19_6_wodd_171_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_172_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 245687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_172 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 245687 = true := gap19_6_wodd_172_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_173_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 248087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_173 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 248087 = true := gap19_6_wodd_173_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_174_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 250487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_174 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 250487 = true := gap19_6_wodd_174_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_175_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 252887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_175 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 252887 = true := gap19_6_wodd_175_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_176_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 255287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_176 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 255287 = true := gap19_6_wodd_176_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_177_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 257687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_177 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 257687 = true := gap19_6_wodd_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_178_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 260087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_178 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 260087 = true := gap19_6_wodd_178_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_179_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 262487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_179 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 262487 = true := gap19_6_wodd_179_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_180_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 264887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_180 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 264887 = true := gap19_6_wodd_180_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_181_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 267287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_181 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 267287 = true := gap19_6_wodd_181_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_182_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 269687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_182 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 269687 = true := gap19_6_wodd_182_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_183_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 272087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_183 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 272087 = true := gap19_6_wodd_183_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_184_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 274487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_184 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 274487 = true := gap19_6_wodd_184_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_185_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 276887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_185 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 276887 = true := gap19_6_wodd_185_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_186_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 279287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_186 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 279287 = true := gap19_6_wodd_186_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_187_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 281687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_187 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 281687 = true := gap19_6_wodd_187_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_188_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 284087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_188 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 284087 = true := gap19_6_wodd_188_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_189_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 286487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_189 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 286487 = true := gap19_6_wodd_189_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_190_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 288887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_190 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 288887 = true := gap19_6_wodd_190_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_191_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 291287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_191 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 291287 = true := gap19_6_wodd_191_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_192_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 293687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_192 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 293687 = true := gap19_6_wodd_192_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_193_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 296087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_193 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 296087 = true := gap19_6_wodd_193_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_194_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 298487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_194 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 298487 = true := gap19_6_wodd_194_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_195_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 300887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_195 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 300887 = true := gap19_6_wodd_195_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_196_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 303287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_196 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 303287 = true := gap19_6_wodd_196_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_197_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 305687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_197 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 305687 = true := gap19_6_wodd_197_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_198_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 308087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_198 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 308087 = true := gap19_6_wodd_198_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_199_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 310487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_199 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 310487 = true := gap19_6_wodd_199_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_200_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 312887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_200 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 312887 = true := gap19_6_wodd_200_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_201_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 315287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_201 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 315287 = true := gap19_6_wodd_201_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_202_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 317687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_202 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 317687 = true := gap19_6_wodd_202_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_203_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 320087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_203 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 320087 = true := gap19_6_wodd_203_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_204_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 322487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_204 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 322487 = true := gap19_6_wodd_204_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_205_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 324887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_205 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 324887 = true := gap19_6_wodd_205_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_206_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 327287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_206 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 327287 = true := gap19_6_wodd_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_207_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 329687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_207 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 329687 = true := gap19_6_wodd_207_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_208_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 332087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_208 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 332087 = true := gap19_6_wodd_208_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_209_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 334487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_209 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 334487 = true := gap19_6_wodd_209_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_210_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 336887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_210 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 336887 = true := gap19_6_wodd_210_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_211_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 339287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_211 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 339287 = true := gap19_6_wodd_211_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_212_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 341687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_212 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 341687 = true := gap19_6_wodd_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_213_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 344087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_213 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 344087 = true := gap19_6_wodd_213_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_214_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 346487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_214 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 346487 = true := gap19_6_wodd_214_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_215_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 348887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_215 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 348887 = true := gap19_6_wodd_215_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_216_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 351287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_216 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 351287 = true := gap19_6_wodd_216_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_217_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 353687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_217 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 353687 = true := gap19_6_wodd_217_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_218_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 356087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_218 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 356087 = true := gap19_6_wodd_218_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_219_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 358487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_219 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 358487 = true := gap19_6_wodd_219_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_220_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 360887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_220 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 360887 = true := gap19_6_wodd_220_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_221_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 363287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_221 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 363287 = true := gap19_6_wodd_221_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_222_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 365687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_222 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 365687 = true := gap19_6_wodd_222_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_223_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 368087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_223 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 368087 = true := gap19_6_wodd_223_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_224_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 370487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_224 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 370487 = true := gap19_6_wodd_224_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_225_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 372887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_225 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 372887 = true := gap19_6_wodd_225_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_226_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 375287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_226 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 375287 = true := gap19_6_wodd_226_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_227_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 377687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_227 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 377687 = true := gap19_6_wodd_227_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_228_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 380087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_228 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 380087 = true := gap19_6_wodd_228_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_229_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 382487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_229 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 382487 = true := gap19_6_wodd_229_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_230_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 384887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_230 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 384887 = true := gap19_6_wodd_230_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_231_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 387287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_231 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 387287 = true := gap19_6_wodd_231_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_232_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 389687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_232 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 389687 = true := gap19_6_wodd_232_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_233_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 392087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_233 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 392087 = true := gap19_6_wodd_233_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_234_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 394487 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_234 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 394487 = true := gap19_6_wodd_234_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_235_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 396887 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_235 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 396887 = true := gap19_6_wodd_235_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_236_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 399287 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_236 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 399287 = true := gap19_6_wodd_236_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_237_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 401687 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_237 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 1200 401687 = true := gap19_6_wodd_237_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_238_pl : PLift (testOdd (walkStepPred 6 8 5 12260412549 24520704000) 445 404087 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_238 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 445 404087 = true := gap19_6_wodd_238_pl.down

theorem gap19_6_wcomb_239 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 2400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_154 gap19_6_wodd_155

theorem gap19_6_wcomb_240 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 3600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_239 gap19_6_wodd_156

theorem gap19_6_wcomb_241 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 4800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_240 gap19_6_wodd_157

theorem gap19_6_wcomb_242 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 6000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_241 gap19_6_wodd_158

theorem gap19_6_wcomb_243 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 7200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_242 gap19_6_wodd_159

theorem gap19_6_wcomb_244 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 8400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_243 gap19_6_wodd_160

theorem gap19_6_wcomb_245 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 9600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_244 gap19_6_wodd_161

theorem gap19_6_wcomb_246 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 10800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_245 gap19_6_wodd_162

theorem gap19_6_wcomb_247 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 12000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_246 gap19_6_wodd_163

theorem gap19_6_wcomb_248 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 13200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_247 gap19_6_wodd_164

theorem gap19_6_wcomb_249 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 14400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_248 gap19_6_wodd_165

theorem gap19_6_wcomb_250 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 15600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_249 gap19_6_wodd_166

theorem gap19_6_wcomb_251 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 16800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_250 gap19_6_wodd_167

theorem gap19_6_wcomb_252 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 18000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_251 gap19_6_wodd_168

theorem gap19_6_wcomb_253 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 19200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_252 gap19_6_wodd_169

theorem gap19_6_wcomb_254 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 20400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_253 gap19_6_wodd_170

theorem gap19_6_wcomb_255 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 21600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_254 gap19_6_wodd_171

theorem gap19_6_wcomb_256 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 22800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_255 gap19_6_wodd_172

theorem gap19_6_wcomb_257 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 24000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_256 gap19_6_wodd_173

theorem gap19_6_wcomb_258 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 25200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_257 gap19_6_wodd_174

theorem gap19_6_wcomb_259 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 26400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_258 gap19_6_wodd_175

theorem gap19_6_wcomb_260 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 27600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_259 gap19_6_wodd_176

theorem gap19_6_wcomb_261 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 28800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_260 gap19_6_wodd_177

theorem gap19_6_wcomb_262 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 30000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_261 gap19_6_wodd_178

theorem gap19_6_wcomb_263 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 31200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_262 gap19_6_wodd_179

theorem gap19_6_wcomb_264 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 32400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_263 gap19_6_wodd_180

theorem gap19_6_wcomb_265 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 33600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_264 gap19_6_wodd_181

theorem gap19_6_wcomb_266 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 34800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_265 gap19_6_wodd_182

theorem gap19_6_wcomb_267 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 36000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_266 gap19_6_wodd_183

theorem gap19_6_wcomb_268 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 37200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_267 gap19_6_wodd_184

theorem gap19_6_wcomb_269 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 38400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_268 gap19_6_wodd_185

theorem gap19_6_wcomb_270 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 39600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_269 gap19_6_wodd_186

theorem gap19_6_wcomb_271 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 40800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_270 gap19_6_wodd_187

theorem gap19_6_wcomb_272 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 42000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_271 gap19_6_wodd_188

theorem gap19_6_wcomb_273 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 43200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_272 gap19_6_wodd_189

theorem gap19_6_wcomb_274 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 44400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_273 gap19_6_wodd_190

theorem gap19_6_wcomb_275 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 45600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_274 gap19_6_wodd_191

theorem gap19_6_wcomb_276 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 46800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_275 gap19_6_wodd_192

theorem gap19_6_wcomb_277 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 48000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_276 gap19_6_wodd_193

theorem gap19_6_wcomb_278 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 49200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_277 gap19_6_wodd_194

theorem gap19_6_wcomb_279 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 50400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_278 gap19_6_wodd_195

theorem gap19_6_wcomb_280 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 51600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_279 gap19_6_wodd_196

theorem gap19_6_wcomb_281 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 52800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_280 gap19_6_wodd_197

theorem gap19_6_wcomb_282 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 54000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_281 gap19_6_wodd_198

theorem gap19_6_wcomb_283 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 55200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_282 gap19_6_wodd_199

theorem gap19_6_wcomb_284 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 56400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_283 gap19_6_wodd_200

theorem gap19_6_wcomb_285 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 57600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_284 gap19_6_wodd_201

theorem gap19_6_wcomb_286 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 58800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_285 gap19_6_wodd_202

theorem gap19_6_wcomb_287 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 60000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_286 gap19_6_wodd_203

theorem gap19_6_wcomb_288 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 61200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_287 gap19_6_wodd_204

theorem gap19_6_wcomb_289 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 62400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_288 gap19_6_wodd_205

theorem gap19_6_wcomb_290 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 63600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_289 gap19_6_wodd_206

theorem gap19_6_wcomb_291 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 64800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_290 gap19_6_wodd_207

theorem gap19_6_wcomb_292 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 66000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_291 gap19_6_wodd_208

theorem gap19_6_wcomb_293 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 67200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_292 gap19_6_wodd_209

theorem gap19_6_wcomb_294 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 68400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_293 gap19_6_wodd_210

theorem gap19_6_wcomb_295 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 69600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_294 gap19_6_wodd_211

theorem gap19_6_wcomb_296 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 70800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_295 gap19_6_wodd_212

theorem gap19_6_wcomb_297 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 72000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_296 gap19_6_wodd_213

theorem gap19_6_wcomb_298 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 73200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_297 gap19_6_wodd_214

theorem gap19_6_wcomb_299 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 74400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_298 gap19_6_wodd_215

theorem gap19_6_wcomb_300 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 75600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_299 gap19_6_wodd_216

theorem gap19_6_wcomb_301 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 76800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_300 gap19_6_wodd_217

theorem gap19_6_wcomb_302 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 78000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_301 gap19_6_wodd_218

theorem gap19_6_wcomb_303 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 79200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_302 gap19_6_wodd_219

theorem gap19_6_wcomb_304 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 80400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_303 gap19_6_wodd_220

theorem gap19_6_wcomb_305 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 81600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_304 gap19_6_wodd_221

theorem gap19_6_wcomb_306 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 82800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_305 gap19_6_wodd_222

theorem gap19_6_wcomb_307 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 84000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_306 gap19_6_wodd_223

theorem gap19_6_wcomb_308 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 85200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_307 gap19_6_wodd_224

theorem gap19_6_wcomb_309 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 86400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_308 gap19_6_wodd_225

theorem gap19_6_wcomb_310 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 87600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_309 gap19_6_wodd_226

theorem gap19_6_wcomb_311 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 88800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_310 gap19_6_wodd_227

theorem gap19_6_wcomb_312 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 90000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_311 gap19_6_wodd_228

theorem gap19_6_wcomb_313 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 91200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_312 gap19_6_wodd_229

theorem gap19_6_wcomb_314 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 92400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_313 gap19_6_wodd_230

theorem gap19_6_wcomb_315 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 93600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_314 gap19_6_wodd_231

theorem gap19_6_wcomb_316 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 94800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_315 gap19_6_wodd_232

theorem gap19_6_wcomb_317 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 96000 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_316 gap19_6_wodd_233

theorem gap19_6_wcomb_318 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 97200 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_317 gap19_6_wodd_234

theorem gap19_6_wcomb_319 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 98400 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_318 gap19_6_wodd_235

theorem gap19_6_wcomb_320 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 99600 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_319 gap19_6_wodd_236

theorem gap19_6_wcomb_321 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 100800 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_320 gap19_6_wodd_237

theorem gap19_6_wcomb_322 : testOdd (walkStepPred 6 8 5 12260412549 24520704000) 101245 202487 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_321 gap19_6_wodd_238

theorem gap19_6_wk_153 : walk 6 9 5 (613+2) 12260412549 24520704000 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_322

theorem gap19_6_wh1_152 : (Nat.ble ((10^21-1)/613+1) 12260412549 || walk 6 9 5 (613+2) 12260412549 24520704000) = true :=
  or_right_true gap19_6_wk_153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_323_pl : PLift (powLoop 613 ((10^21-1)/613+1) (walk 6 9 5 (613+2)) 29 12260412549 24520704000 39936000 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_323 : powLoop 613 ((10^21-1)/613+1) (walk 6 9 5 (613+2)) 29 12260412549 24520704000 39936000 = true := gap19_6_wh2_323_pl.down

theorem gap19_6_wpt613_151 : powLoop 613 ((10^21-1)/613+1) (walk 6 9 5 (613+2)) 30 20000673 39936000 39936000 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_152 gap19_6_wh2_323

theorem gap19_6_wodd_150 : testOdd (walkStepPred 6 9 6 20000673 39936000) 1 613 = true :=
  testOdd_one (or_right_true gap19_6_wpt613_151)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_324_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 8 615 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_324 : testOdd (walkStepPred 6 9 6 20000673 39936000) 8 615 = true := gap19_6_wodd_324_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_329_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 19457 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_329 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 19457 = true := gap19_6_wodd_329_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_330_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 21857 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_330 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 21857 = true := gap19_6_wodd_330_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_331_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 24257 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_331 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 24257 = true := gap19_6_wodd_331_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_332_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 26657 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_332 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 26657 = true := gap19_6_wodd_332_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_333_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 29057 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_333 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 29057 = true := gap19_6_wodd_333_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_334_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 31457 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_334 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 31457 = true := gap19_6_wodd_334_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_335_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 33857 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_335 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 33857 = true := gap19_6_wodd_335_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_336_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 36257 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_336 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 1200 36257 = true := gap19_6_wodd_336_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_337_pl : PLift (testOdd (walkStepPred 6 8 5 12620424663 25239552000) 129 38657 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_337 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 129 38657 = true := gap19_6_wodd_337_pl.down

theorem gap19_6_wcomb_338 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 2400 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_329 gap19_6_wodd_330

theorem gap19_6_wcomb_339 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 3600 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_338 gap19_6_wodd_331

theorem gap19_6_wcomb_340 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 4800 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_339 gap19_6_wodd_332

theorem gap19_6_wcomb_341 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 6000 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_340 gap19_6_wodd_333

theorem gap19_6_wcomb_342 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 7200 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_341 gap19_6_wodd_334

theorem gap19_6_wcomb_343 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 8400 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_342 gap19_6_wodd_335

theorem gap19_6_wcomb_344 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 9600 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_343 gap19_6_wodd_336

theorem gap19_6_wcomb_345 : testOdd (walkStepPred 6 8 5 12620424663 25239552000) 9729 19457 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_344 gap19_6_wodd_337

theorem gap19_6_wk_328 : walk 6 9 5 (631+2) 12620424663 25239552000 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_345

theorem gap19_6_wh1_327 : (Nat.ble ((10^21-1)/631+1) 12620424663 || walk 6 9 5 (631+2) 12620424663 25239552000) = true :=
  or_right_true gap19_6_wk_328

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_346_pl : PLift (powLoop 631 ((10^21-1)/631+1) (walk 6 9 5 (631+2)) 29 12620424663 25239552000 39936000 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_346 : powLoop 631 ((10^21-1)/631+1) (walk 6 9 5 (631+2)) 29 12620424663 25239552000 39936000 = true := gap19_6_wh2_346_pl.down

theorem gap19_6_wpt631_326 : powLoop 631 ((10^21-1)/631+1) (walk 6 9 5 (631+2)) 30 20000673 39936000 39936000 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_327 gap19_6_wh2_346

theorem gap19_6_wodd_325 : testOdd (walkStepPred 6 9 6 20000673 39936000) 1 631 = true :=
  testOdd_one (or_right_true gap19_6_wpt631_326)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_347_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 29 633 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_347 : testOdd (walkStepPred 6 9 6 20000673 39936000) 29 633 = true := gap19_6_wodd_347_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_348_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 30 691 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_348 : testOdd (walkStepPred 6 9 6 20000673 39936000) 30 691 = true := gap19_6_wodd_348_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_349_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 39 751 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_349 : testOdd (walkStepPred 6 9 6 20000673 39936000) 39 751 = true := gap19_6_wodd_349_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_350_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 39 829 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_350 : testOdd (walkStepPred 6 9 6 20000673 39936000) 39 829 = true := gap19_6_wodd_350_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_351_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 51 907 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_351 : testOdd (walkStepPred 6 9 6 20000673 39936000) 51 907 = true := gap19_6_wodd_351_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_352_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 30 1009 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_352 : testOdd (walkStepPred 6 9 6 20000673 39936000) 30 1009 = true := gap19_6_wodd_352_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_353_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 24 1069 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_353 : testOdd (walkStepPred 6 9 6 20000673 39936000) 24 1069 = true := gap19_6_wodd_353_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_354_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 18 1117 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_354 : testOdd (walkStepPred 6 9 6 20000673 39936000) 18 1117 = true := gap19_6_wodd_354_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_355_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 30 1153 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_355 : testOdd (walkStepPred 6 9 6 20000673 39936000) 30 1153 = true := gap19_6_wodd_355_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_356_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 33 1213 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_356 : testOdd (walkStepPred 6 9 6 20000673 39936000) 33 1213 = true := gap19_6_wodd_356_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_357_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 49 1279 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_357 : testOdd (walkStepPred 6 9 6 20000673 39936000) 49 1279 = true := gap19_6_wodd_357_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_358_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 41 1377 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_358 : testOdd (walkStepPred 6 9 6 20000673 39936000) 41 1377 = true := gap19_6_wodd_358_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_359_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 60 1459 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_359 : testOdd (walkStepPred 6 9 6 20000673 39936000) 60 1459 = true := gap19_6_wodd_359_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_360_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 60 1579 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_360 : testOdd (walkStepPred 6 9 6 20000673 39936000) 60 1579 = true := gap19_6_wodd_360_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_361_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 90 1699 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_361 : testOdd (walkStepPred 6 9 6 20000673 39936000) 90 1699 = true := gap19_6_wodd_361_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_362_pl : PLift (testOdd (walkStepPred 6 9 6 20000673 39936000) 287 1879 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_362 : testOdd (walkStepPred 6 9 6 20000673 39936000) 287 1879 = true := gap19_6_wodd_362_pl.down

theorem gap19_6_wcomb_363 : testOdd (walkStepPred 6 9 6 20000673 39936000) 9 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_150 gap19_6_wodd_324

theorem gap19_6_wcomb_364 : testOdd (walkStepPred 6 9 6 20000673 39936000) 10 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_363 gap19_6_wodd_325

theorem gap19_6_wcomb_365 : testOdd (walkStepPred 6 9 6 20000673 39936000) 39 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_364 gap19_6_wodd_347

theorem gap19_6_wcomb_366 : testOdd (walkStepPred 6 9 6 20000673 39936000) 69 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_365 gap19_6_wodd_348

theorem gap19_6_wcomb_367 : testOdd (walkStepPred 6 9 6 20000673 39936000) 108 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_366 gap19_6_wodd_349

theorem gap19_6_wcomb_368 : testOdd (walkStepPred 6 9 6 20000673 39936000) 147 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_367 gap19_6_wodd_350

theorem gap19_6_wcomb_369 : testOdd (walkStepPred 6 9 6 20000673 39936000) 198 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_368 gap19_6_wodd_351

theorem gap19_6_wcomb_370 : testOdd (walkStepPred 6 9 6 20000673 39936000) 228 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_369 gap19_6_wodd_352

theorem gap19_6_wcomb_371 : testOdd (walkStepPred 6 9 6 20000673 39936000) 252 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_370 gap19_6_wodd_353

theorem gap19_6_wcomb_372 : testOdd (walkStepPred 6 9 6 20000673 39936000) 270 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_371 gap19_6_wodd_354

theorem gap19_6_wcomb_373 : testOdd (walkStepPred 6 9 6 20000673 39936000) 300 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_372 gap19_6_wodd_355

theorem gap19_6_wcomb_374 : testOdd (walkStepPred 6 9 6 20000673 39936000) 333 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_373 gap19_6_wodd_356

theorem gap19_6_wcomb_375 : testOdd (walkStepPred 6 9 6 20000673 39936000) 382 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_374 gap19_6_wodd_357

theorem gap19_6_wcomb_376 : testOdd (walkStepPred 6 9 6 20000673 39936000) 423 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_375 gap19_6_wodd_358

theorem gap19_6_wcomb_377 : testOdd (walkStepPred 6 9 6 20000673 39936000) 483 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_376 gap19_6_wodd_359

theorem gap19_6_wcomb_378 : testOdd (walkStepPred 6 9 6 20000673 39936000) 543 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_377 gap19_6_wodd_360

theorem gap19_6_wcomb_379 : testOdd (walkStepPred 6 9 6 20000673 39936000) 633 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_378 gap19_6_wodd_361

theorem gap19_6_wcomb_380 : testOdd (walkStepPred 6 9 6 20000673 39936000) 920 613 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_379 gap19_6_wodd_362

theorem gap19_6_wk_149 : walk 6 10 6 (31+2) 20000673 39936000 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_380

theorem gap19_6_wh1_148 : (Nat.ble ((10^21-1)/31+1) 20000673 || walk 6 10 6 (31+2) 20000673 39936000) = true :=
  or_right_true gap19_6_wk_149

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wh2_381_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 29 20000673 39936000 1248000 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wh2_381 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 29 20000673 39936000 1248000 = true := gap19_6_wh2_381_pl.down

theorem gap19_6_wpt31_147 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 6 (31+2)) 30 645183 1248000 1248000 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_wh1_148 gap19_6_wh2_381

theorem gap19_6_wodd_146 : testOdd (walkStepPred 6 10 7 645183 1248000) 1 31 = true :=
  testOdd_one (or_right_true gap19_6_wpt31_147)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_382_pl : PLift (testOdd (walkStepPred 6 10 7 645183 1248000) 14 33 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_382 : testOdd (walkStepPred 6 10 7 645183 1248000) 14 33 = true := gap19_6_wodd_382_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_383_pl : PLift (testOdd (walkStepPred 6 10 7 645183 1248000) 3 61 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_383 : testOdd (walkStepPred 6 10 7 645183 1248000) 3 61 = true := gap19_6_wodd_383_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_384_pl : PLift (testOdd (walkStepPred 6 10 7 645183 1248000) 3 67 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_384 : testOdd (walkStepPred 6 10 7 645183 1248000) 3 67 = true := gap19_6_wodd_384_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_385_pl : PLift (testOdd (walkStepPred 6 10 7 645183 1248000) 42 73 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_385 : testOdd (walkStepPred 6 10 7 645183 1248000) 42 73 = true := gap19_6_wodd_385_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_386_pl : PLift (testOdd (walkStepPred 6 10 7 645183 1248000) 15 157 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_386 : testOdd (walkStepPred 6 10 7 645183 1248000) 15 157 = true := gap19_6_wodd_386_pl.down

theorem gap19_6_wcomb_387 : testOdd (walkStepPred 6 10 7 645183 1248000) 15 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_146 gap19_6_wodd_382

theorem gap19_6_wcomb_388 : testOdd (walkStepPred 6 10 7 645183 1248000) 18 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_387 gap19_6_wodd_383

theorem gap19_6_wcomb_389 : testOdd (walkStepPred 6 10 7 645183 1248000) 21 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_388 gap19_6_wodd_384

theorem gap19_6_wcomb_390 : testOdd (walkStepPred 6 10 7 645183 1248000) 63 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_389 gap19_6_wodd_385

theorem gap19_6_wcomb_391 : testOdd (walkStepPred 6 10 7 645183 1248000) 78 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_390 gap19_6_wodd_386

theorem gap19_6_wtop_145 : walk 6 11 7 (case19.p+2) 645183 1248000 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_391

theorem gap19_6_GL2h1_144 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 645183 || (gapBody case19 6) 645183 1248000) = true :=
  or_right_true (or_right_true gap19_6_wtop_145)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL2h2_392_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 645183 1248000 62400 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL2h2_392 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 645183 1248000 62400 = true := gap19_6_GL2h2_392_pl.down

theorem gap19_6_GL2_143 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 30 33957 62400 62400 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_144 gap19_6_GL2h2_392

theorem gap19_6_GL1h1_142 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 33957 || (gapP case19 6) 33957 62400) = true :=
  or_right_true gap19_6_GL2_143

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL1h2_393_pl : PLift (powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 29 33957 62400 5200 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL1h2_393 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 29 33957 62400 5200 = true := gap19_6_GL1h2_393_pl.down

theorem gap19_6_GL1_141 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 30 3087 5200 5200 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL1h1_142 gap19_6_GL1h2_393

theorem gap19_6_GL0h1_140 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 3087 || (gap11 case19 6) 3087 5200) = true :=
  or_right_true gap19_6_GL1_141

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_401_pl : PLift (testOdd (walkStepPred 6 10 7 4516281 8739120) 5 31 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_401 : testOdd (walkStepPred 6 10 7 4516281 8739120) 5 31 = true := gap19_6_wodd_401_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_402_pl : PLift (testOdd (walkStepPred 6 10 7 4516281 8739120) 13 41 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_402 : testOdd (walkStepPred 6 10 7 4516281 8739120) 13 41 = true := gap19_6_wodd_402_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_wodd_403_pl : PLift (testOdd (walkStepPred 6 10 7 4516281 8739120) 60 67 = true) := ⟨by decide +kernel⟩
theorem gap19_6_wodd_403 : testOdd (walkStepPred 6 10 7 4516281 8739120) 60 67 = true := gap19_6_wodd_403_pl.down

theorem gap19_6_wcomb_404 : testOdd (walkStepPred 6 10 7 4516281 8739120) 18 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wodd_401 gap19_6_wodd_402

theorem gap19_6_wcomb_405 : testOdd (walkStepPred 6 10 7 4516281 8739120) 78 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap19_6_wcomb_404 gap19_6_wodd_403

theorem gap19_6_wtop_400 : walk 6 11 7 (case19.p+2) 4516281 8739120 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19_6_wcomb_405

theorem gap19_6_GL2h1_399 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 4516281 || (gapBody case19 6) 4516281 8739120) = true :=
  or_right_true (or_right_true gap19_6_wtop_400)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL2h2_406_pl : PLift (powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 4516281 8739120 436956 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL2h2_406 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 29 4516281 8739120 436956 = true := gap19_6_GL2h2_406_pl.down

theorem gap19_6_GL2_398 : powLoop case19.p ((10^21-1)/(case19.p^7)+1) (gapBody case19 6) 30 237699 436956 436956 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL2h1_399 gap19_6_GL2h2_406

theorem gap19_6_GL1h1_397 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 237699 || (gapP case19 6) 237699 436956) = true :=
  or_right_true gap19_6_GL2_398

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL1h2_407_pl : PLift (powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 29 237699 436956 36413 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL1h2_407 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 29 237699 436956 36413 = true := gap19_6_GL1h2_407_pl.down

theorem gap19_6_GL1_396 : powLoop 11 ((10^21-1)/(case19.p^7)+1) (gapP case19 6) 30 21609 36413 36413 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL1h1_397 gap19_6_GL1h2_407

theorem gap19_6_GL0h1_395 : (Nat.ble ((10^21-1)/(case19.p^7)+1) 21609 || (gap11 case19 6) 21609 36413) = true :=
  or_right_true gap19_6_GL1_396

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap19_6_GL0h2_408_pl : PLift (powLoop 7 ((10^21-1)/(case19.p^7)+1) (gap11 case19 6) 26 21609 36413 13 = true) := ⟨by decide +kernel⟩
theorem gap19_6_GL0h2_408 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (gap11 case19 6) 26 21609 36413 13 = true := gap19_6_GL0h2_408_pl.down

theorem gap19_6_GL0h2_394 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (gap11 case19 6) 27 3087 5200 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL0h1_395 gap19_6_GL0h2_408

theorem gap19_6_GL0h2_139 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (gap11 case19 6) 28 441 741 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL0h1_140 gap19_6_GL0h2_394

theorem gap19_6_GL0h2_137 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (gap11 case19 6) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL0h1_138 gap19_6_GL0h2_139

theorem gap19_6_gtop_1 : powLoop 7 ((10^21-1)/(case19.p^7)+1) (gap11 case19 6) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap19_6_GL0h1_2 gap19_6_GL0h2_137

theorem gap19_6 : scanGap case19 6 = true := gap19_6_gtop_1

theorem scan19 : ScanOK case19 := ⟨boot19, fun z hz => by
  simp only [case19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact gap19_2
  · exact gap19_5
  · exact gap19_6
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed19, scan19⟩, by simp⟩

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

end OMA.NineSevenElevenSieve

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro b q h3eq h5b hcard h7b h11b hnd13 hnd17 hd19 hb hq _hq3 hcop largest _n bound odd abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  exact OMA.NineSevenElevenSieve.filtered abundant (OMA.NineSevenElevenSieve.represent OMA.NineSevenElevenSieve.verified
    b q hb hq hcop largest h3eq h5b h7b h11b hnd13 hnd17 hd19 bound odd abundant primitive hcard)
