import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4: v_3(b)<=1, 5∤b, 7∣b, 11∣b, 13∣b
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
namespace OMA.ThreeSevenElevenThirteen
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

theorem primeCoordinates_3003 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: (13, n.factorization 13) :: xs ∧
      ∀ x ∈ xs, 17 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  have hp13 : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  let t4 := t3.erase 13
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have h13t3 : 13 ∈ t3 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp13⟩⟩⟩
  have ht4 (p : ℕ) (hp' : p ∈ t4) : 17 ≤ p := by
    obtain ⟨hne13, hm3⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hm3
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hne15 : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo13 : ∀ p ∈ t4, 13 ≤ p := fun p hp' => (by decide : 13 ≤ 17).trans (ht4 p hp')
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := by
    intro p hp'; by_cases h : p = 13; · omega
    exact (by decide : 11 ≤ 17).trans (ht4 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo7 : ∀ p ∈ t2, 7 ≤ p := by
    intro p hp'; by_cases h : p = 11; · omega
    exact (by decide : 7 ≤ 11).trans (hlo11 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo3 : ∀ p ∈ t1, 3 ≤ p := by
    intro p hp'; by_cases h : p = 7; · omega
    exact (by decide : 3 ≤ 7).trans (hlo7 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  refine ⟨t4.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp3, Finset.sort_insert (· ≤ ·) hlo3 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h7t1, Finset.sort_insert (· ≤ ·) hlo7 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h11t2, Finset.sort_insert (· ≤ ·) hlo11 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h13t3, Finset.sort_insert (· ≤ ·) hlo13 (Finset.notMem_erase _ _)]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ht4 p ((Finset.mem_sort (· ≤ ·)).mp hp)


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

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (!(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 13365 m && (Nat.ble (s+1152) (2*m) || Nat.ble (48 * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.p+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers 13 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    bootstrap 8 (C.p+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/C.p+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers 13 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/C.p+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers 13 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s) 29 (3*7) (4*7 + 4) 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.p+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers 13 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.p+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.p+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers 13 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.p+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.p+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers 13 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.p+2) m s) 29 (3*7) (4*7 + 4) 4

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true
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

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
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
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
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
    (h : m<220000000000) : 13365 ≤ m ∧ (s+1152≤2*m ∨ 48 * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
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
def Case.base (C : Case) := 3003*C.p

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
  lower : 17 ≤ C.p
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,13,C.p], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.p+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,13,C.p], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (17 ≤ C.p) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,13,C.p], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.p+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,13,C.p], bankOK ((L++D).take 12) C.base p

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
    (mem : p ∈ [7,11,13,C.p]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (pl : C.p+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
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

def case17 : Case := ⟨17,[2, 5, 6, 9, 26]⟩
def case19 : Case := ⟨19,[2, 5, 6, 9]⟩
def case23 : Case := ⟨23,[2, 5, 6, 9]⟩
def case29 : Case := ⟨29,[2, 5, 6, 9, 26]⟩
def case31 : Case := ⟨31,[2, 5, 6, 9, 26, 30]⟩
def case37 : Case := ⟨37,[2, 5, 6, 9, 26, 30]⟩
def case41 : Case := ⟨41,[2, 5, 6, 9, 26, 30]⟩
def case43 : Case := ⟨43,[2, 5, 6, 9, 26, 30]⟩
def case47 : Case := ⟨47,[2, 5, 6, 9, 26, 30]⟩
def case53 : Case := ⟨53,[2, 5, 6, 9, 26, 30]⟩
def case59 : Case := ⟨59,[2, 5, 6, 9, 26, 30]⟩
def case61 : Case := ⟨61,[2, 5, 6, 9, 26, 30]⟩
def case67 : Case := ⟨67,[2, 5, 6, 9, 26, 30]⟩
def case71 : Case := ⟨71,[2, 5, 6, 9, 26, 30]⟩
def case73 : Case := ⟨73,[2, 5, 6, 9, 26, 30]⟩
def case79 : Case := ⟨79,[2, 5, 6, 9, 26, 30]⟩
def case83 : Case := ⟨83,[2, 5, 6, 9, 26, 30]⟩
def case89 : Case := ⟨89,[2, 5, 6, 9, 26, 30]⟩
def casesList := [case17, case19, case23, case29, case31, case37, case41, case43, case47, case53, case59, case61, case67, case71, case73, case79, case83, case89]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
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
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.p+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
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
def possibleP (a c : ℕ) := ∃ r ∈ List.range 11, 1 ≤ r ∧
    3003*a*pMin c r < 10^21 ∧
    1080*((a-1)*pDen c r) < 1001*(a*pNum c r)

instance (a c : ℕ) : Decidable (possibleP a c) := by unfold possibleP; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p i : ℕ} {xs : Coordinates}
    (pp : p.Prime) (ip : 0 < i)
    (len : 1 ≤ xs.length) (lu : xs.length < 11)
    (pos : 0 < number ((p,i)::xs))
    (cap : 3003*number ((p,i)::xs) < 10^21)
    (hi : 1080*number ((p,i)::xs) < 1001*divisorSum ((p,i)::xs))
    {a c : ℕ} (ap : 1 < a) (ac : 1 < c)
    (pl : a ≤ p) (fit : TailFits c xs) : possibleP a c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 3003*(p^i*number xs) < 10^21 at cap
    have h1 : a*pMin c xs.length ≤ p^i*number xs :=
      Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)
    have h2 : 3003*a*pMin c xs.length = 3003*(a*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 3003 h1).trans_lt cap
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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem candidates : ∀ p ∈ List.range 96, 17 ≤ p → p.Prime →
    possibleP p (p+2) → ∃ C ∈ casesList, p = C.p := by decide +kernel

theorem chooseCase {p : ℕ} (pl : 17 ≤ p) (pp : p.Prime)
    (poss : ∀ a c : ℕ, 1<a → 1<c → a ≤ p → c ≤ p+2 → possibleP a c) :
    ∃ C ∈ casesList, p = C.p := by
  have pu : p < 96 := by
    by_contra! bad
    exact (by decide +kernel : ¬possibleP 96 98) (poss 96 98 (by decide) (by decide) bad (by omega))
  exact candidates p (List.mem_range.mpr pu) pl pp (poss p (p+2) (by omega) (by omega) le_rfl le_rfl)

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
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) (h13 : 0 < (b*q).factorization 13) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: (13, (b*q).factorization 13) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    let a13 := n.factorization 13
    n = 3 * 7^a7 * 11^a11 * 13^a13 * number xs ∧
    0 < number xs ∧ 3003 * number xs < 10^21 ∧ 1080 * number xs < 1001 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * powerSum 13 a13 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11 a13
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 7^a7 * 11^a11 * 13^a13 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons, number_cons] at h
    change 3^1 * (7^a7 * (11^a11 * (13^a13 * number xs))) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * powerSum 13 a13 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 1 * (powerSum 7 a7 * (powerSum 11 a11 * (powerSum 13 a13 * divisorSum xs))) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 1 = 4 by decide] at h
    linarith
  have abundant : 2 * (3 * 7^a7 * 11^a11 * 13^a13 * number xs) <
      4 * powerSum 7 a7 * powerSum 11 a11 * powerSum 13 a13 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have h13p : 13 ≤ 13^a13 := Nat.le_self_pow h13.ne' 13
  have cap : 3003 * number xs < 10^21 := by
    have hle : 3003 ≤ 3 * 7^a7 * 11^a11 * 13^a13 := calc 3003 = 3 * 7 * 11 * 13 := by decide
      _ ≤ 3 * 7^a7 * 11^a11 * 13^a13 := by gcongr
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 1080 * number xs < 1001 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have g13 : 12 * powerSum 13 a13 < 13 * 13^a13 := powerSum_lt_lim 13 a13 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) * (12 * powerSum 13 a13) ≤
        (7 * 7^a7) * (11 * 11^a11) * (13 * 13^a13) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 720)
    have h1 : 720 * (4 * powerSum 7 a7 * powerSum 11 a11 * powerSum 13 a13 * divisorSum xs) =
        4 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11) * (12 * powerSum 13 a13)) * divisorSum xs := by ring
    have h2 : 4 * ((7 * 7^a7) * (11 * 11^a11) * (13 * 13^a13)) * divisorSum xs =
        (4 * 7^a7 * 11^a11 * 13^a13) * (1001 * divisorSum xs) := by ring
    have h3' : 720 * (2 * (3 * 7^a7 * 11^a11 * 13^a13 * number xs)) =
        (4 * 7^a7 * 11^a11 * 13^a13) * (1080 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 4 gprod)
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

theorem first_lift {C : Case} {a7 a11 a13 i : ℕ} (hm : Seeded C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (h13 : 0 < a13) (ip : 0 < i) :
    Scaled C (3*7^a7*11^a11*13^a13*C.p^i) := by
  have bp : 0 < C.base := Nat.mul_pos (by decide) pp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have s13 := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    (by decide : Nat.Prime 13) (small_reserve hm (by decide) (by simp)) (a13-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) (by positivity)) s13
    pp (small_reserve hm pp (by simp)) (i-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have e13 : 13^a13 = 13*13^(a13-1) := by rw [← pow_succ', show a13-1+1=a13 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  rw [e7, e11, e13, ep]
  unfold Case.base at sp
  convert sp using 1
  ring

theorem scan_extract {C : Case} {a7 a11 a13 i : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (h13 : 0 < a13) (ip : 0 < i)
    (lt : 3*7^a7*11^a11*13^a13*C.p^i*C.p < 10^21) :
    let m := 3*7^a7*11^a11*13^a13*C.p^i
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum 13 a13*powerSum C.p i
    bootstrap 8 (C.p+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 (C.p+2) m s = true := by
  have pl := hm.lower
  have cap : (10^21-1)/C.p+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.p; omega
  have small : 3*7^a7*11^a11*13^a13*C.p^i < (10^21-1)/C.p+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.p)).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have p13 : 0 < 13^a13 := by positivity
  have pp : 0 < C.p^i := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 p13) pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p13 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) b₀
  have b₂ := powers_sound (by decide : 5 ≤ 13) h13 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) b₁
  have b₃ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small b₂
  refine ⟨b₃, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 p13) pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p13 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) g₀
  have g₂ := powers_sound (by decide : 5 ≤ 13) h13 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) g₁
  have x := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small g₂
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 a13 i t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (h13 : 0 < a13) (ip : 0 < i)
    (fit : TailFits (C.p+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (3*7^a7*11^a11*13^a13*C.p^i*number ((t,e)::xs))) :
    let m := 3*7^a7*11^a11*13^a13*C.p^i
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum 13 a13*powerSum C.p i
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
    have h₃ := h.extend (j:=1) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have h₁₃ := h₁₁.extend (j:=a13) (by decide : 11+2 ≤ 13) (by decide : Nat.Prime 13)
    have hp := h₁₃.extend (j:=i) (by omega : 13+2 ≤ C.p) pp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hp
  have cap : m*C.p < 10^21 := by
    have lb := fit.1
    have pc : C.p ≤ number ((t,e)::xs) :=
      (by omega : C.p ≤ t).trans ((Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 h13 ip cap
  have init := first_lift hm pp h7 h11 h13 ip
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have v13 : 13 ≤ 13^a13 := Nat.le_self_pow h13.ne' 13
    have vp : 17 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have h : 51051 ≤ m := by
      dsimp only [m]
      calc 51051 = 3 * 7 * 11 * 13 * 17 := by decide
        _ ≤ 3 * 7^a7 * 11^a11 * 13^a13 * C.p^i := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 4*7 ≤ 4*powerSum 7 a7 := Nat.mul_le_mul_left 4 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 4*7*11 ≤ 4*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 : 4*7*11*13 ≤ 4*powerSum 7 a7*powerSum 11 a11*powerSum 13 a13 :=
      Nat.mul_le_mul p2 ((Nat.le_self_pow h13.ne' 13).trans (pow_le_sum _ _))
    have p4 := Nat.le_mul_of_pos_right (4*powerSum 7 a7*powerSum 11 a11*powerSum 13 a13) (sPos pp.pos i)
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
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep (by omega) lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p t i e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) (h13 : 0 < (b*q).factorization 13)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(13, (b*q).factorization 13)::(p,i)::(t,e)::xs)
    (fit : TailFits 17 ((p,i)::(t,e)::xs)) (rep : LastSingle ((t,e)::xs)) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 h13 coords
  have lu : xs.length+1 < 11 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 12 ≤ ((p,i)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 17) ld).trans ub
    have h3003 := Nat.mul_le_mul_left 3003 h
    have hbig : 10^21 ≤ 3003 * pMin 17 12 := by decide +kernel
    omega
  obtain ⟨pl, _, pp, _, ip, tl⟩ := fit
  have poss : ∀ a' c' : ℕ, 1 < a' → 1 < c' → a' ≤ p → c' ≤ p+2 → possibleP a' c' := by
    intro d g hd hg dp gt
    exact window (xs:=(t,e)::xs) pp ip (by simp) lu positive cap high hd hg dp ⟨gt.trans tl.1, tl.2⟩
  obtain ⟨C, mem, rfl⟩ := chooseCase pl pp poss
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3*7^(n.factorization 7)*11^(n.factorization 11)*13^(n.factorization 13)*C.p^i*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp h7 h11 h13 ip tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3le : b.factorization 3 ≤ 1) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (h13b : 13 ∣ b)
    (h3n : 3 ∣ b*q)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h13mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13b, bp⟩
  have hq13 : 13 < q := largest 13 h13mem
  have h3b : 3 ∣ b := by
    rcases Nat.prime_three.dvd_mul.mp h3n with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h3eq_b : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; omega
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  have h13n : 13 ∣ n := dvd_mul_of_dvd_left h13b _
  obtain ⟨xs, coords, h17⟩ := primeCoordinates_3003 odd h3n h5n h7n h11n h13n
  have h3eq' : n.factorization 3 = 1 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq_b
  have h7pos : 0 < n.factorization 7 := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization np.ne').mp h7n
  have h11pos : 0 < n.factorization 11 := ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization np.ne').mp h11n
  have h13pos : 0 < n.factorization 13 := ((show Nat.Prime 13 by decide).dvd_iff_one_le_factorization np.ne').mp h13n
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
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; change q = 13 at this; omega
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
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2).2).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 17 xs := tailFits_of_sorted (by decide) h17 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  obtain ⟨_, _, _, high, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos h13pos coords
  cases xs with
  | nil => simp at qmem
  | cons x1 xs1 =>
    obtain ⟨p, i⟩ := x1
    cases xs1 with
    | nil =>
      exfalso
      obtain ⟨hp17, _, ppr, _, _, _⟩ := tail
      have hlim := powerSum_lt_lim p i ppr.one_lt
      change 1080 * (p^i * 1) < 1001 * (powerSum p i * 1) at high
      simp only [mul_one] at high
      have : 16 * powerSum p i < 17 * p^i := Nat.lt_of_mul_lt_mul_left (a := p - 1) (by
        have hp1 : 16 * p ≤ 17 * (p - 1) := by omega
        calc (p - 1) * (16 * powerSum p i) = 16 * ((p - 1) * powerSum p i) := by ring
          _ < 16 * (p * p^i) := Nat.mul_lt_mul_of_pos_left hlim (by decide)
          _ = (16 * p) * p^i := by ring
          _ ≤ (17 * (p - 1)) * p^i := Nat.mul_le_mul_right _ hp1
          _ = (p - 1) * (17 * p^i) := by ring)
      omega
    | cons x2 xs2 =>
      obtain ⟨t, e⟩ := x2
      exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos h13pos bound odd abundant primitive coords tail single

set_option maxHeartbeats 40000000 in
theorem seed17 : Seeded case17 :=
  start (g:=26) (k:=79) (n:=12812) (last:=33)
    (L:=[1, 3, 7, 11, 13, 17, 21, 33]) (D:=[39, 51, 77, 91, 119, 143, 187, 221, 231, 273, 357, 429, 561, 663, 1001, 1309, 1547, 2431, 3003]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed19 : Seeded case19 :=
  start (g:=9) (k:=44) (n:=18096) (last:=19)
    (L:=[1, 3, 7, 11, 13, 19]) (D:=[21, 33, 39, 57, 77, 91, 133, 143, 209, 231, 247, 273, 399, 429, 627, 741, 1001, 1463, 1729, 2717, 3003, 4389]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed23 : Seeded case23 :=
  start (g:=9) (k:=69) (n:=20776) (last:=23)
    (L:=[1, 3, 7, 11, 13, 21, 23]) (D:=[33, 39, 69, 77, 91, 143, 161, 231, 253, 273, 299, 429, 483, 759, 897, 1001, 1771, 2093, 3003, 3289, 5313]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed29 : Seeded case29 :=
  start (g:=26) (k:=130) (n:=24779) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 29, 33, 39]) (D:=[77, 87, 91, 143, 203, 231, 273, 319, 377, 429, 609, 957, 1001, 1131, 2233, 2639, 3003, 4147, 6699]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed31 : Seeded case31 :=
  start (g:=30) (k:=89) (n:=26115) (last:=33)
    (L:=[1, 3, 7, 11, 13, 21, 31, 33]) (D:=[39, 77, 91, 93, 143, 217, 231, 273, 341, 403, 429, 651, 1001, 1023, 1209, 2387, 2821, 3003, 4433, 7161]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed37 : Seeded case37 :=
  start (g:=30) (k:=134) (n:=30135) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 37, 39]) (D:=[77, 91, 111, 143, 231, 259, 273, 407, 429, 481, 777, 1001, 1221, 1443, 2849, 3003, 3367, 5291, 8547]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed41 : Seeded case41 :=
  start (g:=30) (k:=97) (n:=32815) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[41, 77, 91, 123, 143, 231, 273, 287, 429, 451, 533, 861, 1001, 1353, 1599, 3003, 3157, 3731, 5863, 9471]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed43 : Seeded case43 :=
  start (g:=30) (k:=97) (n:=34155) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[43, 77, 91, 129, 143, 231, 273, 301, 429, 473, 559, 903, 1001, 1419, 1677, 3003, 3311, 3913, 6149, 9933]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed47 : Seeded case47 :=
  start (g:=30) (k:=97) (n:=36835) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[47, 77, 91, 141, 143, 231, 273, 329, 429, 517, 611, 987, 1001, 1551, 1833, 3003, 3619, 4277, 6721, 10857]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed53 : Seeded case53 :=
  start (g:=30) (k:=97) (n:=40855) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[53, 77, 91, 143, 159, 231, 273, 371, 429, 583, 689, 1001, 1113, 1749, 2067, 3003, 4081, 4823, 7579, 12243]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed59 : Seeded case59 :=
  start (g:=30) (k:=97) (n:=44875) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[59, 77, 91, 143, 177, 231, 273, 413, 429, 649, 767, 1001, 1239, 1947, 2301, 3003, 4543, 5369, 8437, 13629]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed61 : Seeded case61 :=
  start (g:=30) (k:=97) (n:=46215) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[61, 77, 91, 143, 183, 231, 273, 427, 429, 671, 793, 1001, 1281, 2013, 2379, 3003, 4697, 5551, 8723, 14091]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed67 : Seeded case67 :=
  start (g:=30) (k:=97) (n:=68526) (last:=39)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39]) (D:=[67, 77, 91, 143, 201, 231, 273, 429, 469, 737, 871, 1001, 1407, 2211, 2613, 3003, 5159, 6097, 9581, 15477, 18291]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed71 : Seeded case71 :=
  start (g:=30) (k:=168) (n:=72298) (last:=71)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 71]) (D:=[77, 91, 143, 213, 231, 273, 429, 497, 781, 923, 1001, 1491, 2343, 2769, 3003, 5467, 6461, 10153, 16401, 19383]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed73 : Seeded case73 :=
  start (g:=30) (k:=170) (n:=74184) (last:=73)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 73]) (D:=[77, 91, 143, 219, 231, 273, 429, 511, 803, 949, 1001, 1533, 2409, 2847, 3003, 5621, 6643, 10439, 16863, 19929]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed79 : Seeded case79 :=
  start (g:=30) (k:=174) (n:=79842) (last:=77)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 77]) (D:=[79, 91, 143, 231, 237, 273, 429, 553, 869, 1001, 1027, 1659, 2607, 3003, 3081, 6083, 7189, 11297, 18249, 21567]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed83 : Seeded case83 :=
  start (g:=30) (k:=174) (n:=83614) (last:=77)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 77]) (D:=[83, 91, 143, 231, 249, 273, 429, 581, 913, 1001, 1079, 1743, 2739, 3003, 3237, 6391, 7553, 11869, 19173, 22659]) (by decide +kernel)
set_option maxHeartbeats 40000000 in
theorem seed89 : Seeded case89 :=
  start (g:=30) (k:=174) (n:=89272) (last:=77)
    (L:=[1, 3, 7, 11, 13, 21, 33, 39, 77]) (D:=[89, 91, 143, 231, 267, 273, 429, 623, 979, 1001, 1157, 1869, 2937, 3003, 3471, 6853, 8099, 12727, 20559, 24297]) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot17_1 : scanBoot1 case17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot17_2 : scanBoot2 case17 = true := by decide +kernel

theorem boot17 : scanBoot case17 = true := powers_split boot17_1 boot17_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_2_1 : scanGap1 case17 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_2_2 : scanGap2 case17 2 = true := by decide +kernel

theorem gap17_2 : scanGap case17 2 = true := powers_split gap17_2_1 gap17_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_5_1 : scanGap1 case17 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_5_2 : scanGap2 case17 5 = true := by decide +kernel

theorem gap17_5 : scanGap case17 5 = true := powers_split gap17_5_1 gap17_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_6_1 : scanGap1 case17 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_6_2 : scanGap2 case17 6 = true := by decide +kernel

theorem gap17_6 : scanGap case17 6 = true := powers_split gap17_6_1 gap17_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_9_1 : scanGap1 case17 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_9_2 : scanGap2 case17 9 = true := by decide +kernel

theorem gap17_9 : scanGap case17 9 = true := powers_split gap17_9_1 gap17_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_26_1 : scanGap1 case17 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap17_26_2 : scanGap2 case17 26 = true := by decide +kernel

theorem gap17_26 : scanGap case17 26 = true := powers_split gap17_26_1 gap17_26_2

theorem scan17 : ScanOK case17 := ⟨boot17, fun z hz => by
  simp only [case17, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap17_2
  · exact gap17_5
  · exact gap17_6
  · exact gap17_9
  · exact gap17_26
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot19_1 : scanBoot1 case19 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot19_2 : scanBoot2 case19 = true := by decide +kernel

theorem boot19 : scanBoot case19 = true := powers_split boot19_1 boot19_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_2_1 : scanGap1 case19 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_2_2 : scanGap2 case19 2 = true := by decide +kernel

theorem gap19_2 : scanGap case19 2 = true := powers_split gap19_2_1 gap19_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_5_1 : scanGap1 case19 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_5_2 : scanGap2 case19 5 = true := by decide +kernel

theorem gap19_5 : scanGap case19 5 = true := powers_split gap19_5_1 gap19_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_6_1 : scanGap1 case19 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_6_2 : scanGap2 case19 6 = true := by decide +kernel

theorem gap19_6 : scanGap case19 6 = true := powers_split gap19_6_1 gap19_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_9_1 : scanGap1 case19 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap19_9_2 : scanGap2 case19 9 = true := by decide +kernel

theorem gap19_9 : scanGap case19 9 = true := powers_split gap19_9_1 gap19_9_2

theorem scan19 : ScanOK case19 := ⟨boot19, fun z hz => by
  simp only [case19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap19_2
  · exact gap19_5
  · exact gap19_6
  · exact gap19_9
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot23_1 : scanBoot1 case23 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot23_2 : scanBoot2 case23 = true := by decide +kernel

theorem boot23 : scanBoot case23 = true := powers_split boot23_1 boot23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_2_1 : scanGap1 case23 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_2_2 : scanGap2 case23 2 = true := by decide +kernel

theorem gap23_2 : scanGap case23 2 = true := powers_split gap23_2_1 gap23_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_5_1 : scanGap1 case23 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_5_2 : scanGap2 case23 5 = true := by decide +kernel

theorem gap23_5 : scanGap case23 5 = true := powers_split gap23_5_1 gap23_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_6_1 : scanGap1 case23 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_6_2 : scanGap2 case23 6 = true := by decide +kernel

theorem gap23_6 : scanGap case23 6 = true := powers_split gap23_6_1 gap23_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_9_1 : scanGap1 case23 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap23_9_2 : scanGap2 case23 9 = true := by decide +kernel

theorem gap23_9 : scanGap case23 9 = true := powers_split gap23_9_1 gap23_9_2

theorem scan23 : ScanOK case23 := ⟨boot23, fun z hz => by
  simp only [case23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap23_2
  · exact gap23_5
  · exact gap23_6
  · exact gap23_9
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot29_1 : scanBoot1 case29 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot29_2 : scanBoot2 case29 = true := by decide +kernel

theorem boot29 : scanBoot case29 = true := powers_split boot29_1 boot29_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_2_1 : scanGap1 case29 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_2_2 : scanGap2 case29 2 = true := by decide +kernel

theorem gap29_2 : scanGap case29 2 = true := powers_split gap29_2_1 gap29_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_5_1 : scanGap1 case29 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_5_2 : scanGap2 case29 5 = true := by decide +kernel

theorem gap29_5 : scanGap case29 5 = true := powers_split gap29_5_1 gap29_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_6_1 : scanGap1 case29 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_6_2 : scanGap2 case29 6 = true := by decide +kernel

theorem gap29_6 : scanGap case29 6 = true := powers_split gap29_6_1 gap29_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_9_1 : scanGap1 case29 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_9_2 : scanGap2 case29 9 = true := by decide +kernel

theorem gap29_9 : scanGap case29 9 = true := powers_split gap29_9_1 gap29_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_26_1 : scanGap1 case29 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap29_26_2 : scanGap2 case29 26 = true := by decide +kernel

theorem gap29_26 : scanGap case29 26 = true := powers_split gap29_26_1 gap29_26_2

theorem scan29 : ScanOK case29 := ⟨boot29, fun z hz => by
  simp only [case29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap29_2
  · exact gap29_5
  · exact gap29_6
  · exact gap29_9
  · exact gap29_26
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot31_1 : scanBoot1 case31 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot31_2 : scanBoot2 case31 = true := by decide +kernel

theorem boot31 : scanBoot case31 = true := powers_split boot31_1 boot31_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_2_1 : scanGap1 case31 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_2_2 : scanGap2 case31 2 = true := by decide +kernel

theorem gap31_2 : scanGap case31 2 = true := powers_split gap31_2_1 gap31_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_5_1 : scanGap1 case31 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_5_2 : scanGap2 case31 5 = true := by decide +kernel

theorem gap31_5 : scanGap case31 5 = true := powers_split gap31_5_1 gap31_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_6_1 : scanGap1 case31 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_6_2 : scanGap2 case31 6 = true := by decide +kernel

theorem gap31_6 : scanGap case31 6 = true := powers_split gap31_6_1 gap31_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_9_1 : scanGap1 case31 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_9_2 : scanGap2 case31 9 = true := by decide +kernel

theorem gap31_9 : scanGap case31 9 = true := powers_split gap31_9_1 gap31_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_26_1 : scanGap1 case31 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_26_2 : scanGap2 case31 26 = true := by decide +kernel

theorem gap31_26 : scanGap case31 26 = true := powers_split gap31_26_1 gap31_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_30_1 : scanGap1 case31 30 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap31_30_2 : scanGap2 case31 30 = true := by decide +kernel

theorem gap31_30 : scanGap case31 30 = true := powers_split gap31_30_1 gap31_30_2

theorem scan31 : ScanOK case31 := ⟨boot31, fun z hz => by
  simp only [case31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap31_2
  · exact gap31_5
  · exact gap31_6
  · exact gap31_9
  · exact gap31_26
  · exact gap31_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot37_1 : scanBoot1 case37 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot37_2 : scanBoot2 case37 = true := by decide +kernel

theorem boot37 : scanBoot case37 = true := powers_split boot37_1 boot37_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_2_1 : scanGap1 case37 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_2_2 : scanGap2 case37 2 = true := by decide +kernel

theorem gap37_2 : scanGap case37 2 = true := powers_split gap37_2_1 gap37_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_5_1 : scanGap1 case37 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_5_2 : scanGap2 case37 5 = true := by decide +kernel

theorem gap37_5 : scanGap case37 5 = true := powers_split gap37_5_1 gap37_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_6_1 : scanGap1 case37 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_6_2 : scanGap2 case37 6 = true := by decide +kernel

theorem gap37_6 : scanGap case37 6 = true := powers_split gap37_6_1 gap37_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_9_1 : scanGap1 case37 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_9_2 : scanGap2 case37 9 = true := by decide +kernel

theorem gap37_9 : scanGap case37 9 = true := powers_split gap37_9_1 gap37_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_26_1 : scanGap1 case37 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_26_2 : scanGap2 case37 26 = true := by decide +kernel

theorem gap37_26 : scanGap case37 26 = true := powers_split gap37_26_1 gap37_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_30_1 : scanGap1 case37 30 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap37_30_2 : scanGap2 case37 30 = true := by decide +kernel

theorem gap37_30 : scanGap case37 30 = true := powers_split gap37_30_1 gap37_30_2

theorem scan37 : ScanOK case37 := ⟨boot37, fun z hz => by
  simp only [case37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap37_2
  · exact gap37_5
  · exact gap37_6
  · exact gap37_9
  · exact gap37_26
  · exact gap37_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot41 : scanBoot case41 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap41_2 : scanGap case41 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap41_5 : scanGap case41 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap41_6 : scanGap case41 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap41_9 : scanGap case41 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap41_26 : scanGap case41 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap41_30 : scanGap case41 30 = true := by decide +kernel

theorem scan41 : ScanOK case41 := ⟨boot41, fun z hz => by
  simp only [case41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap41_2
  · exact gap41_5
  · exact gap41_6
  · exact gap41_9
  · exact gap41_26
  · exact gap41_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot43 : scanBoot case43 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap43_2 : scanGap case43 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap43_5 : scanGap case43 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap43_6 : scanGap case43 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap43_9 : scanGap case43 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap43_26 : scanGap case43 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap43_30 : scanGap case43 30 = true := by decide +kernel

theorem scan43 : ScanOK case43 := ⟨boot43, fun z hz => by
  simp only [case43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap43_2
  · exact gap43_5
  · exact gap43_6
  · exact gap43_9
  · exact gap43_26
  · exact gap43_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot47 : scanBoot case47 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap47_2 : scanGap case47 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap47_5 : scanGap case47 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap47_6 : scanGap case47 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap47_9 : scanGap case47 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap47_26 : scanGap case47 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap47_30 : scanGap case47 30 = true := by decide +kernel

theorem scan47 : ScanOK case47 := ⟨boot47, fun z hz => by
  simp only [case47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap47_2
  · exact gap47_5
  · exact gap47_6
  · exact gap47_9
  · exact gap47_26
  · exact gap47_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot53 : scanBoot case53 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap53_2 : scanGap case53 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap53_5 : scanGap case53 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap53_6 : scanGap case53 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap53_9 : scanGap case53 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap53_26 : scanGap case53 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap53_30 : scanGap case53 30 = true := by decide +kernel

theorem scan53 : ScanOK case53 := ⟨boot53, fun z hz => by
  simp only [case53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap53_2
  · exact gap53_5
  · exact gap53_6
  · exact gap53_9
  · exact gap53_26
  · exact gap53_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot59 : scanBoot case59 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap59_2 : scanGap case59 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap59_5 : scanGap case59 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap59_6 : scanGap case59 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap59_9 : scanGap case59 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap59_26 : scanGap case59 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap59_30 : scanGap case59 30 = true := by decide +kernel

theorem scan59 : ScanOK case59 := ⟨boot59, fun z hz => by
  simp only [case59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap59_2
  · exact gap59_5
  · exact gap59_6
  · exact gap59_9
  · exact gap59_26
  · exact gap59_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot61 : scanBoot case61 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap61_2 : scanGap case61 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap61_5 : scanGap case61 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap61_6 : scanGap case61 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap61_9 : scanGap case61 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap61_26 : scanGap case61 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap61_30 : scanGap case61 30 = true := by decide +kernel

theorem scan61 : ScanOK case61 := ⟨boot61, fun z hz => by
  simp only [case61, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap61_2
  · exact gap61_5
  · exact gap61_6
  · exact gap61_9
  · exact gap61_26
  · exact gap61_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot67 : scanBoot case67 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap67_2 : scanGap case67 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap67_5 : scanGap case67 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap67_6 : scanGap case67 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap67_9 : scanGap case67 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap67_26 : scanGap case67 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap67_30 : scanGap case67 30 = true := by decide +kernel

theorem scan67 : ScanOK case67 := ⟨boot67, fun z hz => by
  simp only [case67, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap67_2
  · exact gap67_5
  · exact gap67_6
  · exact gap67_9
  · exact gap67_26
  · exact gap67_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot71 : scanBoot case71 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap71_2 : scanGap case71 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap71_5 : scanGap case71 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap71_6 : scanGap case71 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap71_9 : scanGap case71 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap71_26 : scanGap case71 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap71_30 : scanGap case71 30 = true := by decide +kernel

theorem scan71 : ScanOK case71 := ⟨boot71, fun z hz => by
  simp only [case71, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap71_2
  · exact gap71_5
  · exact gap71_6
  · exact gap71_9
  · exact gap71_26
  · exact gap71_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot73 : scanBoot case73 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap73_2 : scanGap case73 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap73_5 : scanGap case73 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap73_6 : scanGap case73 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap73_9 : scanGap case73 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap73_26 : scanGap case73 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap73_30 : scanGap case73 30 = true := by decide +kernel

theorem scan73 : ScanOK case73 := ⟨boot73, fun z hz => by
  simp only [case73, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap73_2
  · exact gap73_5
  · exact gap73_6
  · exact gap73_9
  · exact gap73_26
  · exact gap73_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot79 : scanBoot case79 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap79_2 : scanGap case79 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap79_5 : scanGap case79 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap79_6 : scanGap case79 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap79_9 : scanGap case79 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap79_26 : scanGap case79 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap79_30 : scanGap case79 30 = true := by decide +kernel

theorem scan79 : ScanOK case79 := ⟨boot79, fun z hz => by
  simp only [case79, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap79_2
  · exact gap79_5
  · exact gap79_6
  · exact gap79_9
  · exact gap79_26
  · exact gap79_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot83 : scanBoot case83 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap83_2 : scanGap case83 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap83_5 : scanGap case83 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap83_6 : scanGap case83 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap83_9 : scanGap case83 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap83_26 : scanGap case83 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap83_30 : scanGap case83 30 = true := by decide +kernel

theorem scan83 : ScanOK case83 := ⟨boot83, fun z hz => by
  simp only [case83, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap83_2
  · exact gap83_5
  · exact gap83_6
  · exact gap83_9
  · exact gap83_26
  · exact gap83_30
⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem boot89 : scanBoot case89 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap89_2 : scanGap case89 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap89_5 : scanGap case89 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap89_6 : scanGap case89 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap89_9 : scanGap case89 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap89_26 : scanGap case89 26 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem gap89_30 : scanGap case89 30 = true := by decide +kernel

theorem scan89 : ScanOK case89 := ⟨boot89, fun z hz => by
  simp only [case89, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap89_2
  · exact gap89_5
  · exact gap89_6
  · exact gap89_9
  · exact gap89_26
  · exact gap89_30
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨    ⟨seed17,scan17⟩,
    ⟨seed19,scan19⟩,
    ⟨seed23,scan23⟩,
    ⟨seed29,scan29⟩,
    ⟨seed31,scan31⟩,
    ⟨seed37,scan37⟩,
    ⟨seed41,scan41⟩,
    ⟨seed43,scan43⟩,
    ⟨seed47,scan47⟩,
    ⟨seed53,scan53⟩,
    ⟨seed59,scan59⟩,
    ⟨seed61,scan61⟩,
    ⟨seed67,scan67⟩,
    ⟨seed71,scan71⟩,
    ⟨seed73,scan73⟩,
    ⟨seed79,scan79⟩,
    ⟨seed83,scan83⟩,
    ⟨seed89,scan89⟩, by simp⟩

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

end OMA.ThreeSevenElevenThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro b q h3le h5b h7b h11b h13b hb hq _hq3 hcop largest _n bound odd abundant primitive h3n _many _E _P _R _G _gap _dvd _pos _cover
  exact OMA.ThreeSevenElevenThirteen.filtered abundant (OMA.ThreeSevenElevenThirteen.represent OMA.ThreeSevenElevenThirteen.verified
    b q hb hq hcop largest h3le h5b h7b h11b h13b h3n bound odd abundant primitive)
