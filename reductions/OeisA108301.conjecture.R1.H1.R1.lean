import OMAReductions.R_OeisA108301_conjecture_R1
import Mathlib

-- Reduction OeisA108301.conjecture.R1.H1.R1 of step OeisA108301.conjecture.R1.H1
-- Credit: @MonMothma1ABY

/-
A count of prime digit sums via two independent finite estimates.

Source problem by Jason Earls, https://oeis.org/A108301. Parent reduction by
@UCHAkerman. Thanks to @rongou for the earlier growth argument in the parent
notes and to @perturbedmuffin for initial computations. The descent below uses
David G. Radcliffe, Digital Sums of Powers, Factorials, and Least Common Multiples,
section 2, https://radcliffe.dev/pdf/digital_sums.pdf. Taking blocks near 31e/103
gives a lower bound of 7 + floor(15n/26) for n at least 2.

Write A for the sum of decimal digits and U for its elementary upper bound.
S k is inclusion-exclusion on primes with k-th power at most U. Telescoping the
decimal carries turns each test into a congruence using floors with powers of 5.
H1 asks for two cubic survivors with at most one loss from the quartic sieve.

A composite cubic survivor factors as p q with p < q < p². The mod 9 constraint
fixes the parity of a possible index and forces p + q to be divisible by 3.
The growth bound makes it possible to sum over a finite inverse image at each
product. The von Mangoldt weight is at least one for each such prime pair.
H2 is an upper estimate against the quartic count on an independent prefix.

The lemma lower_count bounds the actual number of primes on every prefix.
The loss from the quartic sieve is monotone, so a larger endpoint for H1
also works for the comparison at the earlier endpoint in H2. The first six
terms after index 11 are handled by a divide-and-conquer kernel computation.
The lemmas lower_of_counts and upper_of_counts give purely integer sufficient
conditions for the two open estimates. Neither estimate is assumed proved.
-/

open Finset

namespace OMA.R_OeisA108301_conjecture_R1_H1_R1

/-- A lower bound with a loss of at most one on passing from fourth roots to cube roots. -/
def H1 : Prop :=
  let U := fun n : ℕ => 3*2^n+10
  let V := fun n : ℕ => ∑ j ∈ range (2^n/3), 2^(2^n-(j+1))/5^(j+1)
  let S := fun k n : ℕ =>
    ∑ s ∈ ((Nat.primesLE (U n)).filter (fun p => p^k ≤ U n)).powerset,
      if 9*V n ≡ 2^2^n+1 [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0
  ∃ N : ℕ, 2 ≤ (∑ n ∈ Icc 18 N, S 3 n) ∧ (∑ n ∈ Icc 18 N, (S 4 n - S 3 n)) ≤ 1

/-- A finite upper estimate on a bilinear sum over the middle third in log scale. -/
def H2 : Prop :=
  let U := fun n : ℕ => 3*2^n+10
  let idx := fun x j : ℕ => 2*j + if x%9=8 then 0 else 1
  let H := fun N x : ℕ =>
    ((range x).filter (fun j =>
      12 ≤ idx x j ∧ idx x j ≤ N ∧ (Nat.digits 10 (2^2^(idx x j)+1)).sum = x)).card
  let W := fun p q : ℕ =>
    9 * (ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q) /
      (2 * (Real.log (p*q : ℕ))^2)
  let B := fun N : ℕ => ∑ p ∈ Icc 1 (U N), ∑ q ∈ Icc 1 (U N) with
      p*q ≤ U N ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0, (H N (p*q):ℝ) * W p q
  let A := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum
  ∃ M : ℕ, B M < 2 ∧ B M + 1 < ∑ n ∈ Icc 12 M,
    if U n < (A n).minFac^4 then (1:ℝ) else 0

lemma digit_step (m : ℕ) :
    (Nat.digits 10 m).sum = m % 10 + (Nat.digits 10 (m / 10)).sum := by
  by_cases h : m = 0
  · simp [h]
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero h),List.sum_cons]

lemma digit_split (m k : ℕ) :
    (Nat.digits 10 m).sum =
      (Nat.digits 10 (m % 10^k)).sum + (Nat.digits 10 (m / 10^k)).sum := by
  induction k generalizing m with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ',digit_step m,digit_step (m % (10 * 10^k)),Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,← Nat.div_div_eq_div_mul,add_assoc,← ih]

lemma no_carry {x : ℕ} (hx : 2 ∣ x) :
    (Nat.digits 10 (x+1)).sum = (Nat.digits 10 x).sum + 1 := by
  have h : (x+1)/10 = x/10 := by omega
  rw [digit_step (x+1),digit_step x,h]
  omega

lemma prefix_index {e x : ℕ} (he : 2 ≤ e) (hx : 2^e ∣ x) (h6 : x%10=6) :
    ∃ k : ℕ, 1 ≤ k ∧ k < e ∧ 31*(e+2) ≤ 103*(k+2) ∧ 10^k ≤ x := by
  let k := max 1 (31*e/103)
  have hge : 1 ≤ k := le_max_left _ _
  have hle : 31*e/103 ≤ k := le_max_right _ _
  have hk : k < e := by unfold k; omega
  refine ⟨k,hge,hk,by omega,?_⟩
  by_cases h : k = 1
  · have h4 : 4 ∣ x := dvd_trans (pow_dvd_pow 2 he) hx
    rw [h,pow_one]
    omega
  have ek : 103*k ≤ 31*e := by unfold k at *; omega
  refine le_trans ?_ (Nat.le_of_dvd (by omega) hx)
  apply (Nat.pow_le_pow_iff_left (by decide : 31 ≠ 0)).mp
  calc
    (10^k)^31 = (10^31)^k := Nat.pow_right_comm _ _ _
    _ ≤ (2^103)^k := Nat.pow_le_pow_left (by decide) _
    _ = 2^(103*k) := (pow_mul _ _ _).symm
    _ ≤ 2^(31*e) := Nat.pow_le_pow_right (by decide) ek
    _ = (2^e)^31 := by rw [mul_comm,pow_mul]

lemma cut_decreases {k x e : ℕ} (hk : 1 ≤ k) (hke : k < e) (hh : 10^k ≤ x)
    (hx : 2^e ∣ x) (h6 : x%10=6) :
    2^k ∣ x%10^k ∧ (x%10^k)%10=6 ∧
      (Nat.digits 10 (x%10^k)).sum + 1 ≤ (Nat.digits 10 x).sum := by
  have hd : 2^k ∣ 10^k := pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _
  have hm : 2^k ∣ x := dvd_trans (pow_dvd_pow 2 hke.le) hx
  refine ⟨(Nat.dvd_mod_iff hd).mpr hm,?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),h6]
  · rw [digit_split x k]
    have pos := Nat.div_pos hh (by positivity)
    have hsum : ∀ n : ℕ, 0 < n → 0 < (Nat.digits 10 n).sum := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [digit_step]
        by_cases h : n/10=0
        · omega
        have ht := ih (n/10) (Nat.div_lt_self hn (by decide)) (by omega)
        omega
    exact Nat.add_le_add_left (hsum _ pos) _

lemma descent {e x : ℕ} (he : 1 ≤ e) (hx : 2^e ∣ x) (h6 : x%10=6) :
    (e:ℚ)+2 < (103/31 : ℚ)^((Nat.digits 10 x).sum-5) := by
  induction e using Nat.strong_induction_on generalizing x with
  | h e ih =>
    have lo (z : ℕ) (hz : z%10=6) : 6 ≤ (Nat.digits 10 z).sum := by
      rw [digit_step,hz]
      omega
    have start : (1:ℚ) ≤ 103/31 := by norm_num
    by_cases h : e = 1
    · subst e
      exact lt_of_lt_of_le (by norm_num : ((1:ℕ):ℚ)+2 < (103/31 : ℚ)^1)
        (pow_le_pow_right₀ start (by have := lo x h6; omega))
    obtain ⟨k,hk,hke,ratio,hlt⟩ := prefix_index (by omega : 2 ≤ e) hx h6
    obtain ⟨hk',last,drop⟩ := cut_decreases hk hke hlt hx h6
    have u := ih k hke hk hk' last
    have hr : (31:ℚ)*(e+2) ≤ 103*(k+2) := by exact_mod_cast ratio
    calc
      _ ≤ ((k:ℚ)+2)*(103/31) := by linarith
      _ < (103/31 : ℚ)^((Nat.digits 10 (x%10^k)).sum-5)*(103/31) :=
        mul_lt_mul_of_pos_right u (by norm_num)
      _ ≤ _ := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ start (by have := lo _ last; omega)

lemma last_six (n : ℕ) (hn : 2 ≤ n) : 2^2^n%10=6 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ 2 n,pow_mul,Nat.pow_mod,ih]

lemma growth (n : ℕ) (hn : 2 ≤ n) :
    7 + 15*n/26 ≤ (Nat.digits 10 (2^2^n+1)).sum := by
  let s := (Nat.digits 10 (2^2^n)).sum
  have h := descent (show 1 ≤ 2^n by have := Nat.two_pow_pos n; omega)
    dvd_rfl (last_six n hn)
  have ht : (2:ℚ)^n < (103/31 : ℚ)^(s-5) := by
    push_cast at h
    change (2:ℚ)^n + 2 < (103/31 : ℚ)^(s-5) at h
    linarith
  have less : (2:ℚ)^(15*n) < (2:ℚ)^(26*(s-5)) := by
    rw [mul_comm 15,pow_mul,pow_mul (2:ℚ) 26]
    refine (pow_lt_pow_left₀ ht (by positivity) (by decide : 15 ≠ 0)).trans_le ?_
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have num := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp less
  rw [no_carry (dvd_pow_self 2 (by positivity))]
  unfold s at num
  omega

lemma power_nine (n : ℕ) :
    2^2^(n+1) % 9 = if n % 2 = 0 then 4 else 7 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2 (n+1), pow_mul, Nat.pow_mod, ih]
    split <;> split <;> omega

lemma digit_residue (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (2^2^n + 1)).sum % 9 = if n % 2 = 0 then 8 else 5 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := Nat.modEq_nine_digits_sum (2^2^(m+1)+1)
  rw [← show (2^2^(m+1)+1)%9 = (Nat.digits 10 (2^2^(m+1)+1)).sum % 9 from h,
    Nat.add_mod, power_nine]
  split <;> split <;> omega

lemma residue_basics {x : ℕ} (hx : x%9 = 8 ∨ x%9 = 5) :
    5 ≤ x ∧ x % 3 = 2 ∧ ∀ y : ℕ, y*y ≠ x := by
  refine ⟨by omega,by omega,?_⟩
  rintro y rfl
  have h : y%3 ≤ 2 := by omega
  have u : y*y%3 = 2 := by omega
  rw [Nat.mul_mod] at u
  interval_cases h' : y%3 <;> omega

lemma inverse_interval {n x : ℕ} (hn : 11 < n)
    (he : (Nat.digits 10 (2^2^n+1)).sum = x) :
    15*n < 26*(x-6) ∧ n/2 < x ∧ n%2 = (if x%9 = 8 then 0 else 1) := by
  have h := growth n (by omega)
  have hr := digit_residue n (by omega)
  rw [he] at h hr
  split_ifs at * <;> omega

lemma enough_blocks (e : ℕ) {b : ℕ} (hb : 0 < b) :
    2^e < 10^(b*(e/(3*b)+1)) := by
  let k := b*(e/(3*b)+1)
  have h : e < 3*k := by
    unfold k
    rw [← mul_assoc]
    exact Nat.lt_mul_div_succ e (by positivity)
  calc
    2^e < 2^(3*k) := Nat.pow_lt_pow_right (by decide) h
    _ = (2^3)^k := pow_mul _ _ _
    _ ≤ 10^k := Nat.pow_le_pow_left (by decide) _

lemma decimal_carry (x m : ℕ) :
    (Nat.digits 10 (x % 10^m)).sum + 9 * (∑ j ∈ range m, x / 10^(j+1)) + x/10^m = x := by
  induction m generalizing x with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [sum_range_succ,pow_succ,← Nat.div_div_eq_div_mul,digit_split _ m,
      Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
    have h : (Nat.digits 10 (x/10^m%10)).sum = x/10^m%10 := by
      rw [digit_step,Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 10)),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 10))]
      simp
    rw [h]
    have e := ih x
    omega

lemma power_div (e j : ℕ) : 2^e/10^j = 2^(e-j)/5^j := by
  by_cases h : j ≤ e
  · have he : 2^e = 2^j * 2^(e-j) := by rw [mul_comm,Nat.pow_sub_mul_pow _ h]
    rw [he, show (10:ℕ)^j = 2^j * 5^j by rw [← mul_pow,show 2*5=(10:ℕ) by decide],
      Nat.mul_div_mul_left _ _ (by positivity)]
  · have he : (2:ℕ)^e < 10^j := by
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : e < j))
        (Nat.pow_le_pow_left (by decide) j)
    have hj : 1 < (5:ℕ)^j := Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 5)
    rw [Nat.sub_eq_zero_of_le (by omega : e ≤ j),pow_zero,
      Nat.div_eq_of_lt he,Nat.div_eq_of_lt hj]

lemma floor_total (n : ℕ) :
    (Nat.digits 10 (2^2^n+1)).sum +
      9*(∑ j ∈ range (2^n/3), 2^(2^n-(j+1))/5^(j+1)) = 2^2^n+1 := by
  have lt : 2^2^n < 10^(2^n/3+1) := by
    simpa using enough_blocks (2^n) (show 0 < 1 by decide)
  have h := decimal_carry (2^2^n) (2^n/3+1)
  rw [Nat.mod_eq_of_lt lt,sum_range_succ,Nat.div_eq_of_lt lt,add_zero,add_zero] at h
  simp_rw [power_div] at h
  rw [no_carry (dvd_pow_self 2 (by positivity))]
  omega

lemma test_div {x t y : ℕ} (hx : x + 9*t = y) (d : ℕ) :
    9*t ≡ y [MOD d] ↔ d ∣ x := by
  rw [← hx,add_comm x,← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (9*t))
    simpa using h.symm
  · intro h
    simpa using (h.add_left (9*t)).symm

lemma product_test {x : ℕ} (hx : x ≠ 0) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    (if (∏ p ∈ s, p) ∣ x then (1:ℝ) else 0) =
      ∏ p ∈ s, (if p ∣ x then (1:ℝ) else 0) := by
  by_cases hs : ∀ p ∈ s, p ∣ x
  · have sub : s ⊆ x.primeFactors :=
      fun p h => Nat.mem_primeFactors.mpr ⟨hp p h,hs p h,hx⟩
    have hd : (∏ p ∈ s, p) ∣ x :=
      dvd_trans (prod_dvd_prod_of_subset _ _ id sub) (Nat.prod_primeFactors_dvd x)
    rw [if_pos hd]
    exact (prod_eq_one fun p h => if_pos (hs p h)).symm
  · push Not at hs
    obtain ⟨p,hp',hn⟩ := hs
    have h : ¬ (∏ p ∈ s, p) ∣ x := fun dv => hn (dvd_trans (dvd_prod_of_mem id hp') dv)
    rw [if_neg h]
    exact (prod_eq_zero hp' (if_neg hn)).symm

lemma inclusion_exclusion {x : ℕ} (hx : x ≠ 0) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ t ∈ s.powerset, if (∏ p ∈ t, p) ∣ x then (-1:ℝ)^t.card else 0) =
      ∏ p ∈ s, (1 - if p ∣ x then (1:ℝ) else 0) := by
  rw [prod_sub (fun _ : ℕ => (1:ℝ)) (fun p => if p ∣ x then (1:ℝ) else 0) s]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_const_one,mul_one,← product_test hx t (fun p h => hp _ (mem_powerset.mp ht h))]
  split <;> simp

lemma digit_size (x m : ℕ) (hx : x < 10^m) : (Nat.digits 10 x).sum ≤ 9*m := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x=0 by omega]
  | succ m ih =>
    rw [pow_succ] at hx
    have h := ih (x/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
    rw [digit_step x]
    omega

lemma digit_bound (n : ℕ) : (Nat.digits 10 (2^2^n+1)).sum ≤ 3*2^n+10 := by
  have lt : 2^2^n < 10^(2^n/3+1) := by
    simpa using enough_blocks (2^n) (show 0 < 1 by decide)
  rw [no_carry (dvd_pow_self 2 (by positivity))]
  have h := digit_size _ _ lt
  omega

lemma sift_eq (k : ℕ) {x t y U : ℕ} (hx : 2 ≤ x) (hu : x ≤ U) (he : x + 9*t = y) :
    (∑ s ∈ ((Nat.primesLE U).filter (fun p => p^k ≤ U)).powerset,
      if 9*t ≡ y [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0) =
        if U < x.minFac^k then (1:ℝ) else 0 := by
  let S := (Nat.primesLE U).filter (fun p => p^k ≤ U)
  have hp : ∀ p ∈ S, Nat.Prime p :=
    fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have dvd (s : Finset ℕ) := test_div he (∏ p ∈ s, p)
  simp_rw [dvd]
  rw [inclusion_exclusion (by omega : x ≠ 0) S hp]
  split
  · next h =>
      apply prod_eq_one
      intro p hmem
      have nd : ¬p ∣ x := by
        intro hd
        have hl := Nat.minFac_le_of_dvd (hp _ hmem).two_le hd
        exact (not_le.mpr h) ((Nat.pow_le_pow_left hl k).trans (mem_filter.mp hmem).2)
      rw [if_neg nd,sub_zero]
  · next h =>
      have hm : x.minFac ∈ S := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.minFac_le (by omega : 0 < x)).trans hu,Nat.minFac_prime (by omega)⟩,le_of_not_gt h⟩
      apply prod_eq_zero hm
      rw [if_pos (Nat.minFac_dvd x),sub_self]

lemma support_card {A : ℕ → ℕ} (ha : ∀ n, A n = (Nat.digits 10 (2^2^n+1)).sum)
    (N x : ℕ) :
    let idx := fun j : ℕ => 2*j + if x%9=8 then 0 else 1
    ((Icc 12 N).filter (fun n => A n=x)).card =
      ((range x).filter (fun j => 12 ≤ idx j ∧ idx j ≤ N ∧ A (idx j) = x)).card := by
  intro idx
  have inv (n : ℕ) (hn : n ∈ (Icc 12 N).filter (fun n => A n=x)) :
      n/2 < x ∧ idx (n/2) = n := by
    have h := inverse_interval (n:=n) (mem_Icc.mp (mem_filter.mp hn).1).1
      ((ha n).symm.trans (mem_filter.mp hn).2)
    refine ⟨h.2.1,?_⟩
    unfold idx
    rw [← h.2.2]
    omega
  refine card_bij' (fun n _ => n/2) (fun j _ => idx j) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨le,e⟩ := inv n hn
    rw [mem_filter,mem_range,e]
    simp only [mem_filter,mem_Icc] at hn
    exact ⟨le,hn.1.1,hn.1.2,hn.2⟩
  · intro j hj
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,h₃⟩
  · exact fun n hn => (inv n hn).2
  · intro j _
    unfold idx
    split <;> omega

lemma group_indices {A H : ℕ → ℕ} (ha : ∀ n, A n = (Nat.digits 10 (2^2^n+1)).sum)
    (N : ℕ)
    (hh : ∀ x, H x = ((Icc 12 N).filter (fun n => A n=x)).card)
    (f : ℕ → ℝ) :
    (∑ n ∈ Icc 12 N, f (A n)) =
      ∑ x ∈ range (3*2^N+10+1), (H x:ℝ) * f x := by
  have hm : ∀ n ∈ Icc 12 N, A n ∈ range (3*2^N+10+1) := by
    intro n hn
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp hn).2
    have ub := digit_bound n
    rw [mem_range,ha]
    omega
  rw [← sum_fiberwise_of_maps_to hm (fun n => f (A n))]
  refine sum_congr rfl fun x _ => ?_
  rw [hh]
  conv_rhs => rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ h => congrArg f (mem_filter.mp h).2

lemma product_reindex (X : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ x ∈ range (X+1), ∑ t ∈ x.divisorsAntidiagonal with
      t.1<t.2 ∧ t.2<t.1^2 ∧ (t.1+t.2)%3=0, F t.1 t.2) =
    ∑ p ∈ Icc 1 X, ∑ q ∈ Icc 1 X with
      p*q≤X ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0, F p q := by
  let P := fun p q : ℕ => p < q ∧ q < p^2 ∧ (p+q)%3=0
  have loc (x : ℕ) (hx : x ∈ range (X+1)) :
      (∑ t ∈ x.divisorsAntidiagonal with P t.1 t.2, F t.1 t.2) =
      ∑ p ∈ Icc 1 X, ∑ q ∈ Icc 1 X, if p*q=x ∧ P p q then F p q else 0 := by
    have hle := Nat.lt_succ_iff.mp (mem_range.mp hx)
    rw [← sum_product',← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_filter,Nat.mem_divisorsAntidiagonal,mem_product,mem_Icc]
    constructor
    · rintro ⟨⟨he,hn⟩,hP⟩
      have hx0 : 0 < x := by omega
      have h1 := Nat.le_of_dvd hx0 (show t.1 ∣ x from ⟨t.2,he.symm⟩)
      have h2 := Nat.le_of_dvd hx0 (show t.2 ∣ x from ⟨t.1,he.symm.trans (mul_comm _ _)⟩)
      have nz := mul_ne_zero_iff.mp (show t.1*t.2 ≠ 0 by rw [he]; exact hn)
      exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,he,hP⟩
    · rintro ⟨⟨⟨h₁,_⟩,⟨h₂,_⟩⟩,he,hP⟩
      exact ⟨⟨he,by rw [← he]; positivity⟩,hP⟩
  change (∑ x ∈ range (X+1), ∑ t ∈ x.divisorsAntidiagonal with P t.1 t.2, F t.1 t.2) = _
  rw [sum_congr rfl loc,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun q _ => ?_
  simp [P,ite_and]

lemma two_large_primes {x : ℕ} (hx : 2 ≤ x)
    (small : ∀ d : ℕ, 2 ≤ d → d^3 ≤ x → ¬ d ∣ x) (hn : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ x = p*q := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hxp : p ∣ x := Nat.minFac_dvd _
  have eq : x = p*q := (Nat.mul_div_cancel' hxp).symm
  have le : p ≤ q := Nat.minFac_le_div (by omega) hn
  have hq : 2 ≤ q := hp.two_le.trans le
  have bound : q < p^2 := by
    by_contra! big
    apply small p hp.two_le _ hxp
    rw [pow_succ',eq]
    exact Nat.mul_le_mul_left _ big
  refine ⟨p,q,hp,?_,le,bound,eq⟩
  by_contra h
  have dv : q.minFac ∣ x := dvd_trans (Nat.minFac_dvd q)
    (show q ∣ x from ⟨p,eq.trans (mul_comm _ _)⟩)
  have e : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le dv
  exact (not_le.mpr bound) ((Nat.pow_le_pow_left e 2).trans (Nat.minFac_sq_le_self (by omega) h))

lemma opposed_residues {p q : ℕ} (h : (p*q)%3 = 2) :
    (p%3=1 ∧ q%3=2) ∨ (p%3=2 ∧ q%3=1) := by
  rw [Nat.mul_mod] at h
  have hp : p%3 ≤ 2 := by omega
  have hq : q%3 ≤ 2 := by omega
  interval_cases h₁ : p%3 <;> interval_cases h₂ : q%3 <;> omega

lemma pair_weight {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
    (hlarge : q < p^2) (he : x = p*q) :
    1 ≤ 9 * (ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q) /
      (2 * (Real.log x)^2) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have p0 : 0 < (p:ℝ) := by linarith
  have q0 : 0 < (q:ℝ) := by linarith
  have hl := Real.log_le_log p0 (show (p:ℝ) ≤ q by exact_mod_cast hle)
  have hu := Real.log_le_log q0 (show (q:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hlarge.le)
  rw [Real.log_pow] at hu
  norm_num at hu
  have hlog : Real.log x = Real.log p + Real.log q := by
    rw [he,Nat.cast_mul,Real.log_mul p0.ne' q0.ne']
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp,ArithmeticFunction.vonMangoldt_apply_prime hq,hlog]
  have pos := add_pos (Real.log_pos hp') (Real.log_pos hq')
  rw [one_le_div (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

lemma pair_mass {x U : ℕ} (hx : 5 ≤ x) (hm : x%3 = 2) (hu : x ≤ U)
    (hr : U < x.minFac^3) (hn : ¬x.Prime) :
    1 ≤ ∑ t ∈ x.divisorsAntidiagonal with
          t.1 < t.2 ∧ U < t.1^3 ∧ (t.1+t.2)%3 = 0,
        9 * (ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2) /
          (2 * (Real.log x)^2) := by
  have small (d : ℕ) (hd : 2 ≤ d) (hc : d^3 ≤ x) (hdv : d ∣ x) : False := by
    have h := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hd hdv) 3
    omega
  obtain ⟨p,q,hp,hq,hpq,hq',he⟩ := two_large_primes (by omega : 2 ≤ x) small hn
  have opp := opposed_residues (p:=p) (q:=q) (by rw [← he]; exact hm)
  have pdv : p ∣ x := ⟨q,he⟩
  have hpU := hr.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le pdv) 3)
  refine (pair_weight hp hq hpq hq' he).trans ?_
  have mem : (p,q) ∈ x.divisorsAntidiagonal.filter
      (fun t => t.1<t.2 ∧ U<t.1^3 ∧ (t.1+t.2)%3 = 0) :=
    mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨he.symm,by omega⟩,by simp only; omega⟩
  exact single_le_sum (f:=fun t : ℕ × ℕ =>
      9 * (ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2) /
        (2 * (Real.log x)^2))
    (fun _ _ => div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg))
      (by positivity)) mem

lemma pointwise_sieve {x U t y : ℕ} (hx : x%9=8 ∨ x%9=5) (hu : x ≤ U)
    (he : x+9*t=y) (hn : ¬x.Prime) :
    (∑ s ∈ ((Nat.primesLE U).filter (fun p => p^3 ≤ U)).powerset,
      if 9*t ≡ y [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0) ≤
      ∑ r ∈ x.divisorsAntidiagonal with r.1 < r.2 ∧ U < r.1^3 ∧ (r.1+r.2)%3 = 0,
        9 * (ArithmeticFunction.vonMangoldt r.1 * ArithmeticFunction.vonMangoldt r.2) /
          (2 * (Real.log x)^2) := by
  obtain ⟨h₁,h₂,_⟩ := residue_basics hx
  rw [sift_eq 3 (by omega : 2 ≤ x) hu he]
  split
  · next hr => exact pair_mass h₁ h₂ hu hr hn
  · exact sum_nonneg fun _ _ => div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg))
      (by positivity)

lemma hyperbola {A H : ℕ → ℕ} (ha : ∀ n, A n = (Nat.digits 10 (2^2^n+1)).sum)
    (N : ℕ)
    (hh : ∀ x, H x = ((Icc 12 N).filter (fun n => A n=x)).card)
    (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 12 N, ∑ t ∈ (A n).divisorsAntidiagonal with
      t.1<t.2 ∧ t.2<t.1^2 ∧ (t.1+t.2)%3=0, F t.1 t.2) =
    ∑ p ∈ Icc 1 (3*2^N+10), ∑ q ∈ Icc 1 (3*2^N+10) with
      p*q≤3*2^N+10 ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0, (H (p*q):ℝ) * F p q := by
  rw [group_indices ha N hh (fun x => ∑ t ∈ x.divisorsAntidiagonal with
    t.1<t.2 ∧ t.2<t.1^2 ∧ (t.1+t.2)%3=0, F t.1 t.2), ← product_reindex _
      (fun p q => (H (p*q):ℝ) * F p q)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp ht).1).1]

lemma prime_or_product {x U t y : ℕ} (hx : x%9=8 ∨ x%9=5) (hu : x ≤ U)
    (he : x+9*t=y) :
    (∑ s ∈ ((Nat.primesLE U).filter (fun p => p^3 ≤ U)).powerset,
      if 9*t ≡ y [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0) ≤
      (if x.Prime then (1:ℝ) else 0) +
        ∑ r ∈ x.divisorsAntidiagonal with r.1 < r.2 ∧ r.2 < r.1^2 ∧ (r.1+r.2)%3 = 0,
          9 * (ArithmeticFunction.vonMangoldt r.1 * ArithmeticFunction.vonMangoldt r.2) /
            (2 * (Real.log (r.1*r.2 : ℕ))^2) := by
  have nn (t : ℕ × ℕ) : 0 ≤
      9 * (ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2) /
        (2 * (Real.log (t.1*t.2 : ℕ))^2) :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg
      ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg))
      (by positivity)
  by_cases hp : x.Prime
  · rw [if_pos hp,sift_eq 3 hp.two_le hu he]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun t _ => nn t))
    split <;> norm_num
  rw [if_neg hp,zero_add]
  refine (pointwise_sieve hx hu he hp).trans ?_
  let S := x.divisorsAntidiagonal.filter (fun r => r.1<r.2 ∧ U<r.1^3 ∧ (r.1+r.2)%3 = 0)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=S) ?_ (fun t _ _ => nn t))
  · exact le_of_eq (sum_congr rfl fun t ht => by
      rw [(Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp ht).1).1])
  · intro u hu'
    obtain ⟨h,h₁,h₂,h₃⟩ := mem_filter.mp hu'
    refine mem_filter.mpr ⟨h,h₁,?_,h₃⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=u.1)
    rw [(Nat.mem_divisorsAntidiagonal.mp h).1,← pow_succ']
    exact hu.trans_lt h₂

lemma lower_count (N : ℕ) :
    let U := fun n : ℕ => 3*2^n+10
    let V := fun n : ℕ => ∑ j ∈ range (2^n/3), 2^(2^n-(j+1))/5^(j+1)
    let R := fun n : ℕ =>
      ∑ s ∈ ((Nat.primesLE (U n)).filter (fun p => p^3 ≤ U n)).powerset,
        if 9*V n ≡ 2^2^n+1 [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0
    let idx := fun x j : ℕ => 2*j + if x%9=8 then 0 else 1
    let H := fun N x : ℕ =>
      ((range x).filter (fun j =>
        12 ≤ idx x j ∧ idx x j ≤ N ∧ (Nat.digits 10 (2^2^(idx x j)+1)).sum = x)).card
    let W := fun p q : ℕ =>
      9 * (ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q) /
        (2 * (Real.log (p*q : ℕ))^2)
    let B := fun N : ℕ => ∑ p ∈ Icc 1 (U N), ∑ q ∈ Icc 1 (U N) with
        p*q ≤ U N ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0, (H N (p*q):ℝ) * W p q
    let A := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum
    (∑ n ∈ Icc 12 N, R n) - B N ≤ (((Icc 12 N).filter (fun n => (A n).Prime)).card:ℝ) := by
  intro U V R idx H W B A
  have he (x : ℕ) : H N x = ((Icc 12 N).filter (fun n => A n=x)).card :=
    (support_card (A:=A) (fun _ => rfl) N x).symm
  have bil := hyperbola (A:=A) (H:=H N) (fun _ => rfl) N he W
  have card : (((Icc 12 N).filter (fun n => (A n).Prime)).card:ℝ) =
      ∑ n ∈ Icc 12 N, if (A n).Prime then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sub_le_iff_le_add,card]
  unfold B
  rw [← bil,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have res : A n % 9=8 ∨ A n % 9=5 := by
    have h := (mem_Icc.mp hn).1
    unfold A
    rw [digit_residue n (by omega)]
    split <;> simp
  exact prime_or_product res (digit_bound n) (floor_total n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma early_12_17 :
    (Nat.digits 10 (2^2^12+1)).sum = 5624 ∧
    (Nat.digits 10 (2^2^13+1)).sum = 11120 ∧
    (Nat.digits 10 (2^2^14+1)).sum = 22166 ∧
    (Nat.digits 10 (2^2^15+1)).sum = 44222 ∧
    (Nat.digits 10 (2^2^16+1)).sum = 88262 ∧
    (Nat.digits 10 (2^2^17+1)).sum = 176180 := by
  let S : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) id
    (fun d f x => f (x%10^(2^d)) + f (x/10^(2^d)))
  have h₀ (x : ℕ) : S 0 x = x := rfl
  have h₁ (d x : ℕ) : S (d+1) x = S d (x%10^(2^d)) + S d (x/10^(2^d)) := rfl
  have ok (d x : ℕ) (h : x < 10^(2^d)) : S d x = (Nat.digits 10 x).sum := by
    induction d generalizing x with
    | zero =>
      rw [h₀,digit_step,Nat.mod_eq_of_lt (by simpa using h), Nat.div_eq_of_lt (by simpa using h)]
      simp
    | succ d ih =>
      have bd : x / 10^2^d < 10^2^d := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rwa [← pow_add,← two_mul,← pow_succ']
      rw [h₁,ih _ (Nat.mod_lt _ (by positivity)),ih _ bd, ← digit_split]
  have e (d : ℕ) : (Nat.digits 10 (2^2^(d+1)+1)).sum = S d (2^2^(d+1)) + 1 := by
    rw [no_carry (dvd_pow_self 2 (by positivity)), ok d _ (by
      rw [pow_succ',pow_mul]
      exact Nat.pow_lt_pow_left (by decide) (by positivity))]
  constructor
  · rw [e 11]
    decide +kernel
  constructor
  · rw [e 12]
    decide +kernel
  constructor
  · rw [e 13]
    decide +kernel
  constructor
  · rw [e 14]
    decide +kernel
  constructor
  · rw [e 15]
    decide +kernel
  rw [e 16]
  decide +kernel

lemma initial_cut (n : ℕ) (hn : 12 ≤ n) (hn' : n < 18) :
    (if 3*2^n+10 < (Nat.digits 10 (2^2^n+1)).sum.minFac^4 then (1:ℝ) else 0) = 0 := by
  obtain ⟨e12,e13,e14,e15,e16,e17⟩ := early_12_17
  have help (x : ℕ) (e : (Nat.digits 10 (2^2^n+1)).sum = x)
      (a : 16 ≤ x) (dv : 2 ∣ x) : (Nat.digits 10 (2^2^n+1)).sum.minFac^4 ≤ 3*2^n+10 := by
    have h := digit_bound n
    rw [e] at h ⊢
    exact (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) dv) 4).trans (a.trans h)
  apply if_neg
  apply not_lt.mpr
  interval_cases n
  · exact help _ e12 (by decide) (by decide)
  · exact help _ e13 (by decide) (by decide)
  · exact help _ e14 (by decide) (by decide)
  · exact help _ e15 (by decide) (by decide)
  · exact help _ e16 (by decide) (by decide)
  · exact help _ e17 (by decide) (by decide)

lemma two_sieves :
    let U := fun n : ℕ => 3*2^n+10
    let V := fun n : ℕ => ∑ j ∈ range (2^n/3), 2^(2^n-(j+1))/5^(j+1)
    let S := fun k n : ℕ =>
      ∑ s ∈ ((Nat.primesLE (U n)).filter (fun p => p^k ≤ U n)).powerset,
        if 9*V n ≡ 2^2^n+1 [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0
    let A := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum
    (∀ n, 12 ≤ n → 0 ≤ S 3 n ∧ S 3 n ≤ S 4 n) ∧
    (∀ n, 12 ≤ n → S 4 n = if U n < (A n).minFac^4 then 1 else 0) := by
  intro U V S A
  have ex (k n : ℕ) (hn : 12 ≤ n) :
      S k n = if U n < (A n).minFac^k then 1 else 0 := by
    have h := growth n (by omega)
    exact sift_eq k (by unfold A; omega) (digit_bound n) (floor_total n)
  refine ⟨?_, ex 4⟩
  intro n hn
  rw [ex 3 n hn,ex 4 n hn]
  have h := Nat.pow_le_pow_right (Nat.minFac_pos (A n)) (by decide : 3 ≤ 4)
  split_ifs <;> norm_num
  omega

lemma compare_prefixes {R T : ℕ → ℝ} (hr : ∀ n, 12 ≤ n → 0 ≤ R n ∧ R n ≤ T n)
    (hz : ∀ n, 12 ≤ n → n < 18 → T n = 0)
    {N M : ℕ} {b : ℝ}
    (hl : 2 ≤ ∑ n ∈ Icc 18 N, R n)
    (hd : ∑ n ∈ Icc 18 N, (T n - R n) ≤ 1)
    (hb : b < 2) (ht : b+1 < ∑ n ∈ Icc 12 M, T n) :
    b < ∑ n ∈ Icc 12 M, R n := by
  by_cases h : N ≤ M
  · refine hb.trans_le (hl.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_))
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · exact fun n hn _ => (hr n (mem_Icc.mp hn).1).1
  have mono : (∑ n ∈ Icc 12 M, (T n - R n)) ≤ ∑ n ∈ Icc 12 N, (T n - R n) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · exact fun n hn _ => sub_nonneg.mpr (hr n (mem_Icc.mp hn).1).2
  have same : (∑ n ∈ Icc 18 N, (T n - R n)) = ∑ n ∈ Icc 12 N, (T n - R n) := by
    refine sum_subset ?_ ?_
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · intro n hn h'
      simp only [mem_Icc] at hn h'
      obtain ⟨a,c⟩ := hr n hn.1
      have e := hz n hn.1 (by omega)
      linarith
  rw [same] at hd
  have le := mono.trans hd
  rw [sum_sub_distrib] at le
  linarith

/-- A certificate for the first estimate using integer counts only. -/
lemma lower_of_counts (N : ℕ)
    (h : let U := fun n : ℕ => 3*2^n+10
         let f := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum.minFac
         2 ≤ ((Icc 18 N).filter (fun n => U n < f n ^ 3)).card ∧
         ((Icc 18 N).filter (fun n => f n ^ 3 ≤ U n ∧ U n < f n ^ 4)).card ≤ 1) :
    H1 := by
  let U := fun n : ℕ => 3*2^n+10
  let V := fun n : ℕ => ∑ j ∈ range (2^n/3), 2^(2^n-(j+1))/5^(j+1)
  let S := fun k n : ℕ =>
    ∑ s ∈ ((Nat.primesLE (U n)).filter (fun p => p^k ≤ U n)).powerset,
      if 9*V n ≡ 2^2^n+1 [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0
  let f := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum.minFac
  have ex (k n : ℕ) (hn : n ∈ Icc 18 N) :
      S k n = if U n < f n^k then 1 else 0 := by
    have lb := (mem_Icc.mp hn).1
    have g := growth n (by omega)
    unfold f
    exact sift_eq k (by omega) (digit_bound n) (floor_total n)
  have diff (n : ℕ) (hn : n ∈ Icc 18 N) : S 4 n - S 3 n =
      if f n^3 ≤ U n ∧ U n < f n^4 then 1 else 0 := by
    rw [ex 4 n hn,ex 3 n hn]
    have hp : 0 < f n := Nat.minFac_pos _
    have hk := Nat.pow_le_pow_right hp (by decide : 3 ≤ 4)
    split_ifs <;> norm_num <;> omega
  change 2 ≤ ((Icc 18 N).filter (fun n => U n < f n ^ 3)).card ∧
      ((Icc 18 N).filter (fun n => f n ^ 3 ≤ U n ∧ U n < f n ^ 4)).card ≤ 1 at h
  refine ⟨N,?_,?_⟩
  · change 2 ≤ ∑ n ∈ Icc 18 N, S 3 n
    rw [sum_congr rfl (ex 3),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h.1
  · change (∑ n ∈ Icc 18 N, (S 4 n - S 3 n)) ≤ 1
    rw [sum_congr rfl diff,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h.2

lemma mass_balance (x : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s ⊆ x.divisorsAntidiagonal)
    (ho : ∀ t ∈ s, t.1 < t.2) :
    (∑ t ∈ s, ArithmeticFunction.vonMangoldt t.1) +
      (∑ t ∈ s, ArithmeticFunction.vonMangoldt t.2) ≤ Real.log x := by
  let r := s.image Prod.swap
  have rev : r ⊆ x.divisorsAntidiagonal := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact Nat.swap_mem_divisorsAntidiagonal.mpr (hs hu)
  have hj : Disjoint s r := by
    rw [disjoint_left]
    intro t ht hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact (not_lt_of_ge (ho _ hv).le) (ho _ ht)
  have eq : (∑ t ∈ r, ArithmeticFunction.vonMangoldt t.1) =
      ∑ t ∈ s, ArithmeticFunction.vonMangoldt t.2 := by
    unfold r
    rw [sum_image (by
      intro a _ b _ h
      simpa using congrArg Prod.swap h)]
    rfl
  have tot : (∑ t ∈ x.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt t.1) =
      Real.log x := (Nat.sum_divisorsAntidiagonal (n:=x)
        (fun i _ => ArithmeticFunction.vonMangoldt i)).trans ArithmeticFunction.vonMangoldt_sum
  rw [← eq, ← sum_union hj,← tot]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hs rev)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma bound_pairs (x : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s ⊆ x.divisorsAntidiagonal)
    (ho : ∀ t ∈ s, t.1 < t.2) (hx : 2 ≤ x) :
    (∑ t ∈ s, 9 * (ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2) /
      (2 * (Real.log x)^2)) ≤ 9/8 := by
  let f := fun t : ℕ × ℕ => ArithmeticFunction.vonMangoldt t.1
  let g := fun t : ℕ × ℕ => ArithmeticFunction.vonMangoldt t.2
  have h := mass_balance x s hs ho
  change (∑ t ∈ s, f t) + (∑ t ∈ s, g t) ≤ Real.log x at h
  have hf (t : ℕ × ℕ) : 0 ≤ f t := ArithmeticFunction.vonMangoldt_nonneg
  have hg (t : ℕ × ℕ) : 0 ≤ g t := ArithmeticFunction.vonMangoldt_nonneg
  have h₁ : (∑ t ∈ s, f t * g t) ≤ (∑ t ∈ s, f t) * (∑ t ∈ s, g t) := by
    rw [sum_mul]
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
      (single_le_sum (fun t _ => hg t) ht) (hf t)
  have h₂ := pow_le_pow_left₀ (add_nonneg (sum_nonneg fun i _ => hf i)
    (sum_nonneg fun i _ => hg i)) h 2
  have hl := Real.log_pos (show (1:ℝ)<x by exact_mod_cast (show 1 < x by omega))
  rw [← sum_div, ← mul_sum,div_le_iff₀ (by positivity)]
  change 9 * (∑ t ∈ s, f t * g t) ≤ _
  nlinarith only [h₁,h₂,sq_nonneg ((∑ t ∈ s, f t) - (∑ t ∈ s, g t))]

open Classical in
lemma supported_bound (x : ℕ) (hx : 2 ≤ x) :
    let C := fun x : ℕ => ∃ p q : ℕ, p*q=x ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0 ∧
      IsPrimePow p ∧ IsPrimePow q
    (∑ t ∈ x.divisorsAntidiagonal with t.1<t.2 ∧ t.2<t.1^2 ∧ (t.1+t.2)%3=0,
      9 * (ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2) /
        (2 * (Real.log (t.1*t.2 : ℕ))^2)) ≤
      if C x then 9/8 else 0 := by
  classical
  intro C
  split
  · refine le_trans (le_of_eq ?_) (bound_pairs x
      (x.divisorsAntidiagonal.filter (fun t => t.1<t.2 ∧ t.2<t.1^2 ∧ (t.1+t.2)%3=0))
      (filter_subset _ _) (fun _ h => (mem_filter.mp h).2.1) hx)
    refine sum_congr rfl fun t ht => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp ht).1).1]
  · next h =>
      apply le_of_eq
      refine sum_eq_zero fun t ht => ?_
      obtain ⟨he,h₁,h₂,h₃⟩ := mem_filter.mp ht
      by_cases hp : IsPrimePow t.1
      · have hn : ¬ IsPrimePow t.2 := fun hq =>
          h ⟨t.1,t.2,(Nat.mem_divisorsAntidiagonal.mp he).1,h₁,h₂,h₃,hp,hq⟩
        simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
      · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

/-- Three fourth-root survivors and at most one hit of the indicated prime-power
region suffice. No evaluation of a logarithm or of the bilinear sum is required. -/
lemma upper_of_counts (M e : ℕ)
    (h : let A := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum
         3 ≤ ((Icc 12 M).filter (fun n => 3*2^n+10 < (A n).minFac^4)).card ∧
         ∀ n ∈ Icc 12 M, n ≠ e → ∀ p q : ℕ, p*q=A n → p<q → q<p^2 →
           (p+q)%3=0 → IsPrimePow p → ¬ IsPrimePow q) :
    H2 := by
  classical
  let U := fun n : ℕ => 3*2^n+10
  let idx := fun x j : ℕ => 2*j + if x%9=8 then 0 else 1
  let H := fun N x : ℕ =>
    ((range x).filter (fun j =>
      12 ≤ idx x j ∧ idx x j ≤ N ∧ (Nat.digits 10 (2^2^(idx x j)+1)).sum = x)).card
  let W := fun p q : ℕ =>
    9 * (ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q) /
      (2 * (Real.log (p*q : ℕ))^2)
  let B := fun N : ℕ => ∑ p ∈ Icc 1 (U N), ∑ q ∈ Icc 1 (U N) with
      p*q ≤ U N ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0, (H N (p*q):ℝ) * W p q
  let A := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum
  let C := fun x : ℕ => ∃ p q : ℕ, p*q=x ∧ p<q ∧ q<p^2 ∧ (p+q)%3=0 ∧
    IsPrimePow p ∧ IsPrimePow q
  have he (x : ℕ) : H M x = ((Icc 12 M).filter (fun n => A n=x)).card :=
    (support_card (A:=A) (fun _ => rfl) M x).symm
  have bil := hyperbola (A:=A) (H:=H M) (fun _ => rfl) M he W
  have hb : B M ≤ 9/8 := by
    unfold B
    rw [← bil]
    refine le_trans (b := ∑ n ∈ Icc 12 M, if n = e then (9:ℝ)/8 else 0) ?_ ?_
    · refine sum_le_sum fun n hn => ?_
      have g := growth n (by have := (mem_Icc.mp hn).1; omega)
      have ge : 2 ≤ A n := by unfold A; omega
      refine le_trans (supported_bound (A n) ge) ?_
      by_cases hne : n = e
      · rw [if_pos hne]
        split <;> norm_num
      · have hnC : ¬ C (A n) := by
          rintro ⟨p,q,hp,h₁,h₂,h₃,h₄,h₅⟩
          exact h.2 n hn hne p q hp h₁ h₂ h₃ h₄ h₅
        rw [if_neg hne,if_neg hnC]
    · rw [sum_ite_eq']
      split <;> norm_num
  have ht : (3:ℝ) ≤ ∑ n ∈ Icc 12 M, if U n < (A n).minFac^4 then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h.1
  refine ⟨M, lt_of_le_of_lt hb (by norm_num), lt_of_lt_of_le ?_ ht⟩
  change B M + 1 < 3
  linarith

theorem main : H1 → H2 → OMA.R_OeisA108301_conjecture_R1.H1 := by
  intro lo up
  obtain ⟨N,hl,hd⟩ := lo
  obtain ⟨M,hb,ht⟩ := up
  let U := fun n : ℕ => 3*2^n+10
  let V := fun n : ℕ => ∑ j ∈ range (2^n/3), 2^(2^n-(j+1))/5^(j+1)
  let S := fun k n : ℕ =>
    ∑ s ∈ ((Nat.primesLE (U n)).filter (fun p => p^k ≤ U n)).powerset,
      if 9*V n ≡ 2^2^n+1 [MOD ∏ p ∈ s, p] then (-1:ℝ)^s.card else 0
  let A := fun n : ℕ => (Nat.digits 10 (2^2^n+1)).sum
  obtain ⟨hr,he⟩ := two_sieves
  have hz (n : ℕ) (hn : 12 ≤ n) (hn' : n < 18) : S 4 n = 0 :=
    (he n hn).trans (initial_cut n hn hn')
  have eq : (∑ n ∈ Icc 12 M, S 4 n) =
      ∑ n ∈ Icc 12 M, if U n < (A n).minFac^4 then (1:ℝ) else 0 :=
    sum_congr rfl fun n hn => he n (mem_Icc.mp hn).1
  have strict := compare_prefixes (R:=S 3) (T:=S 4) (M:=M) (N:=N)
    hr hz hl hd hb (ht.trans_eq eq.symm)
  have pp : 0 < (((Icc 12 M).filter (fun n => (A n).Prime)).card:ℝ) :=
    lt_of_lt_of_le (sub_pos.mpr strict) (lower_count M)
  obtain ⟨n,hn⟩ := card_pos.mp (by exact_mod_cast pp :
    0 < ((Icc 12 M).filter (fun n => (A n).Prime)).card)
  obtain ⟨hmem,hp⟩ := mem_filter.mp hn
  exact ⟨n,(mem_Icc.mp hmem).1,(Nat.prime_def_le_sqrt.mp hp).2⟩

end OMA.R_OeisA108301_conjecture_R1_H1_R1
