import OMAStatements.S_oeis_a178916

-- Credit: @kumagi
/-!
# A Wilson sieve and short clusters of balanced products

Source: Robert Gerbicz's conjecture in OEIS A178916 (2010).

Write X = k n! and B = floor(3n log² n). The first nine rows in the
array (excluding the unasked row one) are handled by explicit witnesses.
For n ≥ 10 we prove X ≥ 3B². The two remaining estimates are separate:

* Find five distinct offsets, each 1 or a prime above n, surviving the
  Wilson residue tests only up to sqrt(3(X+B)/4).
* Exclude a cluster of five narrow prime products with nested factor pairs.

The threshold is deliberately below the full trial division limit. A
composite survivor must split as ab with a ≤ b < 4a/3 and 2a > 3B.
The separation of factors then forces the reverse ordering. In fact the
secant slopes of the cluster lie in [-4/3,-1], using oddness at the upper
endpoint. The two estimates remain open. This is a sufficient criterion,
with no assertion that the original conjecture implies either estimate.
-/
namespace OMA.R_oeis_a178916_R2

open Finset
open scoped Nat

/-- Wilson reflection replaces n! by a factorial of length q-1-n.
The sign follows by induction, with no need to divide by a residue. -/
lemma reflect_fac (q : ℕ) [Fact q.Prime] (n : ℕ) (hn : n < q) :
    (n ! : ZMod q) * ((q - 1 - n)! : ZMod q) = -(-1 : ZMod q)^n := by
  induction n with
  | zero => simp [ZMod.wilsons_lemma q]
  | succ n ih =>
    have hc : ((q - 1 - n : ℕ) : ZMod q) = -((n + 1 : ℕ) : ZMod q) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show q - 1 - n + (n + 1) = q by omega, ZMod.natCast_self]
    have prev := ih (by omega)
    have fac : (q - 1 - n)! = (q - 1 - n) * (q - 1 - (n + 1))! := by
      conv => lhs; rw [show q - 1 - n = q - 1 - (n + 1) + 1 by omega, Nat.factorial_succ]
      congr 1
      omega
    rw [fac, Nat.cast_mul, hc] at prev
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination -prev

lemma wilson_hit {n k r q : ℕ} (pq : q.Prime) (gt : n < q) :
    q ∣ k * n ! + r ↔
    (r : ZMod q) * ((q - 1 - n)! : ZMod q) = (-1 : ZMod q)^n * k := by
  have : Fact q.Prime := ⟨pq⟩
  have nz : (((q - 1 - n)! : ℕ) : ZMod q) ≠ 0 := by
    intro zero
    have h := reflect_fac q n gt
    rw [zero, mul_zero] at h
    exact (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) h.symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
  have eq : ((k : ZMod q) * (n ! : ZMod q) + r) * ((q - 1 - n)! : ZMod q) =
      (r : ZMod q) * ((q - 1 - n)! : ZMod q) - (-1 : ZMod q)^n * k := by
    rw [add_mul, mul_assoc, reflect_fac q n gt]
    ring
  conv => rhs; rw [← sub_eq_zero, ← eq, mul_eq_zero, or_iff_left nz]

/-- A prime factor up through n would have to divide the offset itself. -/
lemma rough {n k r q : ℕ} (pq : q.Prime) (hr : r = 1 ∨ r.Prime ∧ n < r)
    (dv : q ∣ k * n ! + r) : n < q := by
  by_contra! le
  have d : q ∣ k * n ! := dvd_mul_of_dvd_right (Nat.dvd_factorial pq.pos le) _
  have dr := (Nat.dvd_add_right d).mp dv
  rcases hr with rfl | ⟨pr, h⟩
  · exact pq.ne_one (Nat.dvd_one.mp dr)
  have eq := ((Nat.dvd_prime pr).mp dr).resolve_left pq.ne_one
  omega

lemma length_le (n : ℕ) (hn : 2 ≤ n) :
    ⌊3 * (n : ℝ) * Real.log n ^ 2⌋₊ ≤ n^3 := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/2 by positivity)
  rw [Real.log_div pos.ne' (by norm_num)] at h
  have low := Real.log_nonneg (show 1 ≤ (n : ℝ) by linarith)
  have hi : Real.log n ≤ (n : ℝ)/2 := by linarith [Real.log_two_lt_d9]
  have hs : Real.log n ^ 2 ≤ ((n : ℝ)/2)^2 := by gcongr
  have ub : 3 * (n : ℝ) * Real.log n ^ 2 ≤ (n : ℝ)^3 := by
    calc
      _ ≤ 3 * (n : ℝ) * ((n : ℝ)/2)^2 := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ (n : ℝ)^3 by positivity]
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 3 * (n : ℝ) * Real.log n ^ 2)).trans ub

lemma factorial_size (n : ℕ) (hn : 10 ≤ n) : 3 * (n^3)^2 ≤ n ! := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have growth := Nat.pow_le_pow_left (show 5 * (n + 1) ≤ 6 * n by omega) 6
    rw [mul_pow, mul_pow] at growth
    have h : (n+1)^6 ≤ 4*n^6 := by omega
    rw [← pow_mul] at ih
    rw [← pow_mul, Nat.factorial_succ]
    have step : 4 * n ! ≤ (n+1) * n ! := Nat.mul_le_mul_right _ (by omega)
    norm_num at ih ⊢
    omega

/-- Every composite above the sieve threshold has precisely two prime factors
with multiplicity. Both factors exceed the entire window length. -/
lemma balanced {X B r : ℕ} (size : 3 * B^2 ≤ X) (lo : 1 ≤ r) (hi : r ≤ B)
    (bad : ¬ (X + r).Prime)
    (big : 3 * (X + B) < 4 * (X + r).minFac ^ 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 * B < 2 * a ∧ a ≤ b ∧ 3 * b < 4 * a ∧
      a * b = X + r := by
  have hx : 1 < X + r := by nlinarith
  let a := (X + r).minFac
  let b := (X + r) / a
  have pa : a.Prime := Nat.minFac_prime hx.ne'
  have ab : a*b = X+r := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have le : a ≤ b := Nat.minFac_le_div (by omega) bad
  have big' : 3 * (X + B) < 4 * a ^ 2 := big
  have gap : 3 * B < 2 * a := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    nlinarith
  have ratio : 3 * b < 4 * a := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    nlinarith
  refine ⟨a, b, pa, ?_, gap, le, ratio, ab⟩
  by_contra hb
  have two := pa.two_le
  have pm := Nat.minFac_prime (show b ≠ 1 by omega)
  have div : b.minFac ∣ X+r := ab ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd b) a
  have small : a ≤ b.minFac := Nat.minFac_le_of_dvd pm.two_le div
  have sq := (Nat.pow_le_pow_left small 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  nlinarith

/-- In the narrow band of products the prime pairs must be nested. Their
decreasing secants even have absolute slope between 1 and 4/3. -/
lemma slope {a b c d X B : ℕ} (lt : a < c)
    (large : 3 * B < 2 * a) (cd : c ≤ d) (ratio : 3 * b < 4 * a)
    (pb : b.Prime) (pd : d.Prime) (ba : a ≤ b) (ha : 2 < a)
    (ab0 : X < a * b) (ab1 : a * b ≤ X+B)
    (cd0 : X < c * d) (cd1 : c * d ≤ X+B) :
    c - a ≤ b - d ∧ 3 * (b - d) ≤ 4 * (c - a) := by
  have lower : d + c ≤ b + a := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left a (show b + a + 1 ≤ d + c by omega)
    have h2 := Nat.mul_le_mul_left (c-a) (show a ≤ d by omega)
    rw [Nat.mul_sub_right_distrib] at h2
    nlinarith
  obtain ⟨u, hu⟩ := pb.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := pd.odd_of_ne_two (by omega)
  refine ⟨by omega, ?_⟩
  by_contra! h
  have g : 4*c + 3*d + 2 ≤ 4*a + 3*b := by omega
  have h1 := Nat.mul_le_mul_left a g
  have h2 := Nat.mul_le_mul_left (c-a) (show 3*d ≤ 4*a by omega)
  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at h2
  nlinarith [Nat.mul_le_mul_right (3*d) lt.le, Nat.mul_le_mul_right (4*a) lt.le]

lemma first_rows (n k : ℕ) (hn : 1 < n) (small : n < 10) (hk : 1 ≤ k) (kn : k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k * n ! + 1 ≤ p ∧ (p : ℝ) ≤ k * n ! + 3 * n * Real.log n ^ 2 := by
  have gap : ∃ r : ℕ, (k * n ! + r).Prime ∧ 1 ≤ r ∧
      (if n < 4 then r = 1 else r ≤ 5*n) := by
    interval_cases n
    · interval_cases k
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨5, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨5, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨7, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨11, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨11, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨19, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨23, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨11, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨17, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨11, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨11, ?_⟩; norm_num [Nat.factorial]
    · interval_cases k
      · refine ⟨17, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨29, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨13, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨13, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨1, ?_⟩; norm_num [Nat.factorial]
      · refine ⟨29, ?_⟩; norm_num [Nat.factorial]
  obtain ⟨r, pr, lo, high⟩ := gap
  refine ⟨k * n ! + r, pr, by omega, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul]
  apply add_le_add_right
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  split at high
  · have low : 0.69 ≤ Real.log n := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) nr
      linarith [Real.log_two_gt_d9]
    rw [high, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right nr (sq_nonneg (Real.log n))]
  · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have low : 1.38 ≤ Real.log n := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2^2)
        (show (2 : ℝ)^2 ≤ n by norm_num; omega)
      rw [Real.log_pow] at h
      norm_num at h
      linarith [Real.log_two_gt_d9]
    have rh : (r : ℝ) ≤ 5*n := by exact_mod_cast high
    have sq : (5 : ℝ) ≤ 3 * Real.log n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) n)]

/-- Five offsets survive the residue tests up to sqrt(3(X+B)/4).
This does not ask whether any of the shifted values are prime. -/
def H1 : Prop :=
  ∀ n k : ℕ, 10 ≤ n → 1 ≤ k → k ≤ n →
    let B := ⌊3 * (n : ℝ) * Real.log n ^ 2⌋₊
    ∃ r : Fin 5 → ℕ, Function.Injective r ∧ ∀ i,
      1 ≤ r i ∧ r i ≤ B ∧ (r i = 1 ∨ (r i).Prime ∧ n < r i) ∧
      ∀ q : ℕ, q.Prime → n < q → 4*q^2 ≤ 3*(k * n.factorial + B) →
        (r i : ZMod q) * ((q - 1 - n)! : ZMod q) ≠ (-1 : ZMod q)^n * k

/-- A short interval cannot contain five distinct balanced products of primes
whose pairs nest with the indicated slope constraints. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10 ≤ n → 1 ≤ k → k ≤ n →
    let B := ⌊3 * (n : ℝ) * Real.log n ^ 2⌋₊
    ¬ ∃ a b : Fin 5 → ℕ, Function.Injective a ∧
      (∀ i, (a i).Prime ∧ (b i).Prime ∧ 3*B < 2*a i ∧ a i ≤ b i ∧ 3*b i < 4*a i ∧
        k * n.factorial < a i * b i ∧ a i * b i ≤ k * n.factorial + B) ∧
      (∀ i j, a i < a j → a j - a i ≤ b i - b j ∧ 3*(b i - b j) ≤ 4*(a j - a i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178916.main := by
  intro sieve sparse n hn k hk kn
  by_cases small : n < 10
  · exact first_rows n k hn small hk kn
  have ten : 10 ≤ n := by omega
  let X := k * n.factorial
  let B := ⌊3 * (n : ℝ) * Real.log n ^ 2⌋₊
  have size : 3 * B^2 ≤ X := calc
    _ ≤ 3 * (n^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length_le n hn) 2)
    _ ≤ n.factorial := factorial_size n ten
    _ ≤ X := by simpa [X] using Nat.mul_le_mul_right (n.factorial) hk
  obtain ⟨r, inj, good⟩ := sieve n k ten hk kn
  by_contra fail
  have pairs (i : Fin 5) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3*B < 2*a ∧
      a ≤ b ∧ 3*b < 4*a ∧ a*b = X + r i := by
    obtain ⟨lo, hi, offset, survives⟩ := good i
    apply balanced size lo hi
    · intro pr
      have ub : (r i : ℝ) ≤ 3 * n * Real.log n ^ 2 :=
        (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
      apply fail
      refine ⟨X + r i, pr, Nat.add_le_add_left lo X, ?_⟩
      simpa only [X, Nat.cast_add, Nat.cast_mul] using add_le_add_right ub (X : ℝ)
    · by_contra! le
      have p : (X + r i).minFac.Prime :=
        Nat.minFac_prime (by have hp : 0 < X := Nat.mul_pos hk (Nat.factorial_pos n); omega)
      have dv := Nat.minFac_dvd (X + r i)
      have gt := rough (n := n) (k := k) p offset dv
      exact survives _ p gt le ((wilson_hit p gt).mp dv)
  choose a b pa pb large ordered ratio eq using pairs
  have low (i) : X < a i * b i := by rw [eq]; have := (good i).1; omega
  have high (i) : a i * b i ≤ X + B := by rw [eq]; exact Nat.add_le_add_left (good i).2.1 X
  have distinct : Function.Injective a := by
    intro i j same
    have huge : B < a i := by have := large i; omega
    have aux : a i * b j = X + r j := by rw [same, eq]
    have same' : b i = b j := by
      have l := low i
      have u := high i
      have h := high j
      have g := low j
      rw [← same] at h g
      rcases lt_trichotomy (b i) (b j) with lt | e | lt
      · have step := Nat.mul_le_mul_left (a i) lt
        rw [Nat.mul_succ] at step
        omega
      · exact e
      · have step := Nat.mul_le_mul_left (a i) lt
        rw [Nat.mul_succ] at step
        omega
    exact inj (Nat.add_left_cancel ((eq i).symm.trans (same' ▸ aux)))
  apply sparse n k ten hk kn
  refine ⟨a, b, distinct, fun i => ⟨pa i, pb i, large i, ordered i, ratio i, low i, high i⟩, ?_⟩
  intro i j lt
  have two : 2 ≤ B := by
    have lb : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hr : 0.69 ≤ Real.log n := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) lb]
    apply Nat.le_floor
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right lb (sq_nonneg (Real.log n))]
  exact slope lt (large i) (ordered j) (ratio i) (pb i) (pb j) (ordered i)
    (by have := large i; omega) (low i) (high i) (low j) (high j)

end OMA.R_oeis_a178916_R2
