import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R2
import Mathlib

-- Reduction FibonacciPrimes.fib_primes_infinite.variant.R2.H1.R1 of step FibonacciPrimes.fib_primes_infinite.variant.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R2_H1_R1

open Nat Finset

/-!
A sieve for Fibonacci primes.

Let R(N) count the indices from 3 to N at which F_n has no prime
divisor at most its cube root. Let T(N) count indices in this same
interval at which F_n is prime. Let P(N) count the restricted products
of two primes below 2^N on the conic y² + 4 = 5m².

The unconditional theorem count_rough gives R(N) ≤ P(N) + 2 T(N).
An index counted by R either gives a prime value, doubles an index
giving a prime value, or gives a distinct Pell product. Including F_4
in T also accounts for F_8. A sufficiently large prime value must
have prime index.

The two estimates below are open. They force R(N) - P(N) to be
unbounded along N = 4^k, without requiring an asymptotic for either.
-/

/-- Lower estimate for a sifted set of indices. The excess above 5k should
be unbounded. This test allows composite indices and composite values. -/
def H1 : Prop := ∀ C : ℕ, ∃ k : ℕ, 5 * k + C <
    ((Finset.Icc 3 (4 ^ k : ℕ)).filter fun n => n.fib < n.fib.minFac ^ 3).card

/-- Upper estimate for solutions of y² + 4 = 5m² with m a product qr of
distinct primes in the balanced range q < r < q². Both primes must be
1 modulo 4 and q² - 1 and r² - 1 must share a prime above floor(log₂ m).
The cutoff for m is 2^(4^k). The additive constant absorbs initial values. -/
def H2 : Prop := ∃ C : ℕ, ∀ k : ℕ,
    ((Finset.range (2 ^ (4 ^ k : ℕ) : ℕ)).filter fun m =>
      (5 * m ^ 2 - 4).sqrt ^ 2 + 4 = 5 * m ^ 2 ∧
        ∃ d ∈ m.divisorsAntidiagonal,
          d.1.Prime ∧ d.2.Prime ∧ d.1 < d.2 ∧ d.2 < d.1 ^ 2 ∧
          d.1 % 4 = 1 ∧ d.2 % 4 = 1 ∧
          (Nat.log 2 m < (Nat.gcd (d.1 ^ 2 - 1) (d.2 ^ 2 - 1)).primeFactors.sup id)).card ≤ 5 * k + C

/-- Three prime factors, counted with multiplicity, would reach the cube cutoff. -/
lemma rough_alternatives {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 3)
    (hs : ¬ IsSquare m) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < p ^ 2 ∧ m = p * q := by
  by_cases hp : m.Prime
  · exact .inl hp
  let p := m.minFac
  let q := m / p
  have hmp : m = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hp' : p.Prime := Nat.minFac_prime hm.ne'
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hp
  have hq1 := hp'.one_lt.trans_le hpq
  have hq2 : q < p ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← hmp, ← pow_succ']
    exact hr
  have hq : q.Prime := by
    by_contra hq
    have hqd : q ∣ m := ⟨p, hmp.trans (Nat.mul_comm _ _)⟩
    have hle : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hq1.ne').two_le ((Nat.minFac_dvd q).trans hqd)
    have hs := Nat.pow_le_pow_left hle 2
    exact hq2.not_ge (hs.trans (Nat.minFac_sq_le_self (by omega) hq))
  rcases hpq.eq_or_lt with he | hl
  · exact False.elim (hs ⟨p, by rw [hmp, ← he]⟩)
  · exact .inr ⟨p, q, hp', hq, hl, hq2, hmp⟩

lemma prime_index {n : ℕ} (hn : 6 < n) (hf : n.fib.Prime) : n.Prime := by
  by_contra hc
  let p := n.minFac
  let a := n / p
  have hap : a * p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hpa : p ≤ a := Nat.minFac_le_div (by omega) hc
  have ha : 3 ≤ a := by
    by_contra! hlt
    have := Nat.mul_le_mul (show a ≤ 2 by omega) (show p ≤ 2 by omega)
    omega
  have han : a < n := by have := Nat.mul_le_mul_left a hp; omega
  have hd := Nat.fib_dvd a n (show a ∣ n from ⟨p, hap.symm⟩)
  rcases hf.eq_one_or_self_of_dvd _ hd with h | h
  · have := Nat.le_fib_add_one a
    omega
  · exact ((Nat.fib_lt_fib (by omega : 2 ≤ a)).mpr han).ne h

lemma fib_mul_le_add {a : ℕ} (ha : 0 < a) (b : ℕ) :
    a.fib * b.fib ≤ (b + a).fib := by
  have h := Nat.fib_add b (a - 1)
  rw [Nat.add_assoc, Nat.sub_add_cancel ha] at h
  rw [h, Nat.mul_comm a.fib]
  exact (Nat.mul_le_mul_right _ (@Nat.fib_le_fib_succ b)).trans (Nat.le_add_left _ _)

lemma cube_le_fib_triple {a : ℕ} (ha : 0 < a) : a.fib ^ 3 ≤ (a * 3).fib := by
  have h₂ := fib_mul_le_add ha a
  have h₃ := fib_mul_le_add ha (a + a)
  rw [show a * 3 = a + a + a by omega, pow_succ, sq, Nat.mul_comm _ a.fib]
  exact (Nat.mul_le_mul_left _ h₂).trans h₃

lemma prime_factors_of_rough_product {u v m : ℕ} (hu : 1 < u) (hv : 1 < v)
    (he : m = u * v) (hr : m < m.minFac ^ 3) : u.Prime := by
  by_contra h
  have hu' : u ∣ m := ⟨v, he⟩
  have hpu := Nat.minFac_le_of_dvd
    (Nat.minFac_prime hu.ne').two_le ((Nat.minFac_dvd u).trans hu')
  have hpv : m.minFac ≤ v := Nat.minFac_le_of_dvd hv ⟨u, he.trans (Nat.mul_comm _ _)⟩
  have hu2 : m.minFac ^ 2 ≤ u := (Nat.pow_le_pow_left hpu 2).trans
    (Nat.minFac_sq_le_self (by omega) h)
  apply hr.not_ge
  rw [pow_succ]
  exact (Nat.mul_le_mul hu2 hpv).trans_eq he.symm

/-- If the least factor of n were at least three, the divisor F_(n / minFac n)
would be too small. In the doubling case the Fibonacci and Lucas factors
must each be prime. -/
lemma shape_of_composite_rough {n : ℕ} (hn : 4 < n)
    (hc : ¬ n.Prime) (hr : n.fib < n.fib.minFac ^ 3) :
    ∃ a : ℕ, n = 2 * a ∧ a.fib.Prime ∧ ((a - 1).fib + (a + 1).fib).Prime := by
  let p := n.minFac
  let a := n / p
  have hn' : a * p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp2 := hp.two_le
  have hpa : p ≤ a := Nat.minFac_le_div (by omega) hc
  have ha : 3 ≤ a := by
    by_contra! hlt
    have := Nat.mul_le_mul (show a ≤ 2 by omega) (show p ≤ 2 by omega)
    omega
  have ha' : 0 < a := by omega
  have hfa : 1 < a.fib := by have := Nat.le_fib_add_one a; omega
  have hp' : p = 2 := by
    by_contra hp'
    have had : a ∣ n := ⟨p, hn'.symm⟩
    have hf := Nat.minFac_le_of_dvd hfa (Nat.fib_dvd a n had)
    have h3 : a * 3 ≤ n := (Nat.mul_le_mul_left _ (show 3 ≤ p by omega)).trans_eq hn'
    exact hr.not_ge ((Nat.pow_le_pow_left hf 3).trans
      ((cube_le_fib_triple ha').trans (Nat.fib_mono h3)))
  rw [hp'] at hn'
  have hfib : n.fib = a.fib * ((a - 1).fib + (a + 1).fib) := by
    have h := Nat.fib_add a (a - 1)
    rw [Nat.add_assoc, Nat.sub_add_cancel ha', show a + a = n by omega] at h
    rw [h, mul_add, Nat.mul_comm (a + 1).fib]
  have hl : 1 < (a - 1).fib + (a + 1).fib :=
    (hfa.trans_le (@Nat.fib_le_fib_succ a)).trans_le (Nat.le_add_left _ _)
  have hfap := prime_factors_of_rough_product hfa hl hfib hr
  exact ⟨a, by omega, hfap,
    prime_factors_of_rough_product hl hfa (hfib.trans (Nat.mul_comm _ _)) hr⟩

lemma fib_root_difference {K : Type*} [Field K] {x y : K}
    (hx : x ^ 2 = x + 1) (hy : y ^ 2 = y + 1) (n : ℕ) :
    x ^ n - y ^ n = (x - y) * (n.fib : K) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h ih =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, ← h, ← ih, pow_add, pow_add y, hx, hy,
      pow_succ, pow_succ]
    ring

lemma index_dvd_of_fib_dvd {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ p.fib) (hk : q ∣ k.fib) : p ∣ k := by
  by_contra h
  have hcop := hp.coprime_iff_not_dvd.mpr h
  have he := Nat.dvd_gcd hd hk
  rw [← Nat.fib_gcd, hcop.gcd_eq_one, Nat.fib_one] at he
  exact hq.not_dvd_one he

/-- Frobenius fixes or swaps the two roots of X² - X - 1. Comparing their
powers gives a zero of the Fibonacci recurrence modulo q. -/
lemma prime_fib_neighbour {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    q ∣ (q - 1).fib ∨ q ∣ (q + 1).fib := by
  let _ : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  have h2 : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := K) (n := 2)]
    rw [ne_eq, CharP.cast_eq_zero_iff K q, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two]
    exact hq2
  have h5 : (5 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := K) (n := 5)]
    rw [ne_eq, CharP.cast_eq_zero_iff K q, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)]
    exact hq5
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (show 0 < 2 by decide)
  let x := (1 + s) / 2
  let y := 1 - x
  have hx2 : x * 2 = 1 + s := (div_mul_cancel₀ (1 + s) h2)
  have hx : x ^ 2 = x + 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination (2 * x + s - 1) * hx2 + hs
  have hy : y ^ 2 = y + 1 := by
    dsimp only [y]
    linear_combination hx
  have hxy : x - y ≠ 0 := by
    have h : x - y = s := by
      dsimp only [y]
      linear_combination hx2
    rw [h]
    exact fun h0 => h5 (by rw [← hs, h0]; simp)
  have hz : ∀ n : ℕ, x ^ n = y ^ n → q ∣ n.fib := by
    intro n hn
    apply (CharP.cast_eq_zero_iff K q _).mp
    apply mul_left_cancel₀ hxy
    rw [mul_zero, ← fib_root_difference hx hy, hn, sub_self]
  have hfx : (x ^ q) ^ 2 = x ^ q + 1 := by
    rw [← pow_mul, Nat.mul_comm q 2, pow_mul, hx, add_pow_char, one_pow]
  have hfy : y ^ q = 1 - x ^ q := by
    rw [show y = 1 - x from rfl, sub_pow_char, one_pow]
  have he : (x ^ q - x) * (x ^ q - y) = 0 := by
    dsimp only [y]
    linear_combination hfx - hx
  rcases _root_.mul_eq_zero.mp he with h | h
  · left
    apply hz
    have x0 : x ≠ 0 := by intro he; rw [he] at hx; simp at hx
    have y0 : y ≠ 0 := by intro he; rw [he] at hy; simp at hy
    have h₁ : x ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ x0
      rw [pow_sub_one_mul hq.ne_zero, one_mul]
      exact sub_eq_zero.mp h
    have h₂ : y ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ y0
      rw [pow_sub_one_mul hq.ne_zero, one_mul, hfy, sub_eq_zero.mp h]
    rw [h₁, h₂]
  · right
    apply hz
    rw [pow_succ, pow_succ, hfy, sub_eq_zero.mp h]
    dsimp only [y]
    ring

/-- A prime divisor of F_p at a prime index p > 5 is ±1 modulo 2p. -/
lemma factor_classes {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hd : q ∣ p.fib) : 2 * p ∣ q - 1 ∨ 2 * p ∣ q + 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := index_dvd_of_fib_dvd hp hq hd (show 2 ∣ (3 : ℕ).fib by decide)
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    have h := index_dvd_of_fib_dvd hp hq hd (show 5 ∣ (5 : ℕ).fib by decide)
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hc := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  rcases prime_fib_neighbour hq hq2 hq5 with h | h
  · exact .inl (hc.mul_dvd_of_dvd_of_dvd (by omega) (index_dvd_of_fib_dvd hp hq hd h))
  · exact .inr (hc.mul_dvd_of_dvd_of_dvd (by omega) (index_dvd_of_fib_dvd hp hq hd h))

/-- For p = 2t + 1, the identity F_p = F_t² + F_(t+1)² supplies a
square root of -1 modulo q. -/
lemma factor_mod_four {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hd : q ∣ p.fib) : q % 4 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hqodd : q % 2 = 1 := by
    have hpbig : 2 * p ≤ q + 1 := by
      rcases factor_classes hp hp5 hq hd with h | h
      · have hq2 := hq.two_le
        have := Nat.le_of_dvd (show 0 < q - 1 by omega) h
        omega
      · exact Nat.le_of_dvd (by omega) h
    apply Nat.odd_iff.mp
    exact hq.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have htn : ((t + 1).fib : ZMod q) ≠ 0 := by
    intro h
    have hdiv := index_dvd_of_fib_dvd hp hq hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have := Nat.le_of_dvd (show 0 < t + 1 by omega) hdiv
    omega
  have hs : (t.fib : ZMod q) * t.fib + ((t + 1).fib : ZMod q) * (t + 1).fib = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.fib_add,
      show t + t + 1 = p by omega]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(t.fib : ZMod q) / ((t + 1).fib : ZMod q), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 htn), neg_one_mul, sq, sq]
    exact (eq_neg_of_add_eq_zero_left hs).symm
  have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a245046.R2.lean#L40-L50 (via LTS Wiki)
theorem lucas_identity (j : ℕ) :
    (2 * (Nat.fib (j + 1) : ℤ) - (Nat.fib j : ℤ)) ^ 2 - 5 * (Nat.fib j : ℤ) ^ 2 =
      4 * (-1 : ℤ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    change (2 * (Nat.fib (j + 2) : ℤ) - (Nat.fib (j + 1) : ℤ)) ^ 2 -
      5 * (Nat.fib (j + 1) : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ (j + 1)
    rw [Nat.fib_add_two, pow_succ (-1 : ℤ) j]
    push_cast
    linear_combination -ih

/-- Write D for the Lucas number at the even index a. Its doubling rule
keeps D congruent to 3 modulo 4 along positive powers of two starting at 2. -/
lemma lucas_even_double {a : ℕ} (ha : Even a) :
    let D := 2 * (a + 1).fib - a.fib
    (2 * a).fib = a.fib * D ∧ (2 * a + 1).fib + 1 = (a + 1).fib * D ∧
      (2 * (2 * a + 1).fib - (2 * a).fib) + 2 = D ^ 2 := by
  intro D
  have h := lucas_identity a
  rw [ha.neg_one_pow, mul_one] at h
  have hab : (2 * (a + 1).fib - a.fib : ℕ) = D := rfl
  have hcast : (D : ℤ) = 2 * ((a + 1).fib : ℤ) - (a.fib : ℤ) := by
    have := @Nat.fib_le_fib_succ a
    rw [← hab, Nat.cast_sub (by omega)]
    norm_num
  have h0 : (2 * a).fib = a.fib * D := Nat.fib_two_mul a
  have h1 : (2 * a + 1).fib + 1 = (a + 1).fib * D := by
    rw [Nat.fib_two_mul_add_one]
    have h1' : ((a + 1).fib : ℤ) ^ 2 + (a.fib : ℤ) ^ 2 + 1 = ((a + 1).fib : ℤ) * (D : ℤ) := by
      rw [hcast]
      linarith
    exact_mod_cast h1'
  refine ⟨h0, h1, ?_⟩
  have hl : 2 * (2 * a + 1).fib + 2 = D ^ 2 + (2 * a).fib := by
    rw [show 2 * (2 * a + 1).fib + 2 = 2 * ((2 * a + 1).fib + 1) by omega, h1, h0, ← mul_assoc,
      sq D, ← Nat.add_mul]
    have := @Nat.fib_le_fib_succ a
    rw [show D + a.fib = 2 * (a + 1).fib by omega]
  have := @Nat.fib_le_fib_succ (2 * a)
  omega

lemma lucas_pow_two_mod (j : ℕ) :
    let a := 2 * 2 ^ j
    (2 * (a + 1).fib - a.fib) % 4 = 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    let a := 2 * 2 ^ j
    let D := 2 * (a + 1).fib - a.fib
    change D % 4 = 3 at ih
    rw [pow_succ']
    have ha : Even a := even_two_mul _
    have h := (lucas_even_double ha).2.2
    have h2 : D ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, ih]
    change (2 * (2 * a + 1).fib - (2 * a).fib) % 4 = 3
    change (2 * (2 * a + 1).fib - (2 * a).fib) + 2 = D ^ 2 at h
    omega

lemma three_mod_factor (n : ℕ) (h : n % 4 = 3) : ∃ q ∈ n.primeFactors, q % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨n, Nat.mem_primeFactors.mpr ⟨hp, dvd_refl _, hp.ne_zero⟩, h⟩
    obtain ⟨a, b, ha, hb, he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    have hcases : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [← he, Nat.mul_mod] at h
      by_contra! hh
      have ha2 : a % 4 ≤ 2 := by omega
      have hb2 : b % 4 ≤ 2 := by omega
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at h
    rcases hcases with h' | h'
    · obtain ⟨q, hq, h3⟩ := ih a ha h'
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hp, hd.trans ⟨b, he.symm⟩, by omega⟩, h3⟩
    · obtain ⟨q, hq, h3⟩ := ih b hb h'
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      exact ⟨q, Nat.mem_primeFactors.mpr
        ⟨hp, hd.trans ⟨a, he.symm.trans (Nat.mul_comm _ _)⟩, by omega⟩, h3⟩

/-- After 2a steps the pair of successive terms has changed sign modulo D. -/
lemma lucas_shift {a : ℕ} (ha : Even a) (ha0 : 0 < a) (u : ℕ) :
    let D := 2 * (a + 1).fib - a.fib
    ((2 * a * u).fib : ZMod D) = 0 ∧ ((2 * a * u + 1).fib : ZMod D) = (-1) ^ u := by
  intro D
  have h0 : ((2 * a).fib : ZMod D) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ⟨a.fib, (lucas_even_double ha).1.trans (Nat.mul_comm _ _)⟩
  have h1 : ((2 * a + 1).fib : ZMod D) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := ZMod D), ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      ⟨(a + 1).fib, (lucas_even_double ha).2.1.trans (Nat.mul_comm _ _)⟩
  induction u with
  | zero => simp
  | succ u ih =>
    constructor
    · rw [show 2 * a * (u + 1) = 2 * a * u + (2 * a - 1) + 1 by rw [mul_add, mul_one]; omega,
        Nat.fib_add, Nat.sub_add_cancel (by omega)]
      push_cast
      rw [ih.1, h0, zero_mul, mul_zero, add_zero]
    · rw [mul_add, mul_one, Nat.fib_add]
      push_cast
      rw [ih.1, ih.2, h1, zero_mul, zero_add, pow_succ]

/-- Write the odd index as 2au ± 1, with a = 2^(j+1) and u odd.
Then F_n is -1 modulo L_a, which has a prime divisor congruent to 3 modulo 4. -/
theorem odd_not_square {n : ℕ} (ho : Odd n) (hn : 1 < n) : ¬ IsSquare n.fib := by
  have hcon : ∃ k : ℕ, 0 < k ∧ (n = 4 * k + 1 ∨ n + 1 = 4 * k) := by
    have := Nat.odd_iff.mp ho
    by_cases h : n % 4 = 1
    · exact ⟨n / 4, by omega, .inl (by omega)⟩
    · exact ⟨(n + 1) / 4, by omega, .inr (by omega)⟩
  obtain ⟨k, hk, he⟩ := hcon
  obtain ⟨j, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  let a := 2 * 2 ^ j
  let D := 2 * (a + 1).fib - a.fib
  have hku' : 4 * k = 2 * a * u := by rw [hku]; unfold a; ring
  have h0 : 0 < a := by unfold a; positivity
  have hz := lucas_shift (a := a) (even_two_mul _) h0 u
  dsimp only at hz
  rw [hu.neg_one_pow] at hz
  rw [hku'] at he
  have hneg : (n.fib : ZMod D) = -1 := by
    rcases he with h | h
    · rw [h]; exact hz.2
    · have hz' : ((n + 1).fib : ZMod D) = 0 := by rw [h]; exact hz.1
      have hz'' : ((n + 2).fib : ZMod D) = -1 := by
        rw [show n + 2 = 2 * a * u + 1 by omega]; exact hz.2
      rw [Nat.fib_add_two, Nat.cast_add, hz', add_zero] at hz''
      exact hz''
  obtain ⟨q, hq, hq3⟩ := three_mod_factor D (lucas_pow_two_mod j)
  rintro ⟨x, hx⟩
  apply Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq _ hq3
  exact ⟨(x : ZMod D), by rw [← Nat.cast_mul, ← hx, hneg]⟩

lemma odd_pell {n : ℕ} (ho : Odd n) :
    (5 * n.fib ^ 2 - 4).sqrt ^ 2 + 4 = 5 * n.fib ^ 2 := by
  let z := 2 * ((n + 1).fib : ℤ) - (n.fib : ℤ)
  have he : (z.natAbs : ℤ) ^ 2 + 4 = 5 * (n.fib : ℤ) ^ 2 := by
    have h := lucas_identity n
    rw [ho.neg_one_pow] at h
    rw [Int.natAbs_sq]
    dsimp only [z]
    linarith
  have he' : z.natAbs ^ 2 + 4 = 5 * n.fib ^ 2 := by exact_mod_cast he
  rw [← he', Nat.add_sub_cancel, Nat.sqrt_eq']

lemma fib_height (n : ℕ) : n.fib < 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h ih =>
    rw [Nat.fib_add_two, pow_succ]
    have hlt := Nat.fib_le_fib_succ (n := n)
    omega

lemma fib_injective_large {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (he : n.fib = m.fib) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (((Nat.fib_lt_fib hn).mpr h).ne he)
  · exact h
  · exact False.elim (((Nat.fib_lt_fib hm).mpr h).ne he.symm)

/-- The index divides q² - 1 for every prime factor q. -/
lemma divides_square_sub {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hd : q ∣ p.fib) : p ∣ q ^ 2 - 1 := by
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
  rw [hsq]
  rcases factor_classes hp hp5 hq hd with h | h
  · exact dvd_mul_of_dvd_right ((Nat.dvd_mul_left p 2).trans h) _
  · exact dvd_mul_of_dvd_left ((Nat.dvd_mul_left p 2).trans h) _

lemma large_common_prime {p q r : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hr : r.Prime) (he : p.fib = q * r) :
    Nat.log 2 p.fib < (Nat.gcd (q ^ 2 - 1) (r ^ 2 - 1)).primeFactors.sup id := by
  have hqd : q ∣ p.fib := ⟨r, he⟩
  have hrd : r ∣ p.fib := ⟨q, he.trans (Nat.mul_comm _ _)⟩
  have hq2 : 1 < q ^ 2 := by nlinarith [hq.two_le]
  have hmem : p ∈ (Nat.gcd (q ^ 2 - 1) (r ^ 2 - 1)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd (divides_square_sub hp hp5 hq hqd)
      (divides_square_sub hp hp5 hr hrd), (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
  have hf0 := (Nat.fib_pos.mpr hp.pos).ne'
  exact (Nat.log_lt_of_lt_pow hf0 (fib_height p)).trans_le (Finset.le_sup (f := id) hmem)

lemma pell_entry {n p q : ℕ} (hn : n.Prime) (h5 : 5 < n)
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hu : q < p ^ 2)
    (he : n.fib = p * q) :
    let m := n.fib
    (5 * m ^ 2 - 4).sqrt ^ 2 + 4 = 5 * m ^ 2 ∧
        ∃ d ∈ m.divisorsAntidiagonal,
          d.1.Prime ∧ d.2.Prime ∧ d.1 < d.2 ∧ d.2 < d.1 ^ 2 ∧
          d.1 % 4 = 1 ∧ d.2 % 4 = 1 ∧
          (Nat.log 2 m < (Nat.gcd (d.1 ^ 2 - 1) (d.2 ^ 2 - 1)).primeFactors.sup id) := by
  have hm := (Nat.fib_pos.mpr hn.pos).ne'
  exact ⟨odd_pell (hn.odd_of_ne_two (by omega)), (p, q),
      Nat.mem_divisorsAntidiagonal.mpr ⟨he.symm, hm⟩, hp, hq, hlt, hu,
      factor_mod_four hn h5 hp ⟨q, he⟩, factor_mod_four hn h5 hq ⟨p, he.trans (Nat.mul_comm _ _)⟩,
      large_common_prime hn h5 hp hq he⟩

/-- After removing indices giving primes and the doubles of those indices,
n ↦ F_n injects the remaining rough indices into the Pell products. -/
theorem count_rough (N : ℕ) :
    let S := (Finset.Icc 3 N).filter fun n => n.fib < n.fib.minFac ^ 3
    let T := (Finset.Icc 3 N).filter fun n => n.fib.Prime
    let P := (Finset.range (2 ^ N : ℕ)).filter fun m =>
      (5 * m ^ 2 - 4).sqrt ^ 2 + 4 = 5 * m ^ 2 ∧
        ∃ d ∈ m.divisorsAntidiagonal,
          d.1.Prime ∧ d.2.Prime ∧ d.1 < d.2 ∧ d.2 < d.1 ^ 2 ∧
          d.1 % 4 = 1 ∧ d.2 % 4 = 1 ∧
          (Nat.log 2 m < (Nat.gcd (d.1 ^ 2 - 1) (d.2 ^ 2 - 1)).primeFactors.sup id)
    S.card ≤ P.card + 2 * T.card := by
  intro S T P
  let I := T ∪ T.image (fun a => 2 * a)
  have hI : I.card ≤ 2 * T.card := by
    have him : (T.image (fun a => 2 * a)).card ≤ T.card := Finset.card_image_le
    have hu := Finset.card_union_le T (T.image (fun a => 2 * a))
    unfold I
    omega
  have hP : (S \ I).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn Nat.fib
    · intro n hn
      obtain ⟨hs, hni⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hs
      obtain ⟨h3, hN⟩ := Finset.mem_Icc.mp hi
      have hcomp : ¬ n.fib.Prime := fun hf => hni
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hf⟩))
      have hn5 : 5 < n := by
        by_contra! h
        apply hcomp
        interval_cases n <;> decide
      have hfn : 1 < n.fib := by have := Nat.le_fib_add_one n; omega
      by_cases hp : n.Prime
      · have hns := odd_not_square (hp.odd_of_ne_two (by omega)) hp.one_lt
        rcases rough_alternatives hfn hr hns with hf | ⟨q, r, hq, hr, hlt, hu, he⟩
        · exact False.elim (hcomp hf)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            ((fib_height n).trans_le (Nat.pow_le_pow_right (by decide) hN)),
            pell_entry hp (by omega) hq hr hlt hu he⟩
      · obtain ⟨a, he, hf, _⟩ := shape_of_composite_rough (by omega) hp hr
        have hat : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega, by omega⟩, hf⟩
        exact False.elim (hni (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, hat, he.symm⟩)))
    · intro n hn m hm he
      have hn3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1).1
      have hm3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1).1
      exact fib_injective_large (by omega) (by omega) he
  have hsub : S ⊆ S \ I ∪ I := by
    intro n hn
    by_cases h : n ∈ I
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, h⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ I)
  omega

theorem unbounded_primes (hrough : H1) (hpairs : H2) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p.fib.Prime := by
  obtain ⟨C, hC⟩ := hpairs
  obtain ⟨k, hk⟩ := hrough (C + 2 * (max B 6 + 1))
  have h := count_rough (4 ^ k)
  dsimp only at h
  have hP := hC k
  by_contra hno
  have hsub : ((Finset.Icc 3 (4 ^ k : ℕ)).filter fun n => n.fib.Prime) ⊆
      Finset.range (max B 6 + 1) := by
    intro n hn
    obtain ⟨_, hf⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_range.mpr
    by_contra! hbig
    exact hno ⟨n, by omega, prime_index (by omega) hf, hf⟩
  have ht := Finset.card_le_card hsub
  rw [Finset.card_range] at ht
  omega

theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R2.H1 := by
  intro hrough hpairs B
  obtain ⟨p, hB, hp, hf⟩ := unbounded_primes hrough hpairs B
  refine ⟨p, hB, hp, p.fib, ⟨hf, dvd_refl _, ?_⟩, ?_⟩
  · intro j hj hlt hd
    exact hlt.not_ge (Nat.le_of_dvd hj (index_dvd_of_fib_dvd hp hf (dvd_refl _) hd))
  · intro q hq
    exact (Nat.prime_dvd_prime_iff_eq hq.1 hf).mp hq.2.1

end OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R2_H1_R1
