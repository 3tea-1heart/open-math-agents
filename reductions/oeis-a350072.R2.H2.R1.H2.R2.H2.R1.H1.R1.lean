import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2_H2_R1
import Mathlib

-- Reduction oeis-a350072.R2.H2.R1.H2.R2.H2.R1.H1.R1 of step oeis-a350072.R2.H2.R1.H2.R2.H2.R1.H1
-- Credit: @neurofoo

namespace OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H2_R1_H1_R1

open Finset
open OMA.S_oeis_a350072 (nextPrime)

-- Source: https://oeis.org/A350072
/-!
In the support {2,p}, let q be the prime after p. An odd power of
q can be one less than a power of two only if its exponent is one.
Thus q is a Mersenne prime, with exponent 2e+1, and p ≥ 2^(2e).

If the other geometric sum has composite length t, both factors
from a nontrivial factorization of t exceed p², so both must
contain q. Modulo q the second factor is its length, impossible.
This forces t prime and then removes the factor 3 altogether.

The size comparison now gives 2e(t-1-b) < b, forcing t > 2e+1.
In particular t is a distinct odd prime dividing one of 2^e ± 1.
If q-p were a power of two, then p^(2e+1) would be -1 modulo q,
contradicting p^t = 1 modulo q since t is odd.
-/

/-- The second length divides the smaller factor of (q-1)/2. -/
def H1 : Prop :=
  ∀ p e t b : ℕ, p.Prime → 3 ≤ p → 0 < e → (2*e+1).Prime →
    let q := nextPrime p
    q.Prime → p < q → q < 2*p → q%24 = 7 → q+1 = 2^(2*e+1) →
    2*e+1 ∣ q-1 → 2^(2*e) ≤ p →
    t.Prime → 5 ≤ t → Odd t → 2*e+1 < t → t ∣ q-1 →
    t ∣ 2^e-1 → t ≤ 2^e-1 →
    1 ≤ b → b ≤ t-2 → 2*e*(t-1-b) < b →
    (∀ u : ℕ, q-p ≠ 2^u) → q^b ∣ p^(q-1)-1 →
    (∑ j ∈ range t, p^j) ≠ q^b

/-- The second length divides the larger factor of (q-1)/2. -/
def H2 : Prop :=
  ∀ p e t b : ℕ, p.Prime → 3 ≤ p → 0 < e → (2*e+1).Prime →
    let q := nextPrime p
    q.Prime → p < q → q < 2*p → q%24 = 7 → q+1 = 2^(2*e+1) →
    2*e+1 ∣ q-1 → 2^(2*e) ≤ p →
    t.Prime → 5 ≤ t → Odd t → 2*e+1 < t → t ∣ q-1 →
    t ∣ 2^e+1 → t ≤ 2^e+1 →
    1 ≤ b → b ≤ t-2 → 2*e*(t-1-b) < b →
    (∀ u : ℕ, q-p ≠ 2^u) → q^b ∣ p^(q-1)-1 →
    (∑ j ∈ range t, p^j) ≠ q^b

-- Credit: @sbkoth
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a350072.R2.H2.R1.H2.R2.H2.R1.lean#L55-L64 (via LTS Wiki)
lemma geom_two_eq (e : ℕ) :
    (∑ j ∈ Finset.range (2 * e + 1), (2 : ℕ) ^ j) + 1 = 2 ^ (2 * e + 1) := by
  have h : (∑ j ∈ Finset.range (2 * e + 1), (2 : ℕ) ^ j) * 1 + 1 = 2 ^ (2 * e + 1) := by
    have := Nat.geomSum_eq (by decide : 2 ≤ 2) (2 * e + 1)
    have h2 : 1 ≤ 2 ^ (2 * e + 1) := Nat.one_le_pow _ _ (by decide)
    have h' := congrArg (· + 1) this
    rw [show (2 - 1 : ℕ) = 1 by decide] at h'
    simp only [Nat.div_one] at h'
    rw [Nat.sub_add_cancel h2] at h'; simpa using h'
  simpa using h

lemma odd_power_factor (q : ℕ) (odd : Odd q) (k : ℕ) :
    ∃ w : ℕ, q^(2*k+1)+1 = (q+1)*(2*w+1) := by
  obtain ⟨u,hu⟩ := odd
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    have h : q^(2*k+1) = q + 2*(q+1)*w := by
      rw [show (q+1)*(2*w+1) = q + 2*(q+1)*w + 1 by ring] at hw
      omega
    refine ⟨q^2*w + q*u, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, h, hu]
    ring

lemma odd_power_two {q b n : ℕ} (odd : Odd q) (ob : Odd b)
    (h : q^b+1 = 2^n) : q+1 = 2^n := by
  obtain ⟨k,hk⟩ := ob
  obtain ⟨w,hw⟩ := odd_power_factor q odd k
  rw [hk, hw] at h
  have d : 2*w+1 ∣ 2^n := ⟨q+1, by rw [← h, mul_comm]⟩
  have co := (Nat.coprime_two_left.mpr (show Odd (2*w+1) from ⟨w,rfl⟩)).pow_left n
  have one : 2*w+1 = 1 := by
    have dv : 2*w+1 ∣ 1 := by
      apply co.symm.dvd_of_dvd_mul_left
      rw [mul_one]
      exact d
    exact Nat.eq_one_of_dvd_one dv
  rw [one, mul_one] at h
  exact h

-- Credit: @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a350072.R1.lean#L16-L93
-- Generalize the prime-length proof to allow a small extra factor.
lemma geom_blocks (p a b : ℕ) :
    (∑ i ∈ range (a * b), p ^ i) =
      (∑ i ∈ range a, p ^ i) * ∑ j ∈ range b, (p ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    simp_rw [pow_add, ← mul_sum, ← pow_mul]
    ring

lemma geom_mono_length (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ range a, p ^ i) ≤ ∑ i ∈ range b, p ^ i :=
  sum_le_sum_of_subset (range_mono hab)

lemma geom_large {p r : ℕ} (hp : 1 < p) (hr : 1 < r) :
    1 < ∑ i ∈ range r, p ^ i := by
  have h := geom_mono_length p (show 2 ≤ r by omega)
  simp [sum_range_succ] at h
  omega

lemma geom_mod_pow {p q d : ℕ} (h : q ∣ ∑ i ∈ range d, p ^ i) :
    (p : ZMod q) ^ d = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at hz
  have he := geom_sum_mul (p : ZMod q) d
  rw [hz, zero_mul] at he
  exact sub_eq_zero.mp he.symm

lemma above_square (x : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    x^2 < ∑ j ∈ range d, x^j := by
  have h := geom_mono_length x hd
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, pow_zero, pow_one] at h
  omega

lemma forced {q x A b : ℕ} (hq : q.Prime) (pos : 0 < A) (big : A < x)
    (d : x ∣ A*q^b) : q ∣ x := by
  by_contra bad
  have free := (hq.coprime_iff_not_dvd.mpr bad).symm.pow_right b
  exact (not_le_of_gt big) (Nat.le_of_dvd pos (free.dvd_of_dvd_mul_right d))

theorem prime_length {p q n A b : ℕ} (hp : 1 < p) (hq : q.Prime)
    (hn : 1 < n) (odd : Odd n) (lt : n < q)
    (pos : 0 < A) (small : A ≤ p^2)
    (eq : (∑ i ∈ range n, p^i) = A*q^b) : n.Prime := by
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have dr : r ∣ n := Nat.minFac_dvd _
  have rd := Nat.odd_iff.mp (odd.of_dvd_nat dr)
  have rl : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨k,hk⟩ := dr
  by_cases one : k = 1
  · rw [one, mul_one] at hk
    rw [hk]
    exact hr
  have dk : k ∣ n := ⟨r, by rw [hk, mul_comm]⟩
  have kd := Nat.odd_iff.mp (odd.of_dvd_nat dk)
  have kl : 3 ≤ k := by omega
  have kq := lt_of_le_of_lt (Nat.le_of_dvd (show 0 < n by omega) dk) lt
  rw [hk, geom_blocks] at eq
  have qleft : q ∣ ∑ i ∈ range r, p^i := by
    apply forced (b := b) hq pos (lt_of_le_of_lt small (above_square p rl))
    rw [← eq]
    exact dvd_mul_right _ _
  have qright : q ∣ ∑ i ∈ range k, (p^r)^i := by
    have le : p ≤ p^r := by
      simpa using Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ r by omega)
    have big := lt_of_le_of_lt (Nat.pow_le_pow_left le 2) (above_square (p^r) kl)
    apply forced (b := b) hq pos (lt_of_le_of_lt small big)
    rw [← eq]
    exact dvd_mul_left _ _
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 qright
  push_cast at hz
  rw [geom_mod_pow qleft] at hz
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
  have d := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega) kq) d)

lemma avoids_three {t : ℕ} (p : ℕ) (pt : t.Prime) (ht : 5 ≤ t) :
    ¬ 3 ∣ ∑ i ∈ range t, p^i := by
  intro d
  let : Fact t.Prime := ⟨pt⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have pow1 := geom_mod_pow d
  have nz : (p : ZMod 3) ≠ 0 := by
    intro hp
    rw [hp, zero_pow pt.ne_zero] at pow1
    exact zero_ne_one pow1
  have ne : (p : ZMod 3) ≠ 1 := by
    intro hp
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 d
    push_cast at hz
    rw [hp] at hz
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have div := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pt).mp div
    omega
  have ord : orderOf (p : ZMod 3) = t := orderOf_eq_prime pow1 ne
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at div
  have := Nat.le_of_dvd (by decide : 0 < 3-1) div
  omega

/-- The preceding prime cannot lie a power of two below q. -/
lemma gap_obstruction {p q t e : ℕ} (large : 2 < q) (lt : p < q)
    (mers : q+1 = 2^(2*e+1)) (odd : Odd t)
    (d : q ∣ ∑ i ∈ range t, p^i) :
    ∀ u : ℕ, q-p ≠ 2^u := by
  intro u h
  have root := geom_mod_pow d
  have q0 : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (dvd_refl q)
  have tw : (2 : ZMod q)^(2*e+1) = 1 := by
    have h1 : ((q+1 : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, q0, zero_add]
    rw [mers] at h1
    push_cast at h1
    exact h1
  have neg : (p : ZMod q) = -((2 : ZMod q)^u) := by
    have sum : p+2^u = q := by omega
    have hz : ((p+2^u : ℕ) : ZMod q) = 0 := by rw [sum]; exact q0
    push_cast at hz
    linear_combination hz
  have pw : ((2 : ZMod q)^u)^(2*e+1) = 1 := by
    rw [← pow_mul, mul_comm u (2*e+1), pow_mul, tw, one_pow]
  have pm : (p : ZMod q)^(2*e+1) = -1 := by
    rw [neg, (show Odd (2*e+1) from ⟨e,rfl⟩).neg_pow, pw]
  have bad : (-1 : ZMod q)^t = 1 := by
    rw [← pm, ← pow_mul, mul_comm (2*e+1) t, pow_mul, root, one_pow]
  rw [odd.neg_pow, one_pow] at bad
  have two : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination bad.symm
  exact (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_eq_zero_iff _ _).mp two)

lemma size_gap {p q t e b : ℕ} (hp : 1 < p) (ht : 5 ≤ t)
    (ber : q < 2*p) (high : 2^(2*e) ≤ p) (upper : b ≤ t-2)
    (eq : (∑ i ∈ range t, p^i) = q^b) : 2*e*(t-1-b) < b := by
  have last : p^(t-1) < q^b := by
    have pos := geom_large hp (show 1 < t-1 by omega)
    calc
      p^(t-1) < (∑ i ∈ range (t-1), p^i) + p^(t-1) := by omega
      _ = q^b := by rw [← sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ t), eq]
  by_contra! bad
  have le : 2^b ≤ p^(t-1-b) := calc
    2^b ≤ 2^(2*e*(t-1-b)) := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    _ = (2^(2*e))^(t-1-b) := pow_mul _ _ _
    _ ≤ p^(t-1-b) := Nat.pow_le_pow_left high _
  apply (not_le_of_gt last)
  calc
    q^b ≤ (2*p)^b := Nat.pow_le_pow_left ber.le _
    _ = 2^b * p^b := mul_pow _ _ _
    _ ≤ p^(t-1-b) * p^b := Nat.mul_le_mul_right _ le
    _ = p^(t-1) := by rw [← pow_add, show t-1-b+b = t-1 by omega]

lemma two_factors {q e t : ℕ} (he : 0 < e) (pt : t.Prime) (ht : 5 ≤ t)
    (mers : q+1 = 2^(2*e+1)) (d : t ∣ q-1) :
    (t ∣ 2^e-1 ∧ t ≤ 2^e-1) ∨ (t ∣ 2^e+1 ∧ t ≤ 2^e+1) := by
  have lo : 1 < 2^e := one_lt_pow₀ (by decide : (1 : ℕ) < 2) he.ne'
  have id : 2*((2^e-1)*(2^e+1)) + 2 = (2^e)^2*2 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le lo.le
    rw [ha, show 1+a-1=a by omega]
    ring
  rw [pow_succ, mul_comm 2 e, pow_mul] at mers
  have prod : q-1 = 2*((2^e-1)*(2^e+1)) := by omega
  rw [prod] at d
  have not2 : ¬ t ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rcases pt.dvd_mul.mp ((pt.dvd_mul.mp d).resolve_left not2) with dm|dp
  · exact Or.inl ⟨dm,Nat.le_of_dvd (by omega) dm⟩
  exact Or.inr ⟨dp,Nat.le_of_dvd (Nat.succ_pos _) dp⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro minus plus p e f a c b pp hp he hf
  dsimp only
  set q := nextPrime p
  set t := 2*f+1 with htf
  intro pq lt ber modq oc hc hb ha cap dn dt eq1 eq2
  have ht : 5 ≤ t := by omega
  have ot : Odd t := ⟨f,rfl⟩
  have qpos : 0 < q-1 := by omega
  have nt : 2*e+1 < q := by have := Nat.le_of_dvd qpos dn; omega
  have tq : t < q := by have := Nat.le_of_dvd qpos dt; omega
  have pn : (2*e+1).Prime := by
    apply prime_length (p := 2) (A := 1) (b := c) (by decide) pq
      (by omega) ⟨e,rfl⟩ nt (by decide) (by decide)
    rw [one_mul]
    exact eq1
  have mers : q+1 = 2^(2*e+1) := by
    have u := geom_two_eq e
    rw [eq1] at u
    exact odd_power_two (Nat.odd_iff.mpr (by omega : q%2=1)) oc u
  have single : c = 1 := by
    have m := geom_two_eq e
    rw [eq1, ← mers] at m
    by_contra bad
    have le := Nat.pow_le_pow_right pq.pos (show 2 ≤ c by omega)
    have big : q < q^2 := by
      simpa [pow_two] using (Nat.mul_lt_mul_of_pos_left pq.one_lt pq.pos)
    omega
  rw [single] at cap
  have base : 2^(2*e) ≤ p := by
    have m := mers
    rw [pow_succ] at m
    omega
  have small : 3^a ≤ p^2 := calc
    3^a ≤ 3^(2*e) := Nat.pow_le_pow_right (by decide : 0 < 3) ha
    _ ≤ (2^2)^(2*e) := Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 2^2) _
    _ = (2^(2*e))^2 := by rw [← pow_mul, mul_comm 2 (2*e), pow_mul]
    _ ≤ p^2 := Nat.pow_le_pow_left base 2
  have pt := prime_length pp.one_lt pq (show 1 < t by omega) ot tq
    (pow_pos (by decide : 0 < 3) a) small eq2
  have zero : a = 0 := by
    by_contra nonzero
    apply avoids_three p pt ht
    rw [eq2]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 nonzero) _
  rw [zero, pow_zero, one_mul] at eq2
  have upper : b ≤ t-2 := by omega
  have gap := size_gap pp.one_lt ht ber base upper eq2
  have span : 2*e+1 < t := by
    have v := Nat.mul_le_mul_left (2*e) (show 1 ≤ t-1-b by omega)
    rw [mul_one] at v
    omega
  have forbidden : ∀ u : ℕ, q-p ≠ 2^u := by
    apply gap_obstruction (by omega : 2 < q) lt mers ot
    rw [eq2]
    exact dvd_pow_self _ (by omega : b ≠ 0)
  -- The final divisibility follows as in @yuka30240's singleton_obstruction.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a350072.R1.lean#L144-L184
  have dpow : q^b ∣ p^(q-1)-1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one p dt)
    rw [← eq2, ← geom_sum_mul_of_one_le pp.one_le t]
    exact dvd_mul_right _ _
  rcases two_factors he pt ht mers dt with ⟨d,l⟩|⟨d,l⟩
  · exact minus p e t b pp hp he pn pq lt ber modq mers dn base pt ht ot span dt d l
      hb upper gap forbidden dpow eq2
  exact plus p e t b pp hp he pn pq lt ber modq mers dn base pt ht ot span dt d l
    hb upper gap forbidden dpow eq2

end OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H2_R1_H1_R1
