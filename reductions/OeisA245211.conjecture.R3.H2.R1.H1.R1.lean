import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1 (least prime `p₀ > 433`, `τ(n) ≤ 2(p₀ - 1)`, `n ≤ p₀^(τ(n)-1)`,
no two-prime `n` with smaller prime `≤ 439`, no `p^e q` or `p^e q²`). Removes **every `n` with at most two
prime factors**, so the rest has `ω(n) = 3` (H1) or `ω(n) ≥ 4` (H2).

* `n = p^k`: `F(p^k) ≡ 1 (mod p)`, while a fixed point has `F(p^k) = (k+2) p^k`.
* `n = p^e q^b`, `p < q` (here `e, b ≥ 3`): with `F(x) = ∑_{d ∣ x} d τ(d)`, a fixed point has
  `F(p^e) F(q^b) = T p^e q^b`, `T = (e+1)(b+1) + 1`. As `F(q^b) ≡ 1 (mod q)`, `q^b ∣ F(p^e)`: `F(p^e) = B q^b`,
  `B ≥ 1`, and `B F(q^b) = T p^e`. With `P = p - 1`, `Q = q - 1`, `P² F(p^e) = p^e G_p + 1`,
  `G_p = (e+1)P² + eP - 1` (same for `q`), one gets the identity `F(p^e) k = B G_p + T Q²` for the integer
  `k = T P² Q² - G_p G_q`, so `k ≥ 1` and `q^b ≤ G_p + T Q² < (T + 2e + 1) q²`. On the other side
  `p F(p^e) ≥ ((e+1)p + e) p^e` (`e ≥ 2`) and the same for `q` give `pq ≥ (e+1)b p + e(b+1) q + eb`, so
  `q > 2eb + e + b`. For `b = 3` this reads `7e + 3 < q < 6e + 6`, impossible for `e ≥ 2`; for `b ≥ 4`,
  `q² < T + 2e + 1 ≤ 2eb + e + b + 1 ≤ q`. No size bound on `p`, `q` or the exponents is used.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1

open Finset
open OeisA245211


/-- Linear-system bound: with `F(p^e) = B q^b`, `B ≥ 1`, the integer
`k = T P² Q² - G_p G_q` satisfies `F(p^e) k = B G_p + T Q²`, so `V ≤ G_p + T Q²`. -/
theorem v_bound (p q e b U V Fp Fq B : ℤ)
    (hp : 2 ≤ p) (he : 1 ≤ e) (hb : 1 ≤ b) (hV : 0 < V)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1)
    (h2 : (q - 1) ^ 2 * Fq = V * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + 1)
    (heq : Fp * Fq = ((e + 1) * (b + 1) + 1) * (U * V))
    (h3 : Fp = B * V) (hB : 1 ≤ B) :
    V ≤ ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + ((e + 1) * (b + 1) + 1) * (q - 1) ^ 2 := by
  obtain ⟨Gp, hGp⟩ : ∃ G : ℤ, G = (e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1 := ⟨_, rfl⟩
  obtain ⟨Gq, hGq⟩ : ∃ G : ℤ, G = (b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (e + 1) * (b + 1) + 1 := ⟨_, rfl⟩
  rw [← hGp] at h1 ⊢
  rw [← hGq] at h2
  rw [← hT] at heq ⊢
  have h4 : B * Fq = T * U := by
    have h5 : V * (B * Fq) = V * (T * U) := by
      rw [h3] at heq; linear_combination heq
    exact mul_left_cancel₀ hV.ne' h5
  have hid : Fp * (T * (p - 1) ^ 2 * (q - 1) ^ 2 - Gp * Gq) = B * Gp + T * (q - 1) ^ 2 := by
    linear_combination (T * (q - 1) ^ 2) * h1 + (Gp * B) * h2 - (Gp * Gq) * h3 - (Gp * (q - 1) ^ 2) * h4
  have hP : 1 ≤ p - 1 := by linarith
  have hGpos : 0 < Gp := by
    rw [hGp]
    have : (1 : ℤ) ≤ (p - 1) ^ 2 := by nlinarith
    nlinarith
  have hTpos : 0 < T := by
    rw [hT]; have := mul_pos (show (0:ℤ) < e + 1 by linarith) (show (0:ℤ) < b + 1 by linarith); linarith
  have hFp : 0 < Fp := by rw [h3]; exact mul_pos (by linarith) hV
  have hR : 0 < B * Gp + T * (q - 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hGpos) (mul_nonneg hTpos.le (sq_nonneg _))
  have hk : 0 < T * (p - 1) ^ 2 * (q - 1) ^ 2 - Gp * Gq := by
    rw [← hid] at hR
    exact pos_of_mul_pos_right hR hFp.le
  have hk1 : Fp ≤ Fp * (T * (p - 1) ^ 2 * (q - 1) ^ 2 - Gp * Gq) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ _ from hk) hFp.le
    linarith
  rw [hid, h3] at hk1
  have hB0 : 0 < B := by linarith
  have h6 : B * V ≤ B * (Gp + T * (q - 1) ^ 2) := by
    have : T * (q - 1) ^ 2 ≤ B * (T * (q - 1) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hB (mul_nonneg hTpos.le (sq_nonneg (q - 1)))
      linarith
    linarith
  exact le_of_mul_le_mul_left h6 hB0

/-- `p F(p^e) ≥ ((e+1) p + e) p^e` from the closed form, for `e ≥ 2`. -/
theorem f_lower (p e U Fp : ℤ) (hp : 2 ≤ p) (he : 2 ≤ e) (hU : 0 < U)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1) :
    ((e + 1) * p + e) * U ≤ p * Fp := by
  have hid : (p - 1) ^ 2 * (p * Fp - ((e + 1) * p + e) * U) = U * ((e - 1) * p - e) + p := by
    linear_combination p * h1
  have hnn : 0 ≤ U * ((e - 1) * p - e) := mul_nonneg hU.le (by nlinarith)
  have hpos : 0 < (p - 1) ^ 2 := by nlinarith
  have : 0 < (p - 1) ^ 2 * (p * Fp - ((e + 1) * p + e) * U) := by rw [hid]; linarith
  have := pos_of_mul_pos_right this hpos.le
  linarith

/-- Size step: `q > 2eb+e+b` and `V ≤ G_p + T (q-1)²` with `q^3 ≤ V` (and `q^4 ≤ V` if `b ≥ 4`) is impossible. -/
theorem core_tail (p q e b V : ℤ) (hp : 2 ≤ p) (hpq : p < q) (he : 2 ≤ e) (hb : 3 ≤ b)
    (hqlow : 2 * e * b + e + b + 1 ≤ q)
    (hvb : V ≤ ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + ((e + 1) * (b + 1) + 1) * (q - 1) ^ 2)
    (hV3 : q ^ 3 ≤ V) (hV4 : 4 ≤ b → q ^ 4 ≤ V) : False := by
  have hq2 : 3 ≤ q := by linarith
  have hsq : (p - 1) ^ 2 < q ^ 2 := by nlinarith only [hp, hpq]
  have hq1 : p - 1 < q ^ 2 := by nlinarith only [hp, hpq, hq2]
  have hA : (e + 1) * (p - 1) ^ 2 ≤ (e + 1) * q ^ 2 :=
    mul_le_mul_of_nonneg_left hsq.le (by linarith)
  have hB : e * (p - 1) ≤ e * q ^ 2 := mul_le_mul_of_nonneg_left hq1.le (by linarith)
  have hC : (q - 1) ^ 2 ≤ q ^ 2 := by nlinarith only [hq2]
  have hT0 : 0 ≤ (e + 1) * (b + 1) + 1 := by nlinarith only [he, hb]
  have hD : ((e + 1) * (b + 1) + 1) * (q - 1) ^ 2 ≤ ((e + 1) * (b + 1) + 1) * q ^ 2 :=
    mul_le_mul_of_nonneg_left hC hT0
  have hmain : V < ((e + 1) * (b + 1) + 1 + 2 * e + 1) * q ^ 2 := by
    linarith only [hvb, hA, hB, hD]
  have hq0 : 0 < q ^ 2 := by positivity
  rcases eq_or_lt_of_le hb with hb3 | hb4
  · subst hb3
    have h10 : q ^ 2 * q < q ^ 2 * (6 * e + 6) := by
      have : q ^ 3 = q ^ 2 * q := by ring
      nlinarith only [hmain, hV3, this]
    have h11 : q < 6 * e + 6 := lt_of_mul_lt_mul_left h10 hq0.le
    linarith only [h11, hqlow, he]
  · have hV4' := hV4 (by linarith)
    have h10 : q ^ 2 * q ^ 2 < q ^ 2 * ((e + 1) * (b + 1) + 1 + 2 * e + 1) := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      nlinarith only [hmain, hV4', this]
    have h11 : q ^ 2 < (e + 1) * (b + 1) + 1 + 2 * e + 1 := lt_of_mul_lt_mul_left h10 hq0.le
    have hL0 : 1 ≤ 2 * e * b + e + b + 1 := by nlinarith only [he, hb]
    have h12 : (2 * e * b + e + b + 1) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by linarith) hqlow 2
    have h13 : 2 * e * b + e + b + 1 ≤ (2 * e * b + e + b + 1) ^ 2 := by nlinarith only [hL0]
    have h14 : (e + 1) * (b + 1) + 1 + 2 * e + 1 ≤ 2 * e * b + e + b + 1 := by
      nlinarith only [he, hb4]
    linarith only [h11, h12, h13, h14]

/-- Integer core: no solution with `p < q`, `e ≥ 2`, `b ≥ 3`. -/
theorem core (p q e b U V Fp Fq B : ℤ)
    (hp : 2 ≤ p) (hpq : p < q) (he : 2 ≤ e) (hb : 3 ≤ b) (hU : 0 < U)
    (hV3 : q ^ 3 ≤ V) (hV4 : 4 ≤ b → q ^ 4 ≤ V)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1)
    (h2 : (q - 1) ^ 2 * Fq = V * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + 1)
    (heq : Fp * Fq = ((e + 1) * (b + 1) + 1) * (U * V))
    (h3 : Fp = B * V) (hB : 1 ≤ B) : False := by
  have hq2 : 3 ≤ q := by linarith
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hV3
  have hvb := v_bound p q e b U V Fp Fq B hp (by linarith) (by linarith) hV h1 h2 heq h3 hB
  have hlp := f_lower p e U Fp hp he hU h1
  have hlq := f_lower q b V Fq (by linarith) (by linarith) hV h2
  clear h1 h2 h3 hB
  have hc1 : 0 ≤ ((b + 1) * q + b) * V := mul_nonneg (by nlinarith only [hb, hq2]) hV.le
  have hc2 : 0 ≤ p * Fp := le_trans (mul_nonneg (by nlinarith only [he, hp]) hU.le) hlp
  have hprod : ((e + 1) * p + e) * U * (((b + 1) * q + b) * V) ≤ (p * Fp) * (q * Fq) :=
    mul_le_mul hlp hlq hc1 hc2
  have hUV : 0 < U * V := mul_pos hU hV
  have hr1 : ((e + 1) * p + e) * U * (((b + 1) * q + b) * V) =
      (((e + 1) * p + e) * ((b + 1) * q + b)) * (U * V) := by ring
  have hr2 : (p * Fp) * (q * Fq) = (p * q * ((e + 1) * (b + 1) + 1)) * (U * V) := by
    linear_combination (p * q) * heq
  rw [hr1, hr2] at hprod
  have h8 := le_of_mul_le_mul_right hprod hUV
  have hpq2 : (e + 1) * b * p + e * (b + 1) * q + e * b ≤ p * q := by
    have h9 : ((e + 1) * p + e) * ((b + 1) * q + b) =
        p * q * ((e + 1) * (b + 1)) + ((e + 1) * b * p + e * (b + 1) * q + e * b) := by ring
    have h10 : p * q * ((e + 1) * (b + 1) + 1) = p * q * ((e + 1) * (b + 1)) + p * q := by ring
    linarith only [h8, h9, h10]
  have heb : 0 ≤ e * b := by nlinarith only [he, hb]
  have hqlow : 2 * e * b + e + b + 1 ≤ q := by
    by_contra hc
    have hc' : q ≤ 2 * e * b + e + b := by linarith only [hc]
    have hp0 : 0 < p := by linarith
    have h11 : p * q ≤ p * (2 * e * b + e + b) := mul_le_mul_of_nonneg_left hc' hp0.le
    have h12 : e * (b + 1) * p < e * (b + 1) * q :=
      mul_lt_mul_of_pos_left hpq (by nlinarith only [he, hb])
    have h13 : p * (2 * e * b + e + b) = (e + 1) * b * p + e * (b + 1) * p := by ring
    linarith only [hpq2, h11, h12, h13, heb]
  exact core_tail p q e b V hp hpq he hb hqlow hvb hV3 hV4

theorem moment_eq {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

theorem full_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
    (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card)]
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

theorem card_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem full_prime_pow {r e : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) =
    ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := by
  rw [Nat.divisors_prime_pow hr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp [card_pow hr j, mul_comm]

theorem sum_closed (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      (r : ℤ) ^ e * (((e : ℤ) + 1) * ((r : ℤ) - 1) ^ 2 + (e : ℤ) * ((r : ℤ) - 1) - 1) + 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

/-- `F(r^e) ≡ 1 (mod r)`. -/
theorem sum_mod (r e : ℕ) : ∃ M, ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j = r * M + 1 := by
  refine ⟨∑ j ∈ Finset.range e, (j + 2) * r ^ j, ?_⟩
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, zero_add, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coprime_full {r e : ℕ} :
    Nat.Coprime r (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) := by
  obtain ⟨M, hM⟩ := sum_mod r e
  rw [hM, Nat.coprime_mul_left_add_right]
  exact Nat.coprime_one_right r

/-- No prime power is a fixed point. -/
theorem prime_pow_ne {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : a (p ^ k) ≠ p ^ k := by
  intro hf
  have hm := moment_eq (pow_ne_zero k hp.ne_zero)
  rw [hf, full_prime_pow hp, card_pow hp] at hm
  obtain ⟨M, hM⟩ := sum_mod p k
  rw [hM] at hm
  have h1 : p ∣ p ^ k + p ^ k * (k + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Dvd.dvd.add (dvd_pow_self p (by omega)) (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _)
  rw [← hm] at h1
  have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p M)).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- Two primes `p < q`, `e ≥ 2`, `b ≥ 3`: `p^e q^b` is not a fixed point. -/
theorem two_prime {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : 2 ≤ e) (hb : 3 ≤ b) : a (p ^ e * q ^ b) ≠ p ^ e * q ^ b := by
  intro hf
  have hcop : (p ^ e).Coprime (q ^ b) := Nat.coprime_pow_primes e b hp hq hpq.ne
  have hn0 : p ^ e * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero e hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  have hm := moment_eq hn0
  rw [hf, full_mul hcop, hcop.card_divisors_mul, card_pow hp, card_pow hq,
    full_prime_pow hp, full_prime_pow hq] at hm
  set Fp := ∑ j ∈ Finset.range (e + 1), (j + 1) * p ^ j with hFp
  set Fq := ∑ j ∈ Finset.range (b + 1), (j + 1) * q ^ j with hFq
  have heqN : Fp * Fq = ((e + 1) * (b + 1) + 1) * (p ^ e * q ^ b) := by rw [hm]; ring
  have hdvd : q ^ b ∣ Fp * Fq := ⟨((e + 1) * (b + 1) + 1) * p ^ e, by rw [heqN]; ring⟩
  have hcq : Nat.Coprime (q ^ b) Fq := Nat.Coprime.pow_left b coprime_full
  obtain ⟨B, hB⟩ := hcq.dvd_of_dvd_mul_right hdvd
  have hFp1 : 1 ≤ Fp := by
    obtain ⟨M, hM⟩ := sum_mod p e
    rw [hFp, hM]; omega
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0, mul_zero] at hB; omega
    · exact h0
  have h1 := sum_closed p e
  have h2 := sum_closed q b
  rw [← hFp] at h1
  rw [← hFq] at h2
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.one_lt.le
  apply core (p : ℤ) q e b ((p : ℤ) ^ e) ((q : ℤ) ^ b) Fp Fq B hp2 (by exact_mod_cast hpq)
    (by exact_mod_cast he) (by exact_mod_cast hb) (by positivity)
    (pow_le_pow_right₀ hq1 hb) (fun h4 => pow_le_pow_right₀ hq1 (by exact_mod_cast h4)) h1 h2
  · have := congrArg (fun x : ℕ => (x : ℤ)) heqN
    push_cast at this
    exact this
  · have := congrArg (fun x : ℕ => (x : ℤ)) hB
    push_cast at this
    rw [this]; ring
  · exact_mod_cast hB1

/-- Every number with exactly two prime factors, both exponents at least 3, is not a fixed point. -/
theorem two_support {n x y : ℕ} (hn : 1 < n) (hne : x ≠ y) (hxy : n.primeFactors = {x, y})
    (hno2 : ¬ ∃ p q e : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < e ∧ (n = p^e*q ∨ n = p^e*q^2)) :
    a n ≠ n := by
  have hn0 : n ≠ 0 := by omega
  have hx : x.Prime := Nat.prime_of_mem_primeFactors (by rw [hxy]; simp)
  have hy : y.Prime := Nat.prime_of_mem_primeFactors (by rw [hxy]; simp)
  have hxd : x ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hxy]; simp)
  have hyd : y ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hxy]; simp)
  have hfx : 0 < n.factorization x := hx.factorization_pos_of_dvd hn0 hxd
  have hfy : 0 < n.factorization y := hy.factorization_pos_of_dvd hn0 hyd
  have hrep : n = x ^ n.factorization x * y ^ n.factorization y := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hxy, Finset.prod_pair hne]
  -- exponents are at least 3
  have hge : ∀ {p q e b : ℕ}, p.Prime → q.Prime → p ≠ q → 0 < e → 0 < b → n = p ^ e * q ^ b → 3 ≤ b := by
    intro p q e b hp hq hpq he hb hnr
    by_contra hc
    apply hno2
    refine ⟨p, q, e, hp, hq, hpq, he, ?_⟩
    interval_cases b
    · left; rw [hnr, pow_one]
    · right; exact hnr
  have hrep' : n = y ^ n.factorization y * x ^ n.factorization x := hrep.trans (mul_comm _ _)
  have hbx := hge hx hy hne hfx hfy hrep
  have hby := hge hy hx hne.symm hfy hfx hrep'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hrep]; exact two_prime hx hy hlt (by omega) hbx
  · rw [hrep']; exact two_prime hy hx hgt (by omega) hby

/-- Exactly three prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  n.primeFactors.card = 3 →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- At least four prime factors. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1.H1 := by
  intro h1 h2 n hn hmin hd hle _h439 hno2
  have hn0 : n ≠ 0 := by omega
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 ∨ 4 ≤ n.primeFactors.card)
    with h0 | h1c | h2c | h3c | h4c
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
    omega
  · left
    obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp h1c
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have hrep : n = p ^ n.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hn0
      intro d hd hdn
      have : d ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdn, hn0⟩
      rw [hpf] at this
      simpa using this
    have hk : 1 ≤ n.primeFactorsList.length := by
      by_contra hk
      have hk0 : n.primeFactorsList.length = 0 := by omega
      rw [hk0, pow_zero] at hrep
      omega
    rw [hrep]
    exact prime_pow_ne hp hk
  · left
    obtain ⟨x, y, hne, hxy⟩ := Finset.card_eq_two.mp h2c
    exact two_support hn hne hxy hno2
  · exact h1 n hn hmin hd hle h3c
  · exact h2 n hn hmin hd hle h4c

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1
