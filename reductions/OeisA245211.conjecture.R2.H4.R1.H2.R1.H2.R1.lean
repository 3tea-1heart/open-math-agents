import OMAReductions.R_OeisA245211_conjecture_R2_H4_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R2.H4.R1.H2.R1.H2 (`n > 300`, not squarefree, every prime `p ∣ n`
divides `F(n / p^{v_p(n)})`). Removes **every `n` with at most two prime factors**,
by a complete classification of two-prime fixed points (only `21 = 3 · 7`); what is left has
`ω(n) = 3` (H1) or `ω(n) ≥ 4` (H2).

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ(n) + 1) n`.
* `n = p^k`: `F(p^k) ≡ 1 (mod p)`, while `F(p^k) = (k+2) p^k`.
* `n = p^e q^b`, `p < q`: `F(p^e) F(q^b) = T p^e q^b`, `T = (e+1)(b+1) + 1`. As `F(r^k) ≡ 1 (mod r)`,
  `F(p^e) = B q^b`, `F(q^b) = B' p^e`, `B B' = T`. With `P = p - 1`, `Q = q - 1`,
  `P² F(p^e) = p^e G_p + 1`, `G_p = (e+1)P² + eP - 1` (same for `q`), the integer
  `k = T P² Q² - G_p G_q` satisfies `k q^b = G_p + B' Q²` and `k p^e = G_q + B P²`. Also
  `p F(p^e) ≥ ((e+1)p + e) p^e` gives `pq ≥ (e+1)b p + e(b+1) q + eb`, so `p > e(b+1)` and
  `q > 2eb + e + b`.
  - `b = 1`: `k = B'(q-2) + D`, `q D = G_p + B'`, `D p^e = B P² + 2` with `D = P² - 2eP + 2`.
    For `e = 1` this forces `p = B + 2`, so `(p, q) = (3, 7)`; `e = 2` is a finite check
    (`B ∣ 7`, `p ≤ 6`), and `e ≥ 3` fails by size.
  - `b = 2`: with `D = P² - 3eP + 3` and `k' = D q - 2 G_p`, `q k' = G_p + B'` and
    `(2k' - D) p^e = 6q + 1 - B P²`; each sign of `2k' - D` fails by size, a finite check, or
    parity of `D = (3e + j) j + 3`.
  - `e = 1, b ≥ 2`: `q² ≤ F(p) = 2p + 1`, impossible.
  - `e ≥ 2, b ≥ 3`: `k ≥ 1` gives `q^b ≤ G_p + T Q² < (T + 2e + 1) q²`, against `q > 2eb + e + b`.
No size bound on the primes or the exponents is used.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R1_H2_R1_H2_R1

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



/-- The two linear relations `K₀ V = G_p + B' Q²` and `K₀ U = G_q + B P²`, `K₀ = T P² Q² - G_p G_q`. -/
theorem kv (p q e b U V Fp Fq B B' : ℤ) (hU : 0 < U) (hV : 0 < V)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1)
    (h2 : (q - 1) ^ 2 * Fq = V * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + 1)
    (h3 : Fp = B * V) (h4 : Fq = B' * U) (h5 : B * B' = (e + 1) * (b + 1) + 1)
    (hB : 1 ≤ B) (hB' : 1 ≤ B') :
    (((e + 1) * (b + 1) + 1) * (p - 1) ^ 2 * (q - 1) ^ 2 -
        ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1)) * V =
      ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + B' * (q - 1) ^ 2 ∧
    (((e + 1) * (b + 1) + 1) * (p - 1) ^ 2 * (q - 1) ^ 2 -
        ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1)) * U =
      ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + B * (p - 1) ^ 2 := by
  obtain ⟨Gp, hGp⟩ : ∃ G : ℤ, G = (e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1 := ⟨_, rfl⟩
  obtain ⟨Gq, hGq⟩ : ∃ G : ℤ, G = (b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (e + 1) * (b + 1) + 1 := ⟨_, rfl⟩
  rw [← hGp, ← hGq, ← hT]
  rw [← hGp] at h1
  rw [← hGq] at h2
  rw [← hT] at h5
  have h4a : B * Fq = T * U := by rw [h4, ← mul_assoc, h5]
  have h3a : B' * Fp = T * V := by rw [h3, ← mul_assoc, mul_comm B' B, h5]
  have hid1 : (B * V) * (T * (p - 1) ^ 2 * (q - 1) ^ 2 - Gp * Gq) = B * Gp + T * (q - 1) ^ 2 := by
    rw [← h3]
    linear_combination (T * (q - 1) ^ 2) * h1 + (Gp * B) * h2 - (Gp * Gq) * h3 - (Gp * (q - 1) ^ 2) * h4a
  have hid2 : (B' * U) * (T * (p - 1) ^ 2 * (q - 1) ^ 2 - Gp * Gq) = B' * Gq + T * (p - 1) ^ 2 := by
    rw [← h4]
    linear_combination (T * (p - 1) ^ 2) * h2 + (Gq * B') * h1 - (Gp * Gq) * h4 - (Gq * (p - 1) ^ 2) * h3a
  have hB0 : B ≠ 0 := by linarith
  have hB'0 : B' ≠ 0 := by linarith
  constructor
  · apply mul_left_cancel₀ hB0
    linear_combination hid1 - (q - 1) ^ 2 * h5
  · apply mul_left_cancel₀ hB'0
    linear_combination hid2 - (p - 1) ^ 2 * h5

/-- `p F(p^e) ≥ ((e+1) p + e) p^e` for `e ≥ 2`, or `e ≥ 1` with `U = p`. -/
theorem f_lower2 (p e U Fp : ℤ) (hp : 2 ≤ p) (he : 1 ≤ e) (hU : 0 < U) (hc : 2 ≤ e ∨ U = p)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1) :
    ((e + 1) * p + e) * U ≤ p * Fp := by
  have hid : (p - 1) ^ 2 * (p * Fp - ((e + 1) * p + e) * U) = U * ((e - 1) * p - e) + p := by
    linear_combination p * h1
  have hnn : 0 ≤ U * ((e - 1) * p - e) + p := by
    rcases hc with hc | hc
    · have : 0 ≤ U * ((e - 1) * p - e) := mul_nonneg hU.le (by nlinarith)
      linarith
    · rw [hc]; nlinarith
  have hpos : 0 < (p - 1) ^ 2 := by nlinarith
  have h0 : 0 ≤ (p - 1) ^ 2 * (p * Fp - ((e + 1) * p + e) * U) := by rw [hid]; exact hnn
  have := nonneg_of_mul_nonneg_right h0 hpos
  linarith

/-- The series inequalities: `p > e(b+1)` and `q > 2eb + e + b`. -/
theorem series (p q e b U V Fp Fq : ℤ) (hp : 2 ≤ p) (hpq : p < q) (he : 1 ≤ e) (hb : 1 ≤ b)
    (hU : 0 < U) (hV : 0 < V)
    (hlp : ((e + 1) * p + e) * U ≤ p * Fp) (hlq : ((b + 1) * q + b) * V ≤ q * Fq)
    (heq : Fp * Fq = ((e + 1) * (b + 1) + 1) * (U * V)) :
    e * (b + 1) + 1 ≤ p ∧ 2 * e * b + e + b + 1 ≤ q := by
  have hq2 : 3 ≤ q := by linarith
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
  have heb1 : 0 ≤ (e + 1) * b * p := by
    have : 0 ≤ (e + 1) * b := by nlinarith only [he, hb]
    nlinarith only [this, hp]
  constructor
  · by_contra hc
    have hc' : p ≤ e * (b + 1) := by linarith only [hc]
    have hq0 : 0 < q := by linarith
    have : p * q ≤ e * (b + 1) * q := mul_le_mul_of_nonneg_right hc' hq0.le
    nlinarith only [hpq2, this, heb, heb1, he, hb]
  · by_contra hc
    have hc' : q ≤ 2 * e * b + e + b := by linarith only [hc]
    have hp0 : 0 < p := by linarith
    have h11 : p * q ≤ p * (2 * e * b + e + b) := mul_le_mul_of_nonneg_left hc' hp0.le
    have h12 : e * (b + 1) * p < e * (b + 1) * q :=
      mul_lt_mul_of_pos_left hpq (by nlinarith only [he, hb])
    have h13 : p * (2 * e * b + e + b) = (e + 1) * b * p + e * (b + 1) * p := by ring
    linarith only [hpq2, h11, h12, h13, heb]

/-- `F(p^1) = 2p+1`, `F(p^2) = 3p^2+2p+1` from the closed form. -/
theorem f_one (p U Fp : ℤ) (hp : 2 ≤ p) (hU : U = p)
    (h1 : (p - 1) ^ 2 * Fp = U * ((1 + 1) * (p - 1) ^ 2 + 1 * (p - 1) - 1) + 1) : Fp = 2 * p + 1 := by
  have hne : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h; linarith)
  apply mul_left_cancel₀ hne
  rw [hU] at h1; linear_combination h1

theorem f_two (p U Fp : ℤ) (hp : 2 ≤ p) (hU : U = p ^ 2)
    (h1 : (p - 1) ^ 2 * Fp = U * ((2 + 1) * (p - 1) ^ 2 + 2 * (p - 1) - 1) + 1) :
    Fp = 3 * p ^ 2 + 2 * p + 1 := by
  have hne : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h; linarith)
  apply mul_left_cancel₀ hne
  rw [hU] at h1; linear_combination h1

/-- Exponent `b = 1` of the larger prime: only `e = 1`, `p = 3`, `q = 7`. -/
theorem case_b1 (p q e b U V B B' : ℤ) (hb : b = 1) (hV : V = q) (hp : 2 ≤ p) (hpq : p < q) (he : 1 ≤ e)
    (hU0 : 0 < U) (hU1 : e = 1 → U = p) (hU2 : e = 2 → U = p ^ 2) (hU3 : 3 ≤ e → p ^ 3 ≤ U)
    (hpe : e * (b + 1) + 1 ≤ p)
    (hK1 : (((e + 1) * (b + 1) + 1) * (p - 1) ^ 2 * (q - 1) ^ 2 -
        ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1)) * V =
      ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + B' * (q - 1) ^ 2)
    (hK2 : (((e + 1) * (b + 1) + 1) * (p - 1) ^ 2 * (q - 1) ^ 2 -
        ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1)) * U =
      ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + B * (p - 1) ^ 2)
    (h4 : 2 * q + 1 = B' * U) (h5 : B * B' = (e + 1) * (b + 1) + 1) (hB : 1 ≤ B) (hB' : 1 ≤ B') :
    e = 1 ∧ p = 3 ∧ q = 7 := by
  subst hb
  rw [hV] at hK1
  obtain ⟨Gp, hGp⟩ : ∃ G : ℤ, G = (e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (p - 1) ^ 2 - 2 * e * (p - 1) + 2 := ⟨_, rfl⟩
  have hq1 : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h; linarith)
  have I3 : q * D = Gp + B' := by
    have : (q - 1) ^ 2 * (q * D - Gp - B') = 0 := by rw [hD, hGp]; linear_combination hK1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hq1
    · linarith
  have I4 : D * U = B * (p - 1) ^ 2 + 2 := by
    have I3e := I3
    rw [hD, hGp] at I3e
    rw [hD]; linear_combination hK2 + (q - 2) * h4 - (q - 2) * U * I3e
  have hGpos : 0 < Gp := by rw [hGp]; nlinarith
  have hDpos : 0 < D := by
    have : 0 < q * D := by rw [I3]; linarith
    exact pos_of_mul_pos_right this (by linarith)
  have hBT : B ≤ (e + 1) * (1 + 1) + 1 := by rw [← h5]; nlinarith
  clear hK1 hK2
  rcases (show e = 1 ∨ e = 2 ∨ 3 ≤ e by omega) with h1 | h2 | h3
  · subst h1
    have hU := hU1 rfl
    rw [hU] at I4
    have hP : (p - 1) ^ 2 * ((p - 1) - 1 - B) = 0 := by rw [hD] at I4; linear_combination I4
    have hP2 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h; linarith)
    have hPB : p = B + 2 := by
      rcases mul_eq_zero.mp hP with h | h
      · exact absurd h hP2
      · linarith
    have hB5 : B ≤ 5 := by linarith
    interval_cases B
    · have hB'5 : B' = 5 := by linarith
      subst hB'5
      rw [hPB] at hD hGp
      norm_num at hD hGp
      rw [hD, hGp] at I3
      refine ⟨rfl, by linarith, by linarith⟩
    · omega
    · omega
    · omega
    · have hB'1 : B' = 1 := by linarith
      subst hB'1
      rw [hPB] at hD hGp
      norm_num at hD hGp
      rw [hD, hGp] at I3
      exfalso; linarith
  · subst h2
    have hU := hU2 rfl
    rw [hU] at I4
    have hB7 : B ≤ 7 := by linarith
    have hp5 : 5 ≤ p := by linarith
    interval_cases B
    · exfalso
      have : p ^ 2 ≤ D * p ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
      nlinarith
    all_goals try omega
    exfalso
    have hD7 : D ≤ 7 := by
      by_contra hc
      have : 8 * p ^ 2 ≤ D * p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have hp6 : p ≤ 6 := by rw [hD] at hD7; nlinarith
    interval_cases p <;> rw [hD] at I4 <;> norm_num at I4
  · exfalso
    have hU := hU3 h3
    have h6 : U ≤ D * U := le_mul_of_one_le_left hU0.le (by linarith)
    have h7 : B * (p - 1) ^ 2 ≤ (p + 2) * (p - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith

/-- `b = 2`, branch `2k = D`. -/
theorem b2_zero (p q e B B' D : ℤ) (he : 2 ≤ e) (hpe : 3 * e + 1 ≤ p)
    (hD : D = (p - 1) ^ 2 - 3 * e * (p - 1) + 3) (hD4 : D = 4 * B')
    (hBP : B * (p - 1) ^ 2 = 6 * q + 1) (h5 : B * B' = 3 * e + 4) (hB : 1 ≤ B) (hB' : 1 ≤ B') :
    False := by
  have hB'T : B' ≤ 3 * e + 4 := by rw [← h5]; nlinarith
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (p - 1) - 3 * e := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := by linarith
  have hDj : D = (3 * e + j) * j + 3 := by rw [hD, hj]; ring
  have hj3 : j ≤ 3 := by
    by_contra hc
    have h4j : 4 ≤ j := by linarith
    have : (3 * e + 4) * 4 ≤ (3 * e + j) * j :=
      mul_le_mul (by linarith) h4j (by norm_num) (by linarith)
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (p - 1) ^ 2 := ⟨_, rfl⟩
  rw [← hX] at hBP
  clear hD hj hX
  interval_cases j
  · omega
  · have hB4 : B' * (B - 4) = 0 := by linear_combination h5 + hD4 - hDj
    rcases mul_eq_zero.mp hB4 with h | h
    · omega
    · have : B = 4 := by linarith
      subst this; omega
  · omega
  · have hB3 : B' * (3 * B - 4) = 0 := by linear_combination 3 * h5 + hD4 - hDj
    rcases mul_eq_zero.mp hB3 with h | h
    · omega
    · omega

/-- `b = 2`, `e = 2`, branch `2k < D`: `B = 2`, `B' = 5`, then a finite check. -/
theorem b2_neg_e2 (p q B B' : ℤ) (hp7 : 7 ≤ p) (hpq : p < q)
    (hUle : p ^ 2 ≤ B * (p - 1) ^ 2 - 6 * q - 1) (h3 : 3 * p ^ 2 + 2 * p + 1 = B * q ^ 2)
    (h4 : 3 * q ^ 2 + 2 * q + 1 = B' * p ^ 2) (h5 : B * B' = 10) (hB : 1 ≤ B) (hB' : 1 ≤ B') :
    False := by
  have hB2 : B ≤ 2 := by
    by_contra hc
    have h1 : 3 * q ^ 2 ≤ B * q ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : (p + 1) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hB2' : 2 ≤ B := by
    by_contra hc
    have hB1 : B = 1 := by linarith
    subst hB1; nlinarith
  have hB2e : B = 2 := le_antisymm hB2 hB2'
  subst hB2e
  have hB'5 : B' = 5 := by linarith
  subst hB'5
  have hpq2 : p ^ 2 = 6 * p + 4 * q + 5 := by linear_combination (-2) * h4 + (-3) * h3
  have hq3 : q ≤ p + 3 := by nlinarith
  have hp11 : p ≤ 11 := by nlinarith
  interval_cases p <;> omega

/-- `b = 2`, `e = 3`, branch `2k < D`. -/
theorem b2_neg_e3 (p q U B : ℤ) (hp : 10 ≤ p) (hq : 18 ≤ q) (hU : p ^ 3 ≤ U)
    (hUle : U ≤ B * (p - 1) ^ 2 - 6 * q - 1) (hB13 : B ≤ 13) : False := by
  have hB : B * (p - 1) ^ 2 ≤ 13 * (p - 1) ^ 2 := mul_le_mul_of_nonneg_right hB13 (sq_nonneg _)
  have hpoly : 0 < (p - 10) * ((p - 4) * (p + 1)) + 56 := by
    have : 0 ≤ (p - 10) * ((p - 4) * (p + 1)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  have hexp : (p - 10) * ((p - 4) * (p + 1)) + 56 = p ^ 3 - 13 * (p - 1) ^ 2 + 109 := by ring
  linarith

/-- `b = 2`, `e ≥ 4`, branch `2k < D`. -/
theorem b2_neg_e4 (p U B : ℤ) (hp : 13 ≤ p) (hU : p ^ 4 ≤ U)
    (hUle : U ≤ B * (p - 1) ^ 2) (hBp : B ≤ p + 3) : False := by
  have h1 : B * (p - 1) ^ 2 ≤ (p + 3) * (p - 1) ^ 2 := mul_le_mul_of_nonneg_right hBp (sq_nonneg _)
  have h2 : (p + 3) * (p - 1) ^ 2 < p ^ 4 := by nlinarith
  linarith

/-- `b = 2`, `e = 2`, branch `2k > D`: finite check. -/
theorem b2_pos_e2 (p q B : ℤ) (hp7 : 7 ≤ p) (hq13 : 13 ≤ q) (hq19 : q ≤ 19)
    (hUle : p ^ 2 ≤ 6 * q) (h3 : 3 * p ^ 2 + 2 * p + 1 = B * q ^ 2) (hB : 1 ≤ B) : False := by
  have hp10 : p ≤ 10 := by nlinarith
  interval_cases p <;> interval_cases q <;> omega

/-- Exponent `b = 2` of the larger prime (with `e ≥ 2`): impossible. -/
theorem case_b2 (p q e b U V Fp B B' : ℤ) (hb : b = 2) (hV : V = q ^ 2) (hp : 2 ≤ p) (hpq : p < q)
    (he : 2 ≤ e) (hU0 : 0 < U) (hU2 : e = 2 → U = p ^ 2) (hU3 : 3 ≤ e → p ^ 3 ≤ U)
    (hU4 : 4 ≤ e → p ^ 4 ≤ U)
    (hpe : e * (b + 1) + 1 ≤ p) (hqe : 2 * e * b + e + b + 1 ≤ q)
    (hK1 : (((e + 1) * (b + 1) + 1) * (p - 1) ^ 2 * (q - 1) ^ 2 -
        ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1)) * V =
      ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + B' * (q - 1) ^ 2)
    (hK2 : (((e + 1) * (b + 1) + 1) * (p - 1) ^ 2 * (q - 1) ^ 2 -
        ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1)) * U =
      ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + B * (p - 1) ^ 2)
    (h3 : Fp = B * V) (h4 : 3 * q ^ 2 + 2 * q + 1 = B' * U) (h5 : B * B' = (e + 1) * (b + 1) + 1)
    (hB : 1 ≤ B) (hB' : 1 ≤ B') (hF2 : e = 2 → Fp = 3 * p ^ 2 + 2 * p + 1) : False := by
  subst hb
  rw [hV] at hK1 h3
  obtain ⟨Gp, hGp⟩ : ∃ G : ℤ, G = (e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (p - 1) ^ 2 - 3 * e * (p - 1) + 3 := ⟨_, rfl⟩
  have hq1 : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h; linarith)
  have I3 : D * q ^ 2 = Gp * (2 * q + 1) + B' := by
    have : (q - 1) ^ 2 * (D * q ^ 2 - Gp * (2 * q + 1) - B') = 0 := by
      rw [hD, hGp]; linear_combination hK1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hq1
    · linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = D * q - 2 * Gp := ⟨_, rfl⟩
  have I5 : q * k = Gp + B' := by rw [hk]; linear_combination I3
  have I6 : (2 * k - D) * U = 6 * q + 1 - B * (p - 1) ^ 2 := by
    have I3e := I3
    rw [hD, hGp] at I3e
    rw [hk, hD, hGp]; linear_combination -hK2 - h4 + U * I3e
  have h5' : B * B' = 3 * e + 4 := by rw [h5]; ring
  have hBT : B ≤ 3 * e + 4 := by rw [← h5']; nlinarith
  have hpe' : 3 * e + 1 ≤ p := by linarith
  have hqe' : 5 * e + 3 ≤ q := by linarith
  clear hK1 hK2 h5
  rcases lt_trichotomy (2 * k - D) 0 with hc | hc | hc
  · have hUle : U ≤ B * (p - 1) ^ 2 - 6 * q - 1 := by
      have : U ≤ -(2 * k - D) * U := le_mul_of_one_le_left hU0.le (by linarith)
      linarith
    rcases (show e = 2 ∨ e = 3 ∨ 4 ≤ e by omega) with h2 | h3' | h4'
    · subst h2
      have hU := hU2 rfl
      have hFp := hF2 rfl
      rw [hU] at hUle h4
      rw [hFp] at h3
      exact b2_neg_e2 p q B B' (by linarith) hpq hUle h3 h4 (by linarith) hB hB'
    · subst h3'
      exact b2_neg_e3 p q U B (by linarith) (by linarith) (hU3 (le_refl _)) hUle (by linarith)
    · have : 0 ≤ 6 * q + 1 := by linarith
      exact b2_neg_e4 p U B (by linarith) (hU4 h4') (by linarith) (by linarith)
  · have hBP : B * (p - 1) ^ 2 = 6 * q + 1 := by rw [hc, zero_mul] at I6; linarith
    have hk2 : k = 2 * B' := by
      have h1' : D * q = 2 * Gp + k := by rw [hk]; ring
      have h2' : D = 2 * k := by linarith
      rw [h2'] at h1'
      linear_combination -h1' + 2 * I5
    exact b2_zero p q e B B' D he hpe' hD (by linarith) hBP h5' hB hB'
  · have hUle : U ≤ 6 * q := by
      have : U ≤ (2 * k - D) * U := le_mul_of_one_le_left hU0.le (by linarith)
      have hp1 : 1 ≤ (p - 1) ^ 2 := by nlinarith
      have : 1 ≤ B * (p - 1) ^ 2 := one_le_mul_of_one_le_of_one_le hB hp1
      linarith
    have hq0 : 0 < q := by linarith
    have hB'T : B' ≤ 3 * e + 4 := by rw [← h5']; nlinarith
    have hq2B : q < 2 * B' := by
      have h6 : B' * U ≤ B' * (6 * q) := mul_le_mul_of_nonneg_left hUle (by linarith)
      have h7 : 3 * q * q < 2 * B' * (3 * q) := by nlinarith
      exact lt_of_mul_lt_mul_right (by linarith [h7] : q * (3 * q) < 2 * B' * (3 * q)) (by linarith)
    rcases (show e = 2 ∨ 3 ≤ e by omega) with h2 | h3'
    · subst h2
      have hU := hU2 rfl
      have hFp := hF2 rfl
      rw [hU] at hUle
      rw [hFp] at h3
      exact b2_pos_e2 p q B (by linarith) (by linarith) (by linarith) hUle h3 hB
    · have hU := hU3 h3'
      have : (3 * e + 1) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by linarith) hpe' 3
      nlinarith



/-- Complete two-prime classification: `p^e q^b` (`p < q` primes, `e, b ≥ 1`) is a fixed point
only for `3 · 7`. -/
theorem two_prime_all {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : 1 ≤ e) (hb : 1 ≤ b) (hf : a (p ^ e * q ^ b) = p ^ e * q ^ b) :
    p = 3 ∧ e = 1 ∧ q = 7 ∧ b = 1 := by
  have hcop : (p ^ e).Coprime (q ^ b) := Nat.coprime_pow_primes e b hp hq hpq.ne
  have hn0 : p ^ e * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero e hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  have hm := moment_eq hn0
  rw [hf, full_mul hcop, hcop.card_divisors_mul, card_pow hp, card_pow hq,
    full_prime_pow hp, full_prime_pow hq] at hm
  obtain ⟨Fp, hFp⟩ : ∃ F, F = ∑ j ∈ Finset.range (e + 1), (j + 1) * p ^ j := ⟨_, rfl⟩
  obtain ⟨Fq, hFq⟩ : ∃ F, F = ∑ j ∈ Finset.range (b + 1), (j + 1) * q ^ j := ⟨_, rfl⟩
  rw [← hFp, ← hFq] at hm
  have heqN : Fp * Fq = ((e + 1) * (b + 1) + 1) * (p ^ e * q ^ b) := by rw [hm]; ring
  have hdvd : q ^ b ∣ Fp * Fq := ⟨((e + 1) * (b + 1) + 1) * p ^ e, by rw [heqN]; ring⟩
  have hdvd' : p ^ e ∣ Fp * Fq := ⟨((e + 1) * (b + 1) + 1) * q ^ b, by rw [heqN]; ring⟩
  have hcq : Nat.Coprime (q ^ b) Fq := by rw [hFq]; exact Nat.Coprime.pow_left b coprime_full
  have hcp : Nat.Coprime (p ^ e) Fp := by rw [hFp]; exact Nat.Coprime.pow_left e coprime_full
  obtain ⟨B, hB⟩ := hcq.dvd_of_dvd_mul_right hdvd
  obtain ⟨B', hB'⟩ := hcp.dvd_of_dvd_mul_left hdvd'
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0, mul_zero] at hB; rw [hB, zero_mul] at heqN
      have : 0 < ((e + 1) * (b + 1) + 1) * (p ^ e * q ^ b) := by positivity
      omega
    · exact h0
  have hB'1 : 1 ≤ B' := by
    rcases Nat.eq_zero_or_pos B' with h0 | h0
    · rw [h0, mul_zero] at hB'; rw [hB', mul_zero] at heqN
      have : 0 < ((e + 1) * (b + 1) + 1) * (p ^ e * q ^ b) := by positivity
      omega
    · exact h0
  have h5N : B * B' = (e + 1) * (b + 1) + 1 := by
    have h : (B * B') * (p ^ e * q ^ b) = ((e + 1) * (b + 1) + 1) * (p ^ e * q ^ b) := by
      rw [← heqN, hB, hB']; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0) h
  have h1 := sum_closed p e
  have h2 := sum_closed q b
  rw [← hFp] at h1
  rw [← hFq] at h2
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hpqZ : (p : ℤ) < q := by exact_mod_cast hpq
  have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have h3 : (Fp : ℤ) = B * (q : ℤ) ^ b := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hB; push_cast at this; rw [this]; ring
  have h4 : (Fq : ℤ) = B' * (p : ℤ) ^ e := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hB'; push_cast at this; rw [this]; ring
  have h5 : (B : ℤ) * B' = ((e : ℤ) + 1) * ((b : ℤ) + 1) + 1 := by exact_mod_cast h5N
  have heqZ : (Fp : ℤ) * Fq = (((e : ℤ) + 1) * ((b : ℤ) + 1) + 1) * ((p : ℤ) ^ e * (q : ℤ) ^ b) := by
    exact_mod_cast heqN
  have hUpos : (0 : ℤ) < (p : ℤ) ^ e := by positivity
  have hVpos : (0 : ℤ) < (q : ℤ) ^ b := by positivity
  have hB1Z : (1 : ℤ) ≤ B := by exact_mod_cast hB1
  have hB'1Z : (1 : ℤ) ≤ B' := by exact_mod_cast hB'1
  obtain ⟨hK1, hK2⟩ := kv (p : ℤ) q e b ((p : ℤ) ^ e) ((q : ℤ) ^ b) Fp Fq B B' hUpos hVpos h1 h2
    h3 h4 h5 hB1Z hB'1Z
  have hcp' : 2 ≤ (e : ℤ) ∨ (p : ℤ) ^ e = p := by
    rcases (show e = 1 ∨ 2 ≤ e by omega) with h | h
    · right; rw [h, pow_one]
    · left; exact_mod_cast h
  have hcq' : 2 ≤ (b : ℤ) ∨ (q : ℤ) ^ b = q := by
    rcases (show b = 1 ∨ 2 ≤ b by omega) with h | h
    · right; rw [h, pow_one]
    · left; exact_mod_cast h
  have hlp := f_lower2 (p : ℤ) e ((p : ℤ) ^ e) Fp hp2 heZ hUpos hcp' h1
  have hlq := f_lower2 (q : ℤ) b ((q : ℤ) ^ b) Fq (by linarith) hbZ hVpos hcq' h2
  obtain ⟨hpe, hqe⟩ := series (p : ℤ) q e b ((p : ℤ) ^ e) ((q : ℤ) ^ b) Fp Fq hp2 hpqZ heZ hbZ
    hUpos hVpos hlp hlq heqZ
  have hU1 : (e : ℤ) = 1 → (p : ℤ) ^ e = p := by
    intro h; have : e = 1 := by exact_mod_cast h
    rw [this, pow_one]
  have hU2 : (e : ℤ) = 2 → (p : ℤ) ^ e = (p : ℤ) ^ 2 := by
    intro h; have : e = 2 := by exact_mod_cast h
    rw [this]
  have hU3 : 3 ≤ (e : ℤ) → (p : ℤ) ^ 3 ≤ (p : ℤ) ^ e := by
    intro h; exact pow_le_pow_right₀ (by linarith) (by exact_mod_cast h)
  have hU4 : 4 ≤ (e : ℤ) → (p : ℤ) ^ 4 ≤ (p : ℤ) ^ e := by
    intro h; exact pow_le_pow_right₀ (by linarith) (by exact_mod_cast h)
  rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with hb1 | hb2 | hb3
  · -- b = 1
    have hV : (q : ℤ) ^ b = q := by rw [hb1, pow_one]
    have hFq1 : (Fq : ℤ) = 2 * q + 1 :=
      f_one (q : ℤ) q Fq (by linarith) rfl
        (by have h2' := h2; rw [hb1] at h2'; push_cast at h2'; linear_combination h2')
    obtain ⟨r1, r2, r3⟩ := case_b1 (p : ℤ) q e b ((p : ℤ) ^ e) ((q : ℤ) ^ b) B B' (by exact_mod_cast hb1)
      hV hp2 hpqZ heZ hUpos hU1 hU2 hU3 hpe hK1 hK2 (by rw [← hFq1, h4]) h5 hB1Z hB'1Z
    refine ⟨by exact_mod_cast r2, by exact_mod_cast r1, by exact_mod_cast r3, hb1⟩
  · -- b = 2
    exfalso
    rcases (show e = 1 ∨ 2 ≤ e by omega) with he1 | he2
    · -- q^2 ≤ F(p) = 2p + 1
      have hFp1 : (Fp : ℤ) = 2 * p + 1 :=
        f_one (p : ℤ) p Fp hp2 rfl
          (by have h1' := h1; rw [he1] at h1'; push_cast at h1'; linear_combination h1')
      rw [hb2] at h3
      have h6 : (q : ℤ) ^ 2 ≤ B * (q : ℤ) ^ 2 := le_mul_of_one_le_left (by positivity) hB1Z
      have h7 : (q : ℤ) ^ 2 ≤ 2 * p + 1 := by linarith
      nlinarith only [h7, hpqZ, hp2]
    · have hV : (q : ℤ) ^ b = (q : ℤ) ^ 2 := by rw [hb2]
      have hFq2 : (Fq : ℤ) = 3 * (q : ℤ) ^ 2 + 2 * q + 1 :=
        f_two (q : ℤ) ((q : ℤ) ^ 2) Fq (by linarith) rfl
          (by have h2' := h2; rw [hb2] at h2'; push_cast at h2'; linear_combination h2')
      have hF2 : (e : ℤ) = 2 → (Fp : ℤ) = 3 * (p : ℤ) ^ 2 + 2 * p + 1 := by
        intro h
        have he2' : e = 2 := by exact_mod_cast h
        exact f_two (p : ℤ) ((p : ℤ) ^ 2) Fp hp2 rfl
          (by have h1' := h1; rw [he2'] at h1'; push_cast at h1'; linear_combination h1')
      exact case_b2 (p : ℤ) q e b ((p : ℤ) ^ e) ((q : ℤ) ^ b) Fp B B' (by exact_mod_cast hb2) hV hp2
        hpqZ (by exact_mod_cast he2) hUpos hU2 hU3 hU4 hpe hqe hK1 hK2 h3 (by rw [← hFq2, h4]) h5
        hB1Z hB'1Z hF2
  · exfalso
    rcases (show e = 1 ∨ 2 ≤ e by omega) with he1 | he2
    · have hFp1 : (Fp : ℤ) = 2 * p + 1 :=
        f_one (p : ℤ) p Fp hp2 rfl
          (by have h1' := h1; rw [he1] at h1'; push_cast at h1'; linear_combination h1')
      have hq2 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ b := pow_le_pow_right₀ hq1 (by omega)
      have h6 : (q : ℤ) ^ b ≤ B * (q : ℤ) ^ b := le_mul_of_one_le_left hVpos.le hB1Z
      have h7 : (q : ℤ) ^ 2 ≤ 2 * p + 1 := by linarith
      nlinarith only [h7, hpqZ, hp2]
    · exact two_prime hp hq hpq he2 hb3 hf



/-- A fixed point with exactly two prime factors is `21`. -/
theorem two_card {n x y : ℕ} (hn : 1 < n) (hne : x ≠ y) (hxy : n.primeFactors = {x, y})
    (hf : a n = n) : n = 21 := by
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
  obtain ⟨e, he⟩ : ∃ e, e = n.factorization x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = n.factorization y := ⟨_, rfl⟩
  rw [← he, ← hb] at hrep
  have he1 : 1 ≤ e := by omega
  have hb1 : 1 ≤ b := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hrep] at hf
    obtain ⟨h1, h2, h3, h4⟩ := two_prime_all hx hy hlt he1 hb1 hf
    rw [hrep, h1, h2, h3, h4]
    norm_num
  · have hrep' : n = y ^ b * x ^ e := hrep.trans (mul_comm _ _)
    rw [hrep'] at hf
    obtain ⟨h1, h2, h3, h4⟩ := two_prime_all hy hx hgt hb1 he1 hf
    rw [hrep', h1, h2, h3, h4]
    norm_num

/-- Exactly three prime factors. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → ¬ Squarefree n →
  (∀ p : ℕ, p.Prime → p ∣ n →
    p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card) →
  n.primeFactors.card = 3 → OeisA245211.a n ≠ n

/-- At least four prime factors. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ¬ Squarefree n →
  (∀ p : ℕ, p.Prime → p ∣ n →
    p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card) →
  4 ≤ n.primeFactors.card → OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hn hsq hdiv
  have hn0 : n ≠ 0 := by omega
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 ∨ 4 ≤ n.primeFactors.card)
    with h0 | h1c | h2c | h3c | h4c
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
    omega
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp h1c
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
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
  · intro hf
    obtain ⟨x, y, hne, hxy⟩ := Finset.card_eq_two.mp h2c
    have := two_card (by omega) hne hxy hf
    omega
  · exact h1 n hn hsq hdiv h3c
  · exact h2 n hn hsq hdiv h4c

end OMA.R_OeisA245211_conjecture_R2_H4_R1_H2_R1_H2_R1
