import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H1 (`ω(n) = 3`, least prime `p₀ > 433`,
`τ(n) ≤ 2(p₀ - 1)`, `n ≤ p₀^(τ(n)-1)`). Removes **every `n` with `p₀ ≥ 3 τ(n) + 4`**: what is
left has `τ(n) < p₀ < 3 τ(n) + 4` (H1) or `p₀ ≤ τ(n)` (H2).

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`.
For a prime power, `(p-1)² F(p^e) = p^e ((e+1)(p-1)² + e(p-1) - 1) + 1`, so
`(p-1) F(p^e) < p^e ((e+1)(p-1) + e) ≤ (e+1) p^e · p`. For `n = p^e q^b r^c` this gives, with
`A = p-1`, `B = q-1`, `C = r-1`, `t = τ + 1`: `t A B C < τ (A+1)(B+1)(C+1)`. But once
`A, B, C ≥ 3t`, `(t-1)(A+1)(B+1)(C+1) ≤ t A B C` (each of `t(AB+AC+BC)`, `3t²(A+B+C)`, `27t³`
is at most `ABC`). Every prime is at least `p₀`, so `p₀ ≥ 3τ + 4` is impossible. The bound uses
no size limit on the primes or the exponents.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H1_R1

open Finset
open OeisA245211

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


/-- `(p-1) F(p^e) < p^e ((e+1)(p-1) + e)` from the closed form, for `p^e ≥ 2`. -/
theorem f_upper (p e U Fp : ℤ) (hp : 2 ≤ p) (hU : 2 ≤ U)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1) :
    (p - 1) * Fp < U * ((e + 1) * (p - 1) + e) := by
  have hP : 0 < p - 1 := by linarith
  have h2 : (p - 1) * ((p - 1) * Fp) < (p - 1) * (U * ((e + 1) * (p - 1) + e)) := by
    have : (p - 1) * ((p - 1) * Fp) = (p - 1) * (U * ((e + 1) * (p - 1) + e)) - U + 1 := by
      linear_combination h1
    linarith
  exact lt_of_mul_lt_mul_left h2 hP.le

/-- `(t-1)(A+1)(B+1)(C+1) ≤ t A B C` once `A, B, C ≥ 3t`. -/
theorem key3 (t A B C : ℤ) (ht : 2 ≤ t) (hA : 3 * t ≤ A) (hB : 3 * t ≤ B) (hC : 3 * t ≤ C) :
    (t - 1) * ((A + 1) * (B + 1) * (C + 1)) ≤ t * (A * B * C) := by
  have ht0 : 0 < t := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = A * B * C := ⟨_, rfl⟩
  have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
  have hAC : 0 ≤ A * C := mul_nonneg hA0 hC0
  have hBC : 0 ≤ B * C := mul_nonneg hB0 hC0
  -- t (AB + AC + BC) ≤ X
  have s1 : 3 * t * (A * B) ≤ X := by
    rw [hX]; have := mul_le_mul_of_nonneg_left hC hAB; nlinarith only [this]
  have s2 : 3 * t * (A * C) ≤ X := by
    rw [hX]; have := mul_le_mul_of_nonneg_left hB hAC; nlinarith only [this]
  have s3 : 3 * t * (B * C) ≤ X := by
    rw [hX]; have := mul_le_mul_of_nonneg_left hA hBC; nlinarith only [this]
  have hpair : t * (A * B + A * C + B * C) ≤ X := by nlinarith only [s1, s2, s3]
  -- 3 t² (A + B + C) ≤ X
  have q1 : 3 * t * A ≤ A * B := by have := mul_le_mul_of_nonneg_left hB hA0; nlinarith only [this]
  have q2 : 3 * t * B ≤ B * C := by have := mul_le_mul_of_nonneg_left hC hB0; nlinarith only [this]
  have q3 : 3 * t * C ≤ A * C := by have := mul_le_mul_of_nonneg_left hA hC0; nlinarith only [this]
  have r1 : 9 * t ^ 2 * A ≤ X := by
    have := mul_le_mul_of_nonneg_left q1 (by linarith : (0:ℤ) ≤ 3 * t)
    nlinarith only [this, s1]
  have r2 : 9 * t ^ 2 * B ≤ X := by
    have := mul_le_mul_of_nonneg_left q2 (by linarith : (0:ℤ) ≤ 3 * t)
    nlinarith only [this, s3]
  have r3 : 9 * t ^ 2 * C ≤ X := by
    have := mul_le_mul_of_nonneg_left q3 (by linarith : (0:ℤ) ≤ 3 * t)
    nlinarith only [this, s2]
  have hsum : 3 * t ^ 2 * (A + B + C) ≤ X := by nlinarith only [r1, r2, r3]
  -- 27 t³ ≤ X
  have hcube : 27 * t ^ 3 ≤ X := by
    have h3 : 3 * t * (3 * t) ≤ A * B := mul_le_mul hA hB (by linarith) hA0
    have := mul_le_mul h3 hC (by linarith) hAB
    rw [hX]; nlinarith only [this]
  -- combine
  have e1 : (t - 1) * (t * (A * B + A * C + B * C)) ≤ (t - 1) * X :=
    mul_le_mul_of_nonneg_left hpair (by linarith)
  have e2 : (t - 1) * (3 * t ^ 2 * (A + B + C)) ≤ (t - 1) * X :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have e2' : 3 * t * ((t - 1) * t * (A + B + C)) ≤ t * X := by linarith only [e2, hX0]
  have e2'' : 3 * ((t - 1) * t * (A + B + C)) ≤ X := by
    have : t * (3 * ((t - 1) * t * (A + B + C))) ≤ t * X := by linarith only [e2']
    exact le_of_mul_le_mul_left this ht0
  have e3 : 3 * ((t - 1) * t) ≤ X := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ t by linarith) (sq_nonneg t)
    nlinarith only [hcube, h, ht0]
  have hexp : t * ((t - 1) * ((A + 1) * (B + 1) * (C + 1))) =
      (t - 1) * (t * X) + (t - 1) * (t * (A * B + A * C + B * C)) +
      (t - 1) * t * (A + B + C) + t * (t - 1) := by
    rw [hX]; ring
  have goal' : t * ((t - 1) * ((A + 1) * (B + 1) * (C + 1))) ≤ t * (t * X) := by
    rw [hexp]
    have : (t - 1) * (t * X) + X = t * (t * X) - (t - 1) * X := by ring
    linarith only [e1, e2'', e3, hX0, this]
  rw [← hX]
  exact le_of_mul_le_mul_left goal' ht0

/-- Integer core: three prime powers whose primes are all `≥ 3(τ+1) + 1` give no fixed point. -/
theorem three_core (p q r e b c U V W Fp Fq Fr : ℤ)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 3 * ((e + 1) * (b + 1) * (c + 1) + 1) ≤ p - 1)
    (hq : 3 * ((e + 1) * (b + 1) * (c + 1) + 1) ≤ q - 1)
    (hr : 3 * ((e + 1) * (b + 1) * (c + 1) + 1) ≤ r - 1)
    (hU : 2 ≤ U) (hV : 2 ≤ V) (hW : 2 ≤ W)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1)
    (h2 : (q - 1) ^ 2 * Fq = V * ((b + 1) * (q - 1) ^ 2 + b * (q - 1) - 1) + 1)
    (h3 : (r - 1) ^ 2 * Fr = W * ((c + 1) * (r - 1) ^ 2 + c * (r - 1) - 1) + 1)
    (heq : Fp * Fq * Fr = ((e + 1) * (b + 1) * (c + 1) + 1) * (U * V * W)) : False := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (e + 1) * (b + 1) * (c + 1) + 1 := ⟨_, rfl⟩
  rw [← ht] at hp hq hr heq
  have hτ : 1 ≤ (e + 1) * (b + 1) * (c + 1) := by
    have : 1 ≤ (e + 1) * (b + 1) := by nlinarith
    nlinarith
  have ht2 : 2 ≤ t := by linarith
  have u1 := f_upper p e U Fp (by linarith) hU h1
  have u2 := f_upper q b V Fq (by linarith) hV h2
  have u3 := f_upper r c W Fr (by linarith) hW h3
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = p - 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = q - 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = r - 1 := ⟨_, rfl⟩
  rw [← hA] at u1 hp
  rw [← hB] at u2 hq
  rw [← hC] at u3 hr
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  have hFp0 : 0 < Fp := by
    have h := h1; rw [← hA] at h
    have hx : 0 ≤ e * A := mul_nonneg he hA0.le
    have hx2 : A ^ 2 ≤ (e + 1) * A ^ 2 := le_mul_of_one_le_left (sq_nonneg A) (by linarith)
    have h2A : (2:ℤ) ≤ A := by linarith
    have hx3 : 2 ≤ A ^ 2 := by nlinarith only [h2A]
    have hG : 0 < (e + 1) * A ^ 2 + e * A - 1 := by linarith only [hx, hx2, hx3]
    have hm := mul_pos (by linarith : (0:ℤ) < U) hG
    have : 0 < A ^ 2 * Fp := by rw [h]; linarith only [hm]
    exact pos_of_mul_pos_right this (sq_nonneg A)
  have hFq0 : 0 < Fq := by
    have h := h2; rw [← hB] at h
    have hx : 0 ≤ b * B := mul_nonneg hb hB0.le
    have hx2 : B ^ 2 ≤ (b + 1) * B ^ 2 := le_mul_of_one_le_left (sq_nonneg B) (by linarith)
    have h2B : (2:ℤ) ≤ B := by linarith
    have hx3 : 2 ≤ B ^ 2 := by nlinarith only [h2B]
    have hG : 0 < (b + 1) * B ^ 2 + b * B - 1 := by linarith only [hx, hx2, hx3]
    have hm := mul_pos (by linarith : (0:ℤ) < V) hG
    have : 0 < B ^ 2 * Fq := by rw [h]; linarith only [hm]
    exact pos_of_mul_pos_right this (sq_nonneg B)
  have hFr0 : 0 < Fr := by
    have h := h3; rw [← hC] at h
    have hx : 0 ≤ c * C := mul_nonneg hc hC0.le
    have hx2 : C ^ 2 ≤ (c + 1) * C ^ 2 := le_mul_of_one_le_left (sq_nonneg C) (by linarith)
    have h2C : (2:ℤ) ≤ C := by linarith
    have hx3 : 2 ≤ C ^ 2 := by nlinarith only [h2C]
    have hG : 0 < (c + 1) * C ^ 2 + c * C - 1 := by linarith only [hx, hx2, hx3]
    have hm := mul_pos (by linarith : (0:ℤ) < W) hG
    have : 0 < C ^ 2 * Fr := by rw [h]; linarith only [hm]
    exact pos_of_mul_pos_right this (sq_nonneg C)
  -- product of the three strict bounds
  have m12 : (A * Fp) * (B * Fq) < (U * ((e + 1) * A + e)) * (V * ((b + 1) * B + b)) :=
    mul_lt_mul'' u1 u2 (mul_nonneg hA0.le hFp0.le) (mul_nonneg hB0.le hFq0.le)
  have m123 : (A * Fp) * (B * Fq) * (C * Fr) <
      (U * ((e + 1) * A + e)) * (V * ((b + 1) * B + b)) * (W * ((c + 1) * C + c)) :=
    mul_lt_mul'' m12 u3 (by positivity) (mul_nonneg hC0.le hFr0.le)
  have hUVW : 0 < U * V * W := by positivity
  have hL : (A * Fp) * (B * Fq) * (C * Fr) = (t * (A * B * C)) * (U * V * W) := by
    linear_combination (A * B * C) * heq
  have hR : (U * ((e + 1) * A + e)) * (V * ((b + 1) * B + b)) * (W * ((c + 1) * C + c)) =
      (((e + 1) * A + e) * ((b + 1) * B + b) * ((c + 1) * C + c)) * (U * V * W) := by ring
  rw [hL, hR] at m123
  have hlt := lt_of_mul_lt_mul_right m123 hUVW.le
  -- ((e+1)A + e) ≤ (e+1)(A+1), etc.
  have he1 : 0 ≤ e + 1 := by linarith
  have hb1 : 0 ≤ b + 1 := by linarith
  have hc1 : 0 ≤ c + 1 := by linarith
  have x2 : 0 ≤ (b + 1) * B + b := by have := mul_nonneg hb1 hB0.le; linarith
  have x3 : 0 ≤ (c + 1) * C + c := by have := mul_nonneg hc1 hC0.le; linarith
  have z1 : 0 ≤ (e + 1) * (A + 1) := mul_nonneg he1 (by linarith)
  have z2 : 0 ≤ (b + 1) * (B + 1) := mul_nonneg hb1 (by linarith)
  have y12 : ((e + 1) * A + e) * ((b + 1) * B + b) ≤ ((e + 1) * (A + 1)) * ((b + 1) * (B + 1)) :=
    mul_le_mul (by linarith) (by linarith) x2 z1
  have y123 : ((e + 1) * A + e) * ((b + 1) * B + b) * ((c + 1) * C + c) ≤
      ((e + 1) * (A + 1)) * ((b + 1) * (B + 1)) * ((c + 1) * (C + 1)) :=
    mul_le_mul y12 (by linarith) x3 (mul_nonneg z1 z2)
  have hk := key3 t A B C ht2 hp hq hr
  have hτt : (e + 1) * (b + 1) * (c + 1) = t - 1 := by rw [ht]; ring
  have hz : ((e + 1) * (A + 1)) * ((b + 1) * (B + 1)) * ((c + 1) * (C + 1)) =
      (t - 1) * ((A + 1) * (B + 1) * (C + 1)) := by rw [← hτt]; ring
  linarith only [hlt, y123, hk, hz]

/-- Three primes, all at least `3(τ + 1) + 1`: no fixed point. -/
theorem three_prime {x y z e b c : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : 1 ≤ e) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hbx : 3 * ((e + 1) * (b + 1) * (c + 1)) + 4 ≤ x)
    (hby : 3 * ((e + 1) * (b + 1) * (c + 1)) + 4 ≤ y)
    (hbz : 3 * ((e + 1) * (b + 1) * (c + 1)) + 4 ≤ z) :
    a (x ^ e * y ^ b * z ^ c) ≠ x ^ e * y ^ b * z ^ c := by
  intro hf
  have hc1 : (x ^ e).Coprime (y ^ b) := Nat.coprime_pow_primes e b hx hy hxy
  have hc2 : (x ^ e * y ^ b).Coprime (z ^ c) :=
    Nat.Coprime.mul (Nat.coprime_pow_primes e c hx hz hxz) (Nat.coprime_pow_primes b c hy hz hyz)
  have hn0 : x ^ e * y ^ b * z ^ c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero e hx.ne_zero) (pow_ne_zero b hy.ne_zero)) (pow_ne_zero c hz.ne_zero)
  have hm := moment_eq hn0
  rw [hf, full_mul hc2, full_mul hc1, hc2.card_divisors_mul, hc1.card_divisors_mul, card_pow hx,
    card_pow hy, card_pow hz, full_prime_pow hx, full_prime_pow hy, full_prime_pow hz] at hm
  obtain ⟨Fx, hFx⟩ : ∃ F, F = ∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j := ⟨_, rfl⟩
  obtain ⟨Fy, hFy⟩ : ∃ F, F = ∑ j ∈ Finset.range (b + 1), (j + 1) * y ^ j := ⟨_, rfl⟩
  obtain ⟨Fz, hFz⟩ : ∃ F, F = ∑ j ∈ Finset.range (c + 1), (j + 1) * z ^ j := ⟨_, rfl⟩
  rw [← hFx, ← hFy, ← hFz] at hm
  have heqN : Fx * Fy * Fz = ((e + 1) * (b + 1) * (c + 1) + 1) * (x ^ e * y ^ b * z ^ c) := by
    rw [hm]; ring
  have h1 := sum_closed x e
  have h2 := sum_closed y b
  have h3 := sum_closed z c
  rw [← hFx] at h1
  rw [← hFy] at h2
  rw [← hFz] at h3
  have hx2 : 2 ≤ x := hx.two_le
  have hy2 : 2 ≤ y := hy.two_le
  have hz2 : 2 ≤ z := hz.two_le
  have hU : 2 ≤ x ^ e := le_trans hx2 (Nat.le_self_pow (by omega) x)
  have hV : 2 ≤ y ^ b := le_trans hy2 (Nat.le_self_pow (by omega) y)
  have hW : 2 ≤ z ^ c := le_trans hz2 (Nat.le_self_pow (by omega) z)
  apply three_core (x : ℤ) y z e b c ((x : ℤ) ^ e) ((y : ℤ) ^ b) ((z : ℤ) ^ c) Fx Fy Fz
    (by positivity) (by positivity) (by positivity)
  · have : ((3 * ((e + 1) * (b + 1) * (c + 1)) + 4 : ℕ) : ℤ) ≤ (x : ℤ) := by exact_mod_cast hbx
    push_cast at this; linarith
  · have : ((3 * ((e + 1) * (b + 1) * (c + 1)) + 4 : ℕ) : ℤ) ≤ (y : ℤ) := by exact_mod_cast hby
    push_cast at this; linarith
  · have : ((3 * ((e + 1) * (b + 1) * (c + 1)) + 4 : ℕ) : ℤ) ≤ (z : ℤ) := by exact_mod_cast hbz
    push_cast at this; linarith
  · exact_mod_cast hU
  · exact_mod_cast hV
  · exact_mod_cast hW
  · exact h1
  · exact h2
  · exact h3
  · have := congrArg (fun t : ℕ => (t : ℤ)) heqN
    push_cast at this
    exact this

/-- Exactly three prime factors and least prime `≥ 3 τ(n) + 4`: no fixed point. -/
theorem big_three {n : ℕ} (hn : 1 < n) (h3 : n.primeFactors.card = 3)
    (hbig : 3 * n.divisors.card + 4 ≤ n.minFac) : a n ≠ n := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp h3
  have hx : x.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have hy : y.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have hz : z.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have hxd : x ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
  have hyd : y ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
  have hzd : z ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
  have hfx : 0 < n.factorization x := hx.factorization_pos_of_dvd hn0 hxd
  have hfy : 0 < n.factorization y := hy.factorization_pos_of_dvd hn0 hyd
  have hfz : 0 < n.factorization z := hz.factorization_pos_of_dvd hn0 hzd
  have hxn : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
  have hrep : n = x ^ n.factorization x * y ^ n.factorization y * z ^ n.factorization z := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, Finset.prod_insert hxn, Finset.prod_pair hyz,
      mul_assoc]
  have hτ : n.divisors.card = (n.factorization x + 1) * (n.factorization y + 1) *
      (n.factorization z + 1) := by
    rw [Nat.card_divisors hn0, hs, Finset.prod_insert hxn, Finset.prod_pair hyz, mul_assoc]
  have hmx : n.minFac ≤ x := Nat.minFac_le_of_dvd hx.two_le hxd
  have hmy : n.minFac ≤ y := Nat.minFac_le_of_dvd hy.two_le hyd
  have hmz : n.minFac ≤ z := Nat.minFac_le_of_dvd hz.two_le hzd
  rw [hτ] at hbig
  rw [hrep]
  exact three_prime hx hy hz hxy hxz hyz hfx hfy hfz (by omega) (by omega) (by omega)

/-- `ω(n) = 3`, `τ(n) < p₀ < 3 τ(n) + 4`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  n.primeFactors.card = 3 → n.minFac < 3 * n.divisors.card + 4 → n.divisors.card < n.minFac →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- `ω(n) = 3`, `p₀ ≤ τ(n)`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  n.primeFactors.card = 3 → n.minFac ≤ n.divisors.card →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn hmin hd hle h3
  by_cases hs : n.minFac < 3 * n.divisors.card + 4
  · by_cases ht : n.divisors.card < n.minFac
    · exact h1 n hn hmin hd hle h3 hs ht
    · exact h2 n hn hmin hd hle h3 (by omega)
  · left
    exact big_three hn h3 (by omega)

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H1_R1
