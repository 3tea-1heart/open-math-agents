import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2 (`ω(n) ≥ 4`, least prime `p₀ > 433`,
`τ(n) ≤ 2(p₀ - 1)`, `n ≤ p₀^(τ(n)-1)`, `p₀ ≤ τ(n)`, `e τ(n) < (e+1) p` for every `p^e ∥ n`, `τ(n)` odd,
every exponent even, `∑_p v₂(e_p/2 + 1) = v₂(τ(n) + 1)`, an odd number `≥ 3` of exponents `≡ 2 (mod 4)`). Proves a polynomial bound on the second-smallest prime and a
trichotomy for the third-smallest prime of every fixed point, and a general step for every set of
its primes, for every `ω`, and splits on `ω(n) = 4` versus `ω(n) ≥ 5`.

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = T n`, `T = τ + 1`.
Let `X = p₀^a ∥ n`, `R = n / X`, `t = τ(R)`, `m = ω(n) - 1`, `q` the least prime of `R`, and
`Q = ∏_{s ∣ R} s`, `Q' = ∏_{s ∣ R} (s - 1)` over the primes of `R`.

* `F(X) F(R) = T X R` and `F(R) ≥ t R + 1`, so **`N = T X - t F(X)` is an integer `≥ 1`**.
* Each block has `(s - 1) F(s^e) < (e+1) s^(e+1)`, so `F(R) Q' < t R Q` and `N Q' < t F(X) (Q - Q')`.
* Every prime of `R` is `≥ q`, so `(q - 1 - m) Q ≤ (q - 1) Q'`; hence `N (q - 1 - m) < m t F(X)`.
* With `u = p₀ - 1`: `u² N = X K - t` for the integer `K = T u² - t G`, `G = (a+1)u² + a u - 1`,
  so `K ≥ 1`. For `a ≥ 2`, `u² N ≥ X/2` gives `q < m + 1 + 2 m t (G + 1)`; for `a = 1`,
  `t ≤ u` gives `K ≥ t`, `u² N ≥ u t` and `q < m + 1 + 3 m u²`.

So **every fixed point has a second prime `q < 4 ω(n) τ(n) p₀²`**.

* **Third prime.** With `Y = q^b ∥ n`, `v = q - 1`, `t' = τ(n/(XY))` and `r` the third prime, the
  same argument for the split `A = XY` gives `N' = T X Y - t' F(X) F(Y) ≥ 1`,
  `N' (r - 1 - m') < m' t' F(X) F(Y)` (`m' = ω - 2`), and
  `u² v² N' = X Y L - t'(X G_p + Y G_q + 1)` with `L = T u² v² - t' G_p G_q ≥ 1`. If
  `2 t'(X G_p + Y G_q + 1) ≤ X Y L` then `r < 3 ω τ p₀² q²`; otherwise `q^b < 6 t' G_p < 6 τ p₀²`
  or `p₀^a < 6 t' G_q < 6 τ q²`.

Every `n` violating either bound is removed, for every `ω(n) ≥ 4` (e.g. all `n` with
`q ≥ 4 ω τ p₀²`, and all `n` with `r ≥ 3 ω τ p₀² q²`, `q^b ≥ 6 τ p₀²` and `p₀^a ≥ 6 τ q²`).

* **General step** (`gen_step`, `gen_nat`; for every set `I` of primes of `n` and every `A ⊆ I`;
  `B = I \ A`, `J` = the other primes, `c = ∏_J (e+1)`, `X_i = i^(e_i)`,
  `G_i = (e_i+1)(i-1)² + e_i(i-1) - 1`, `f = X G`): with `M = ∏_I (i-1)² · (T ∏_I X - c ∏_I F)` and
  `P_A = ∏_A (f + 1)`, `M + c P_A (∏_B (f+1) - ∏_B f) = ∏_B X · (∏_A X · T ∏_I (i-1)² - c ∏_B G · P_A)`,
  so the bracket is a positive integer. Either `2M ≥ ∏_B X`, and the least prime `q` of `J` has
  `q < |J| + 1 + 2 |J| τ ∏_I i² ∏_A X`; or, by pigeonhole over the `≤ 2^|I|` terms, some nonempty
  part `B \ T` of `B` has `∏_{B \ T} X < 2^(|I|+1) τ ∏_A X ∏_{A ∪ T} i²` (using `G < (e+1) i²`,
  `X G + 1 ≤ (e+1) i² X` and `c ∏_I (e+1) = τ`). Iterating this over `I` = the first `k` primes
  should bound every exponent of an `ω(n) = 4` fixed point by `641` (a paper computation of the case
  tree, not formalized here); both children carry the step for all `I`, `A`.

Children: `ω(n) = 4` (H1) or `ω(n) ≥ 5` (H2), both carrying the ladder bounds and the general step.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

/-- `F(r^e) ≡ 1 (mod r)`. -/
theorem sum_mod (r e : ℕ) : ∃ M, ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j = r * M + 1 := by
  refine ⟨∑ j ∈ Finset.range e, (j + 2) * r ^ j, ?_⟩
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, zero_add, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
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


/-- `(M - |s|) ∏ (A i + 1) ≤ M ∏ A i` when every `A i ≥ M ≥ 0`. -/
theorem key_prod (s : Finset ℕ) (A : ℕ → ℤ) (M : ℤ) (hM : 0 ≤ M) (hA : ∀ i ∈ s, M ≤ A i) :
    (M - s.card) * ∏ i ∈ s, (A i + 1) ≤ M * ∏ i ∈ s, A i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hAj := hA j (Finset.mem_insert_self j s)
    have ih' := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (A i + 1) := Finset.prod_nonneg (fun i hi => by
      have := hA i (Finset.mem_insert_of_mem hi); linarith)
    have hAj0 : 0 ≤ A j := le_trans hM hAj
    have hk : (0 : ℤ) ≤ s.card := Nat.cast_nonneg _
    have h1 : (M - ((s.card + 1 : ℕ) : ℤ)) * (A j + 1) ≤ (M - s.card) * A j := by
      push_cast; nlinarith only [hAj, hk]
    calc (M - ((s.card + 1 : ℕ) : ℤ)) * ((A j + 1) * ∏ i ∈ s, (A i + 1))
        = ((M - ((s.card + 1 : ℕ) : ℤ)) * (A j + 1)) * ∏ i ∈ s, (A i + 1) := by ring
      _ ≤ ((M - s.card) * A j) * ∏ i ∈ s, (A i + 1) := mul_le_mul_of_nonneg_right h1 hP
      _ = A j * ((M - s.card) * ∏ i ∈ s, (A i + 1)) := by ring
      _ ≤ A j * (M * ∏ i ∈ s, A i) := mul_le_mul_of_nonneg_left ih' hAj0
      _ = M * (A j * ∏ i ∈ s, A i) := by ring

/-- `F` of a product of prime powers over distinct primes is the product of the `F`s. -/
theorem full_prod (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (∏ p ∈ s, p ^ f p).divisors, d * d.divisors.card) =
      ∏ p ∈ s, ∑ d ∈ (p ^ f p).divisors, d * d.divisors.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hjp : j.Prime := hs j (Finset.mem_insert_self j s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : (j ^ f j).Coprime (∏ p ∈ s, p ^ f p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact Nat.coprime_pow_primes _ _ hjp (hs' p hp) (fun h => hj (h ▸ hp))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, full_mul hcop, ih hs']

theorem sum_lower (p k : ℕ) :
    (k + 2) * (p ^ k * p) + (k + 1) * p ^ k ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * p ^ j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
  have := Nat.zero_le (∑ j ∈ Finset.range k, (j + 1) * p ^ j)
  linarith

/-- Integer core of the second-prime bound (`u = p - 1`, `X = p^a`, `t = τ(n/p^a)`,
`m = ω(n) - 1`, `N = T X - t F(X)`). -/
theorem core_q (X FX t T a u q m N : ℤ) (hu : 433 ≤ u) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hτ : (a + 1) * t ≤ 2 * u) (hT : T = (a + 1) * t + 1) (hm : 0 ≤ m)
    (hFX : u ^ 2 * FX = X * ((a + 1) * u ^ 2 + a * u - 1) + 1)
    (hX : (a = 1 ∧ X = u + 1) ∨ (2 ≤ a ∧ (u + 1) ^ 2 ≤ X))
    (hN : N = T * X - t * FX) (hN1 : 1 ≤ N) (hq : N * (q - 1 - m) < m * t * FX) :
    q < 4 * (m + 1) * ((a + 1) * t) * (u + 1) ^ 2 := by
  by_contra hge
  push Not at hge
  have hu0 : 0 < u := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (u + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = (a + 1) * t := ⟨_, rfl⟩
  have hP1 : u ^ 2 ≤ P := by rw [hP]; nlinarith only [hu]
  have hτ2 : 2 ≤ τ := by rw [hτd]; nlinarith only [ha, ht]
  obtain ⟨W, hW⟩ : ∃ W, W = (m + 1) * τ * P := ⟨_, rfl⟩
  rw [← hP, ← hτd, show 4 * (m + 1) * τ * P = 4 * W by rw [hW]; ring] at hge
  have hW1 : 2 * (m + 1) ≤ W := by
    rw [hW]
    have h1 : 1 ≤ P := by nlinarith only [hP1, hu]
    have : (m + 1) * 2 ≤ (m + 1) * τ := mul_le_mul_of_nonneg_left hτ2 (by linarith)
    have : (m + 1) * τ ≤ (m + 1) * τ * P := by
      have : 0 ≤ (m + 1) * τ := by nlinarith only [hm, hτ2]
      nlinarith only [this, h1]
    linarith
  have hd : 0 < q - 1 - m := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = (a + 1) * u ^ 2 + a * u - 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = T * u ^ 2 - t * G := ⟨_, rfl⟩
  rw [← hG] at hFX
  have hNK : u ^ 2 * N = X * K - t := by
    rw [hN, hK]; linear_combination (-t) * hFX
  have hXpos : 0 < X := by
    rcases hX with ⟨_, h⟩ | ⟨_, h⟩
    · linarith
    · nlinarith only [h, hP1, hu, hP]
  have hK1 : 1 ≤ K := by
    have h0 : 0 < X * K := by nlinarith only [hNK, hN1, hu0, ht]
    by_contra h; push Not at h
    have : X * K ≤ 0 := by nlinarith only [h, hXpos]
    linarith
  have hmain : u ^ 2 * N * (q - 1 - m) < m * t * (X * G + 1) := by
    rw [← hFX]
    have := mul_lt_mul_of_pos_left hq (by positivity : (0:ℤ) < u ^ 2)
    linarith [this]
  rcases hX with ⟨ha1, hX1⟩ | ⟨ha2, hX2⟩
  · subst ha1
    have htu : t ≤ u := by linarith
    have hKt : t ≤ K := by
      have : K = u * (u - t) + t := by rw [hK, hG, hT]; ring
      rw [this]; nlinarith only [htu, hu0]
    have h1 : u * t ≤ u ^ 2 * N := by
      rw [hNK, hX1]; nlinarith only [hKt, ht, hu0]
    have h2 : u * t * (q - 1 - m) < m * t * (X * G + 1) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hd.le) hmain
    have h3 : u * (q - 1 - m) < m * (X * G + 1) := by
      have e : u * t * (q - 1 - m) = t * (u * (q - 1 - m)) := by ring
      have e' : m * t * (X * G + 1) = t * (m * (X * G + 1)) := by ring
      rw [e, e'] at h2
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    have h4e : X * G + 1 = 2 * u ^ 3 + 3 * u ^ 2 := by rw [hX1, hG]; ring
    have h4c : 3 * u ^ 2 ≤ u ^ 3 := by nlinarith only [hu]
    have h5 : u * (q - 1 - m) < u * (3 * m * u ^ 2) := by
      have : m * (X * G + 1) ≤ m * (3 * u ^ 3) :=
        mul_le_mul_of_nonneg_left (by rw [h4e]; linarith) hm
      have e : m * (3 * u ^ 3) = u * (3 * m * u ^ 2) := by ring
      linarith
    have h6 : q - 1 - m < 3 * m * u ^ 2 := lt_of_mul_lt_mul_left h5 hu0.le
    have h7 : m * u ^ 2 ≤ W := by
      have i1 : m * u ^ 2 ≤ (m + 1) * P := by nlinarith only [hP1, hm, hu0]
      have i2 : (m + 1) * P ≤ W := by
        rw [hW]
        have : 0 ≤ (m + 1) * P := by nlinarith only [hP1, hm]
        nlinarith only [this, hτ2]
      linarith
    linarith
  · have htu : t ≤ u := by nlinarith only [hτ, ha2, ht]
    have ht2 : 2 * t < X := by nlinarith only [hX2, htu, hP, hu, hP1]
    have h1 : X - t ≤ u ^ 2 * N := by rw [hNK]; nlinarith only [hK1, hXpos]
    have h2 : (X - t) * (q - 1 - m) < m * t * (X * G + 1) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hd.le) hmain
    have hG0 : 0 ≤ G := by rw [hG]; nlinarith only [ha, hu]
    have h3 : X * (q - 1 - m) < X * (2 * m * t * (G + 1)) := by
      have i1 : X * (q - 1 - m) ≤ 2 * ((X - t) * (q - 1 - m)) := by
        nlinarith only [ht2, hd]
      have i2 : m * t * (X * G + 1) ≤ X * (m * t * (G + 1)) := by
        have h0 : 0 ≤ m * t := by nlinarith only [hm, ht]
        have : m * t * (X * G + 1) = X * (m * t * G) + m * t := by ring
        have : m * t ≤ X * (m * t) := by nlinarith only [h0, hXpos]
        nlinarith only [this, h0]
      have e : X * (2 * m * t * (G + 1)) = 2 * (X * (m * t * (G + 1))) := by ring
      linarith
    have h4 : q - 1 - m < 2 * m * t * (G + 1) := lt_of_mul_lt_mul_left h3 hXpos.le
    have h5 : t * (G + 1) ≤ τ * P := by
      have : G + 1 ≤ (a + 1) * P := by rw [hG, hP]; nlinarith only [ha, hu]
      rw [hτd]; nlinarith only [this, ht]
    have h6 : 2 * m * t * (G + 1) ≤ 2 * W := by
      have : m * (t * (G + 1)) ≤ m * (τ * P) := mul_le_mul_of_nonneg_left h5 hm
      have : 0 ≤ τ * P := by nlinarith only [hτ2, hP1]
      have e : W = m * (τ * P) + τ * P := by rw [hW]; ring
      nlinarith only [this, e, ‹m * (t * (G + 1)) ≤ m * (τ * P)›]
    linarith

/-- From `F(X) F(R) = T X R`, `F(R) ≥ t R + 1`, `F(R) Q' < t R Q` and the product bound
`(q - 1 - m) Q ≤ (q - 1) Q'`: `N = T X - t F(X) ≥ 1` and `N (q - 1 - m) < m t F(X)`. -/
theorem combine (FX FR T X R t Q Q' q m : ℤ) (hR : 0 < R) (hFX : 0 < FX) (hQ : 0 < Q)
    (hq : 2 ≤ q) (ht : 1 ≤ t) (h1 : FX * FR = T * X * R) (h2 : t * R + 1 ≤ FR)
    (h3 : FR * Q' < t * R * Q) (h4 : (q - 1 - m) * Q ≤ (q - 1) * Q') :
    1 ≤ T * X - t * FX ∧ (T * X - t * FX) * (q - 1 - m) < m * t * FX := by
  obtain ⟨N, hN⟩ : ∃ N, N = T * X - t * FX := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have : FX * (t * R + 1) ≤ FX * FR := mul_le_mul_of_nonneg_left h2 hFX.le
    have e : R * N = FX * FR - FX * (t * R + 1) + FX := by rw [hN, h1]; ring
    have : 0 < R * N := by linarith
    by_contra h; push Not at h
    have : R * N ≤ 0 := by nlinarith only [h, hR]
    linarith
  refine ⟨hN ▸ hN1, ?_⟩
  rw [← hN]
  have h5 : N * Q' < t * FX * (Q - Q') := by
    have : FX * (FR * Q') < FX * (t * R * Q) := mul_lt_mul_of_pos_left h3 hFX
    have e : R * (N * Q' - t * FX * (Q - Q')) = FX * (FR * Q') - FX * (t * R * Q) := by
      rw [hN]; linear_combination (-Q') * h1
    have : R * (N * Q' - t * FX * (Q - Q')) < 0 := by linarith
    by_contra h; push Not at h
    have : 0 ≤ R * (N * Q' - t * FX * (Q - Q')) := by nlinarith only [h, hR]
    linarith
  have hq1 : 0 < q - 1 := by linarith
  have h6 : N * ((q - 1) * Q') < t * FX * ((q - 1) * (Q - Q')) := by
    have := mul_lt_mul_of_pos_left h5 hq1
    linarith [this]
  have h7 : (q - 1) * (Q - Q') ≤ m * Q := by linarith
  have htF : 0 ≤ t * FX := by nlinarith only [ht, hFX]
  have h8 : N * ((q - 1 - m) * Q) ≤ N * ((q - 1) * Q') :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h9 : N * (q - 1 - m) * Q < m * t * FX * Q := by
    have : t * FX * ((q - 1) * (Q - Q')) ≤ t * FX * (m * Q) := mul_le_mul_of_nonneg_left h7 htF
    have e1 : N * (q - 1 - m) * Q = N * ((q - 1 - m) * Q) := by ring
    have e2 : m * t * FX * Q = t * FX * (m * Q) := by ring
    linarith
  exact lt_of_mul_lt_mul_right h9 hQ.le

/-- `∏ C ≥ ∏ B + 1` for a nonempty set when every `B i ≥ 1` and `C i ≥ B i + 1`. -/
theorem prod_ge (s : Finset ℕ) (B C : ℕ → ℤ) (hs : s.Nonempty) (hB : ∀ i ∈ s, 1 ≤ B i)
    (hC : ∀ i ∈ s, B i + 1 ≤ C i) : (∏ i ∈ s, B i) + 1 ≤ ∏ i ∈ s, C i := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hBj := hB j (Finset.mem_insert_self j s)
    have hCj := hC j (Finset.mem_insert_self j s)
    have hPB : 1 ≤ ∏ i ∈ s, B i := by
      have : ∀ i ∈ s, (1 : ℤ) ≤ B i := fun i hi => hB i (Finset.mem_insert_of_mem hi)
      exact Finset.one_le_prod this
    have hBC : ∏ i ∈ s, B i ≤ ∏ i ∈ s, C i := by
      apply Finset.prod_le_prod
      · intro i hi; have := hB i (Finset.mem_insert_of_mem hi); linarith
      · intro i hi; have := hC i (Finset.mem_insert_of_mem hi); linarith
    nlinarith only [hBj, hCj, hPB, hBC]

/-- **Second-prime bound, any `ω`.** A fixed point with least prime `p > 433`, `τ(n) ≤ 2(p - 1)`
and `ω(n) ≥ 2` has a second prime `q` with `p < q < 4 ω(n) τ(n) p²`. -/
theorem second_prime {n : ℕ} (hn : 1 < n) (hfix : a n = n) (hmin : 433 < n.minFac)
    (hτn : n.divisors.card ≤ 2 * (n.minFac - 1)) (h2 : 2 ≤ n.primeFactors.card) :
    ∃ q ∈ n.primeFactors, n.minFac < q ∧
      q < 4 * n.primeFactors.card * n.divisors.card * n.minFac ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  rw [← hpdef] at hmin hτn ⊢
  have hpP : p.Prime := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  rw [← hs] at h2 ⊢
  have hsP : ∀ x ∈ s, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have hsd : ∀ x ∈ s, x ∣ n := fun x hx => Nat.dvd_of_mem_primeFactors (hs ▸ hx)
  have hps : p ∈ s := by
    rw [hs]; exact Nat.mem_primeFactors.mpr ⟨hpP, hpdef ▸ Nat.minFac_dvd n, hn0⟩
  have hrep : n = ∏ x ∈ s, x ^ v x := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, hv]
  have hτc : n.divisors.card = ∏ x ∈ s, (v x + 1) := by
    rw [Nat.card_divisors hn0, hs, hv]
  have hm := moment_eq hn0
  rw [hfix] at hm
  have hG : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod s v hsP]
    exact Finset.prod_congr rfl (fun x hx => full_prime_pow (hsP x hx))
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = n.divisors.card := ⟨_, rfl⟩
  rw [← hτd] at hτn ⊢
  have hidN : (∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j) = (τ + 1) * n := by
    rw [← hG, hm, ← hτd]; ring
  have hvpos : ∀ x ∈ s, 1 ≤ v x := by
    intro x hx; rw [hv]; exact (hsP x hx).factorization_pos_of_dvd hn0 (hsd x hx)
  have hge_p : ∀ x ∈ s, p ≤ x := fun x hx => hpdef ▸ Nat.minFac_le_of_dvd (hsP x hx).two_le (hsd x hx)
  -- split off the least prime
  obtain ⟨S, hSd⟩ : ∃ S, S = s.erase p := ⟨_, rfl⟩
  have hsS : s = insert p S := by rw [hSd, Finset.insert_erase hps]
  have hpS : p ∉ S := by rw [hSd]; exact Finset.notMem_erase p s
  have hcard : s.card = S.card + 1 := by rw [hsS, Finset.card_insert_of_notMem hpS]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSs : ∀ x ∈ S, x ∈ s := fun x hx => by rw [hsS]; exact Finset.mem_insert_of_mem hx
  obtain ⟨q, hqd⟩ : ∃ q, q = S.min' hSne := ⟨_, rfl⟩
  have hqS : q ∈ S := hqd ▸ S.min'_mem hSne
  have hqle : ∀ x ∈ S, q ≤ x := fun x hx => hqd ▸ S.min'_le x hx
  have hqp : q ≠ p := fun h => hpS (h ▸ hqS)
  have hpq : p < q := lt_of_le_of_ne (hge_p q (hSs q hqS)) (Ne.symm hqp)
  refine ⟨q, hSs q hqS, hpq, ?_⟩
  -- integer quantities
  obtain ⟨A, hA⟩ : ∃ A, A = v p := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ hvpos p hps
  obtain ⟨FX, hFXd⟩ : ∃ F : ℤ, F = ((∑ j ∈ Finset.range (A + 1), (j + 1) * p ^ j : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨FR, hFRd⟩ : ∃ F : ℤ,
      F = ∏ x ∈ S, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℤ, R = ∏ x ∈ S, (x : ℤ) ^ v x := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℤ, t = ∏ x ∈ S, ((v x : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ S, (x : ℤ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ S, ((x : ℤ) - 1) := ⟨_, rfl⟩
  have hSP : ∀ x ∈ S, x.Prime := fun x hx => hsP x (hSs x hx)
  have hτZ : (τ : ℤ) = ((A : ℤ) + 1) * t := by
    rw [hτd, hτc, hsS, Finset.prod_insert hpS, htd, ← hA]; push_cast; ring
  have h1 : FX * FR = ((τ : ℤ) + 1) * (p : ℤ) ^ A * R := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hidN
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [hsS, Finset.prod_insert hpS] at this
    rw [hFXd, hFRd, hRd, hA]
    rw [this]
    conv_lhs => rw [hrep]
    rw [hsS, Finset.prod_insert hpS]
    push_cast; ring
  have hRpos : 0 < R := by
    rw [hRd]; exact Finset.prod_pos (fun x hx => by
      have : (0 : ℤ) < x := by exact_mod_cast (hSP x hx).pos
      positivity)
  have hQpos : 0 < Q := by
    rw [hQd]; exact Finset.prod_pos (fun x hx => by exact_mod_cast (hSP x hx).pos)
  have hFXpos : 0 < FX := by
    rw [hFXd]
    have : 1 ≤ ∑ j ∈ Finset.range (A + 1), (j + 1) * p ^ j := by
      rw [Finset.sum_range_succ']; simp
    exact_mod_cast this
  have ht1 : 1 ≤ t := by
    rw [htd]; exact Finset.one_le_prod (fun x hx => by
      have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
      linarith)
  -- lower bound F(R) ≥ t R + 1
  have h2' : t * R + 1 ≤ FR := by
    have hpg := prod_ge S (fun x => ((v x : ℤ) + 1) * (x : ℤ) ^ v x)
      (fun x => ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ)) hSne
      (fun x hx => by
        have : (1 : ℤ) ≤ (x : ℤ) ^ v x := one_le_pow₀ (by exact_mod_cast (hSP x hx).one_lt.le)
        have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
        nlinarith only [this, ‹(1 : ℤ) ≤ (x : ℤ) ^ v x›])
      (fun x hx => by
        have hv1 := hvpos x (hSs x hx)
        obtain ⟨k, hk⟩ : ∃ k, v x = k + 1 := ⟨v x - 1, by omega⟩
        have hl := sum_lower x k
        rw [hk, show k + 1 + 1 = k + 2 from rfl]
        have hx1 : 1 ≤ x ^ k := Nat.one_le_pow _ _ (hSP x hx).pos
        have : (k + 2) * x ^ (k + 1) + 1 ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * x ^ j := by
          rw [pow_succ]
          have : 1 ≤ (k + 1) * x ^ k := by nlinarith only [hx1]
          omega
        have := (Nat.cast_le (α := ℤ)).mpr this
        push_cast at this ⊢
        linarith)
    rw [Finset.prod_mul_distrib, ← htd, ← hRd, ← hFRd] at hpg
    exact hpg
  -- upper bound F(R) Q' < t R Q
  have h3 : FR * Q' < t * R * Q := by
    have hu : ∀ x ∈ S, ((x : ℤ) - 1) * ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) <
        (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) := by
      intro x hx
      have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
      have hU : (2 : ℤ) ≤ (x : ℤ) ^ v x := by
        have : (x : ℤ) ≤ (x : ℤ) ^ v x := by
          calc (x : ℤ) = (x : ℤ) ^ 1 := (pow_one _).symm
            _ ≤ (x : ℤ) ^ v x := pow_le_pow_right₀ (by linarith) (hvpos x (hSs x hx))
        linarith
      have h := f_upper (x : ℤ) (v x) ((x : ℤ) ^ v x) _ hp2 hU (sum_closed x (v x))
      have hU0 : (0 : ℤ) ≤ (x : ℤ) ^ v x := by positivity
      have : (x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) + v x) ≤
          (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) :=
        mul_le_mul_of_nonneg_left (by linarith) hU0
      linarith
    have hpos : ∀ x ∈ S, 0 < ((x : ℤ) - 1) *
        ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
      intro x hx
      have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
      have hF : (1 : ℤ) ≤ ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
        have : 1 ≤ ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j := by
          rw [Finset.sum_range_succ']; simp
        exact_mod_cast this
      nlinarith
    have hlt := Finset.prod_lt_prod_of_nonempty hpos hu hSne
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← hQ'd, ← hFRd, ← hRd, ← htd, ← hQd] at hlt
    linarith [hlt, show Q' * FR = FR * Q' by ring, show R * (t * Q) = t * R * Q by ring]
  -- product bound
  have h4 : ((q : ℤ) - 1 - S.card) * Q ≤ ((q : ℤ) - 1) * Q' := by
    have hk := key_prod S (fun x => (x : ℤ) - 1) ((q : ℤ) - 1)
      (by have : (2 : ℤ) ≤ q := by exact_mod_cast (hSP q hqS).two_le
          linarith)
      (fun x hx => by have : (q : ℤ) ≤ x := by exact_mod_cast hqle x hx
                      linarith)
    simp only [sub_add_cancel] at hk
    rw [← hQd, ← hQ'd] at hk
    exact hk
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast (hSP q hqS).two_le
  obtain ⟨hN1, hNq⟩ := combine FX FR ((τ : ℤ) + 1) ((p : ℤ) ^ A) R t Q Q' q S.card hRpos hFXpos
    hQpos hq2 ht1 h1 h2' h3 h4
  -- the integer core
  have hp434 : (434 : ℤ) ≤ p := by exact_mod_cast hmin
  have hτu : ((A : ℤ) + 1) * t ≤ 2 * ((p : ℤ) - 1) := by
    rw [← hτZ]
    have : τ ≤ 2 * (p - 1) := hτn
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have := (Nat.cast_le (α := ℤ)).mpr this
    push_cast at this
    rw [hp1] at this
    linarith
  have hFXc : ((p : ℤ) - 1) ^ 2 * FX =
      (p : ℤ) ^ A * (((A : ℤ) + 1) * ((p : ℤ) - 1) ^ 2 + (A : ℤ) * ((p : ℤ) - 1) - 1) + 1 := by
    rw [hFXd]; exact sum_closed p A
  have hXc : ((A : ℤ) = 1 ∧ (p : ℤ) ^ A = ((p : ℤ) - 1) + 1) ∨
      (2 ≤ (A : ℤ) ∧ (((p : ℤ) - 1) + 1) ^ 2 ≤ (p : ℤ) ^ A) := by
    rcases Nat.lt_or_ge A 2 with h | h
    · left
      have : A = 1 := by omega
      subst this; simp
    · right
      refine ⟨by exact_mod_cast h, ?_⟩
      simp only [sub_add_cancel]
      exact pow_le_pow_right₀ (by linarith) h
  have hcore := core_q ((p : ℤ) ^ A) FX t ((τ : ℤ) + 1) (A : ℤ) ((p : ℤ) - 1) (q : ℤ)
    (S.card : ℤ) _ (by linarith) (by exact_mod_cast hA1) ht1 hτu (by rw [hτZ]) (Nat.cast_nonneg _)
    hFXc hXc rfl hN1 hNq
  rw [← hτZ] at hcore
  simp only [sub_add_cancel] at hcore
  have : (q : ℤ) < ((4 * s.card * τ * p ^ 2 : ℕ) : ℤ) := by
    rw [hcard]; push_cast; linarith
  exact_mod_cast this

/-- Integer core of the third-prime trichotomy (`X = p^a`, `Y = q^b`, `u = p - 1`, `v = q - 1`,
`t = τ(n / (X Y))`, `m = ω(n) - 2`, `N = T X Y - t F(X) F(Y)`): either the third prime `r` is
`< (m+1) + 2 m τ p² q²`, or `Y < 6 t G_p`, or `X < 6 t G_q`. -/
theorem core_r (X Y FX FY t T a b u v r m N Gp Gq : ℤ) (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (ht : 1 ≤ t) (hm : 0 ≤ m) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hGp : Gp = (a + 1) * u ^ 2 + a * u - 1) (hGq : Gq = (b + 1) * v ^ 2 + b * v - 1)
    (hFX : u ^ 2 * FX = X * Gp + 1) (hFY : v ^ 2 * FY = Y * Gq + 1)
    (hN : N = T * (X * Y) - t * (FX * FY)) (hN1 : 1 ≤ N)
    (hr : N * (r - 1 - m) < m * t * (FX * FY)) :
    r < m + 1 + 2 * m * ((a + 1) * (b + 1) * t) * ((u + 1) ^ 2 * (v + 1) ^ 2) ∨
      Y < 6 * t * Gp ∨ X < 6 * t * Gq := by
  have hGp1 : 1 ≤ Gp := by rw [hGp]; nlinarith only [ha, hu]
  have hGq1 : 1 ≤ Gq := by rw [hGq]; nlinarith only [hb, hv]
  obtain ⟨L, hL⟩ : ∃ L, L = T * u ^ 2 * v ^ 2 - t * (Gp * Gq) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = t * (X * Gp + Y * Gq + 1) := ⟨_, rfl⟩
  have hNL : u ^ 2 * v ^ 2 * N = X * Y * L - M := by
    rw [hN, hL, hM]
    linear_combination (-t * (v ^ 2 * FY)) * hFX + (-t * (X * Gp + 1)) * hFY
  have hM0 : 0 < M := by
    have e1 : 1 ≤ X * Gp := by nlinarith only [hX, hGp1]
    have e2 : 1 ≤ Y * Gq := by nlinarith only [hY, hGq1]
    rw [hM]; exact mul_pos (by linarith) (by linarith)
  have huv : 0 < u ^ 2 * v ^ 2 := by positivity
  have hXY : 0 < X * Y := by nlinarith only [hX, hY]
  have hL1 : 1 ≤ L := by
    have : 0 < X * Y * L := by nlinarith only [hNL, hN1, huv, hM0]
    by_contra h; push Not at h
    have : X * Y * L ≤ 0 := by nlinarith only [h, hXY]
    linarith
  by_cases hreg : 2 * M ≤ X * Y * L
  · -- regime A
    left
    by_contra hge; push Not at hge
    have hW0 : 0 ≤ 2 * m * ((a + 1) * (b + 1) * t) * ((u + 1) ^ 2 * (v + 1) ^ 2) := by
      have : 0 ≤ (a + 1) * (b + 1) * t := by
        apply mul_nonneg; apply mul_nonneg <;> linarith
        linarith
      have : 0 ≤ 2 * m := by linarith
      positivity
    have hd : 0 ≤ r - 1 - m := by linarith
    have hXYL : X * Y ≤ X * Y * L := by
      have := mul_le_mul_of_nonneg_left hL1 hXY.le
      linarith
    have h1 : X * Y ≤ 2 * (u ^ 2 * v ^ 2 * N) := by linarith
    have h2 : u ^ 2 * v ^ 2 * N * (r - 1 - m) < m * t * ((X * Gp + 1) * (Y * Gq + 1)) := by
      have := mul_lt_mul_of_pos_left hr huv
      calc u ^ 2 * v ^ 2 * N * (r - 1 - m) = u ^ 2 * v ^ 2 * (N * (r - 1 - m)) := by ring
        _ < u ^ 2 * v ^ 2 * (m * t * (FX * FY)) := this
        _ = m * t * ((u ^ 2 * FX) * (v ^ 2 * FY)) := by ring
        _ = m * t * ((X * Gp + 1) * (Y * Gq + 1)) := by rw [hFX, hFY]
    have h3 : (X * Gp + 1) * (Y * Gq + 1) ≤ X * Y * ((Gp + 1) * (Gq + 1)) := by
      have j1 : 0 ≤ X * Gp * (Y - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have j2 : 0 ≤ Y * Gq * (X - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have j3 : 1 ≤ X * Y := by linarith
      have e : X * Y * ((Gp + 1) * (Gq + 1)) - (X * Gp + 1) * (Y * Gq + 1) =
          X * Gp * (Y - 1) + Y * Gq * (X - 1) + (X * Y - 1) := by ring
      linarith
    have h4 : X * Y * (r - 1 - m) < X * Y * (2 * m * t * ((Gp + 1) * (Gq + 1))) := by
      have i1 : X * Y * (r - 1 - m) ≤ 2 * (u ^ 2 * v ^ 2 * N * (r - 1 - m)) := by
        nlinarith only [h1, hd]
      have i2 : m * t * ((X * Gp + 1) * (Y * Gq + 1)) ≤ m * t * (X * Y * ((Gp + 1) * (Gq + 1))) :=
        mul_le_mul_of_nonneg_left h3 (by nlinarith only [hm, ht])
      have e : X * Y * (2 * m * t * ((Gp + 1) * (Gq + 1))) =
          2 * (m * t * (X * Y * ((Gp + 1) * (Gq + 1)))) := by ring
      linarith
    have h5 : r - 1 - m < 2 * m * t * ((Gp + 1) * (Gq + 1)) := lt_of_mul_lt_mul_left h4 hXY.le
    have h6 : (Gp + 1) * (Gq + 1) ≤ ((a + 1) * (u + 1) ^ 2) * ((b + 1) * (v + 1) ^ 2) := by
      have e1 : Gp + 1 ≤ (a + 1) * (u + 1) ^ 2 := by rw [hGp]; nlinarith only [ha, hu]
      have e2 : Gq + 1 ≤ (b + 1) * (v + 1) ^ 2 := by rw [hGq]; nlinarith only [hb, hv]
      exact mul_le_mul e1 e2 (by linarith) (by positivity)
    have h7 : 2 * m * t * ((Gp + 1) * (Gq + 1)) ≤
        2 * m * ((a + 1) * (b + 1) * t) * ((u + 1) ^ 2 * (v + 1) ^ 2) := by
      have : 0 ≤ 2 * m * t := by nlinarith only [hm, ht]
      have := mul_le_mul_of_nonneg_left h6 this
      linarith [this, show 2 * m * t * (((a + 1) * (u + 1) ^ 2) * ((b + 1) * (v + 1) ^ 2)) =
        2 * m * ((a + 1) * (b + 1) * t) * ((u + 1) ^ 2 * (v + 1) ^ 2) by ring]
    linarith
  · -- regime B
    push Not at hreg
    right
    by_contra hh; push Not at hh
    obtain ⟨hY6, hX6⟩ := hh
    have hXYlt : X * Y < 2 * M := by
      have := mul_le_mul_of_nonneg_left hL1 hXY.le
      linarith
    have i1 : 6 * (t * X * Gp) ≤ X * Y := by nlinarith only [hY6, hX]
    have i2 : 6 * (t * Y * Gq) ≤ X * Y := by nlinarith only [hX6, hY]
    have i3 : 6 * t ≤ X * Y := by
      have j1 : 6 * t ≤ 6 * t * Gq := by nlinarith only [ht, hGq1]
      have j2 : X ≤ X * Y := by nlinarith only [hX, hY]
      linarith
    have : 2 * M = 2 * (t * X * Gp) + 2 * (t * Y * Gq) + 2 * t := by rw [hM]; ring
    linarith

/-- **Third-prime trichotomy, any `ω ≥ 3`.** For a fixed point with least prime `p`, second prime
`q` and third prime `r`: `r < 3 ω(n) τ(n) p² q²`, or `q^b < 6 τ(n) p²`, or `p^a < 6 τ(n) q²`
(`p^a ∥ n`, `q^b ∥ n`). -/
theorem third_prime {n : ℕ} (hn : 1 < n) (hfix : a n = n) (h3 : 3 ≤ n.primeFactors.card) :
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, n.minFac < q ∧ q < r ∧
      (∀ x ∈ n.primeFactors, n.minFac < x → q ≤ x) ∧ (∀ x ∈ n.primeFactors, q < x → r ≤ x) ∧
      (r < 3 * n.primeFactors.card * n.divisors.card * (n.minFac ^ 2 * q ^ 2) ∨
        q ^ n.factorization q < 6 * n.divisors.card * n.minFac ^ 2 ∨
        n.minFac ^ n.factorization n.minFac < 6 * n.divisors.card * q ^ 2) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  rw [← hpdef]
  have hpP : p.Prime := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  rw [← hs] at h3 ⊢
  have hsP : ∀ x ∈ s, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have hsd : ∀ x ∈ s, x ∣ n := fun x hx => Nat.dvd_of_mem_primeFactors (hs ▸ hx)
  have hps : p ∈ s := by
    rw [hs]; exact Nat.mem_primeFactors.mpr ⟨hpP, hpdef ▸ Nat.minFac_dvd n, hn0⟩
  have hrep : n = ∏ x ∈ s, x ^ v x := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, hv]
  have hτc : n.divisors.card = ∏ x ∈ s, (v x + 1) := by
    rw [Nat.card_divisors hn0, hs, hv]
  have hm := moment_eq hn0
  rw [hfix] at hm
  have hG : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod s v hsP]
    exact Finset.prod_congr rfl (fun x hx => full_prime_pow (hsP x hx))
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = n.divisors.card := ⟨_, rfl⟩
  rw [← hτd]
  have hidN : (∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j) = (τ + 1) * n := by
    rw [← hG, hm, ← hτd]; ring
  have hvpos : ∀ x ∈ s, 1 ≤ v x := by
    intro x hx; rw [hv]; exact (hsP x hx).factorization_pos_of_dvd hn0 (hsd x hx)
  have hge_p : ∀ x ∈ s, p ≤ x := fun x hx => hpdef ▸ Nat.minFac_le_of_dvd (hsP x hx).two_le (hsd x hx)
  rw [← hv]
  -- split off the two least primes
  obtain ⟨S, hSd⟩ : ∃ S, S = s.erase p := ⟨_, rfl⟩
  have hsS : s = insert p S := by rw [hSd, Finset.insert_erase hps]
  have hpS : p ∉ S := by rw [hSd]; exact Finset.notMem_erase p s
  have hcard : s.card = S.card + 1 := by rw [hsS, Finset.card_insert_of_notMem hpS]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSs : ∀ x ∈ S, x ∈ s := fun x hx => by rw [hsS]; exact Finset.mem_insert_of_mem hx
  obtain ⟨q, hqd⟩ : ∃ q, q = S.min' hSne := ⟨_, rfl⟩
  have hqS : q ∈ S := hqd ▸ S.min'_mem hSne
  have hqle : ∀ x ∈ S, q ≤ x := fun x hx => hqd ▸ S.min'_le x hx
  have hqp : q ≠ p := fun h => hpS (h ▸ hqS)
  have hpq : p < q := lt_of_le_of_ne (hge_p q (hSs q hqS)) (Ne.symm hqp)
  obtain ⟨S₂, hS₂d⟩ : ∃ S₂, S₂ = S.erase q := ⟨_, rfl⟩
  have hSS : S = insert q S₂ := by rw [hS₂d, Finset.insert_erase hqS]
  have hqS₂ : q ∉ S₂ := by rw [hS₂d]; exact Finset.notMem_erase q S
  have hcard2 : S.card = S₂.card + 1 := by rw [hSS, Finset.card_insert_of_notMem hqS₂]
  have hS₂ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  have hS₂S : ∀ x ∈ S₂, x ∈ S := fun x hx => by rw [hSS]; exact Finset.mem_insert_of_mem hx
  obtain ⟨r, hrd⟩ : ∃ r, r = S₂.min' hS₂ne := ⟨_, rfl⟩
  have hrS : r ∈ S₂ := hrd ▸ S₂.min'_mem hS₂ne
  have hrle : ∀ x ∈ S₂, r ≤ x := fun x hx => hrd ▸ S₂.min'_le x hx
  have hrq : r ≠ q := fun h => hqS₂ (h ▸ hrS)
  have hqr : q < r := lt_of_le_of_ne (hqle r (hS₂S r hrS)) (Ne.symm hrq)
  have hmemS : ∀ x ∈ s, p < x → x ∈ S := fun x hx hpx => by
    rw [hSd]; exact Finset.mem_erase.mpr ⟨by omega, hx⟩
  have hmemS₂ : ∀ x ∈ s, q < x → x ∈ S₂ := fun x hx hqx => by
    rw [hS₂d]; exact Finset.mem_erase.mpr ⟨by omega, hmemS x hx (by omega)⟩
  refine ⟨q, hSs q hqS, r, hSs r (hS₂S r hrS), hpq, hqr,
    fun x hx hpx => hqle x (hmemS x hx hpx), fun x hx hqx => hrle x (hmemS₂ x hx hqx), ?_⟩
  have hSP : ∀ x ∈ S₂, x.Prime := fun x hx => hsP x (hSs x (hS₂S x hx))
  have hvpos₂ : ∀ x ∈ S₂, 1 ≤ v x := fun x hx => hvpos x (hSs x (hS₂S x hx))
  have hqP : q.Prime := hsP q (hSs q hqS)
  obtain ⟨A, hA⟩ : ∃ A, A = v p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = v q := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ hvpos p hps
  have hB1 : 1 ≤ B := hB ▸ hvpos q (hSs q hqS)
  obtain ⟨FX, hFXd⟩ : ∃ F : ℤ, F = ((∑ j ∈ Finset.range (A + 1), (j + 1) * p ^ j : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨FY, hFYd⟩ : ∃ F : ℤ, F = ((∑ j ∈ Finset.range (B + 1), (j + 1) * q ^ j : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨FR, hFRd⟩ : ∃ F : ℤ,
      F = ∏ x ∈ S₂, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℤ, R = ∏ x ∈ S₂, (x : ℤ) ^ v x := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℤ, t = ∏ x ∈ S₂, ((v x : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ S₂, (x : ℤ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ S₂, ((x : ℤ) - 1) := ⟨_, rfl⟩
  have hτZ : (τ : ℤ) = ((A : ℤ) + 1) * ((B : ℤ) + 1) * t := by
    rw [hτd, hτc, hsS, Finset.prod_insert hpS, hSS, Finset.prod_insert hqS₂, htd, ← hA, ← hB]
    push_cast; ring
  have h1 : (FX * FY) * FR = ((τ : ℤ) + 1) * ((p : ℤ) ^ A * (q : ℤ) ^ B) * R := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hidN
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [hsS, Finset.prod_insert hpS, hSS, Finset.prod_insert hqS₂] at this
    rw [hFXd, hFYd, hFRd, hRd, hA, hB]
    rw [show ((∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j : ℕ) : ℤ) *
        ((∑ j ∈ Finset.range (v q + 1), (j + 1) * q ^ j : ℕ) : ℤ) *
        ∏ x ∈ S₂, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j : ℕ) : ℤ) *
        (((∑ j ∈ Finset.range (v q + 1), (j + 1) * q ^ j : ℕ) : ℤ) *
        ∏ x ∈ S₂, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ)) by ring]
    rw [this]
    conv_lhs => rw [hrep]
    rw [hsS, Finset.prod_insert hpS, hSS, Finset.prod_insert hqS₂]
    push_cast; ring
  have hRpos : 0 < R := by
    rw [hRd]; exact Finset.prod_pos (fun x hx => by
      have : (0 : ℤ) < x := by exact_mod_cast (hSP x hx).pos
      positivity)
  have hQpos : 0 < Q := by
    rw [hQd]; exact Finset.prod_pos (fun x hx => by exact_mod_cast (hSP x hx).pos)
  have hFpos : ∀ (x e : ℕ), (1 : ℤ) ≤ ((∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
    intro x e
    have : 1 ≤ ∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j := by
      rw [Finset.sum_range_succ']; simp
    exact_mod_cast this
  have hFXY : 0 < FX * FY := by
    rw [hFXd, hFYd]
    exact mul_pos (by linarith [hFpos p A]) (by linarith [hFpos q B])
  have ht1 : 1 ≤ t := by
    rw [htd]; exact Finset.one_le_prod (fun x hx => by
      have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
      linarith)
  have h2' : t * R + 1 ≤ FR := by
    have hpg := prod_ge S₂ (fun x => ((v x : ℤ) + 1) * (x : ℤ) ^ v x)
      (fun x => ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ)) hS₂ne
      (fun x hx => by
        have : (1 : ℤ) ≤ (x : ℤ) ^ v x := one_le_pow₀ (by exact_mod_cast (hSP x hx).one_lt.le)
        have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
        nlinarith only [this, ‹(1 : ℤ) ≤ (x : ℤ) ^ v x›])
      (fun x hx => by
        have hv1 := hvpos₂ x hx
        obtain ⟨k, hk⟩ : ∃ k, v x = k + 1 := ⟨v x - 1, by omega⟩
        have hl := sum_lower x k
        rw [hk, show k + 1 + 1 = k + 2 from rfl]
        have hx1 : 1 ≤ x ^ k := Nat.one_le_pow _ _ (hSP x hx).pos
        have : (k + 2) * x ^ (k + 1) + 1 ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * x ^ j := by
          rw [pow_succ]
          have : 1 ≤ (k + 1) * x ^ k := by nlinarith only [hx1]
          omega
        have := (Nat.cast_le (α := ℤ)).mpr this
        push_cast at this ⊢
        linarith)
    rw [Finset.prod_mul_distrib, ← htd, ← hRd, ← hFRd] at hpg
    exact hpg
  have h3 : FR * Q' < t * R * Q := by
    have hu : ∀ x ∈ S₂, ((x : ℤ) - 1) * ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) <
        (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) := by
      intro x hx
      have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
      have hU : (2 : ℤ) ≤ (x : ℤ) ^ v x := by
        have : (x : ℤ) ≤ (x : ℤ) ^ v x := by
          calc (x : ℤ) = (x : ℤ) ^ 1 := (pow_one _).symm
            _ ≤ (x : ℤ) ^ v x := pow_le_pow_right₀ (by linarith) (hvpos₂ x hx)
        linarith
      have h := f_upper (x : ℤ) (v x) ((x : ℤ) ^ v x) _ hp2 hU (sum_closed x (v x))
      have hU0 : (0 : ℤ) ≤ (x : ℤ) ^ v x := by positivity
      have : (x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) + v x) ≤
          (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) :=
        mul_le_mul_of_nonneg_left (by linarith) hU0
      linarith
    have hpos : ∀ x ∈ S₂, 0 < ((x : ℤ) - 1) *
        ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
      intro x hx
      have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
      have hF := hFpos x (v x)
      exact mul_pos (by linarith) (by linarith)
    have hlt := Finset.prod_lt_prod_of_nonempty hpos hu hS₂ne
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← hQ'd, ← hFRd, ← hRd, ← htd, ← hQd] at hlt
    linarith [hlt, show Q' * FR = FR * Q' by ring, show R * (t * Q) = t * R * Q by ring]
  have h4 : ((r : ℤ) - 1 - S₂.card) * Q ≤ ((r : ℤ) - 1) * Q' := by
    have hk := key_prod S₂ (fun x => (x : ℤ) - 1) ((r : ℤ) - 1)
      (by have : (2 : ℤ) ≤ r := by exact_mod_cast (hSP r hrS).two_le
          linarith)
      (fun x hx => by have : (r : ℤ) ≤ x := by exact_mod_cast hrle x hx
                      linarith)
    simp only [sub_add_cancel] at hk
    rw [← hQd, ← hQ'd] at hk
    exact hk
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast (hSP r hrS).two_le
  obtain ⟨hN1, hNr⟩ := combine (FX * FY) FR ((τ : ℤ) + 1) ((p : ℤ) ^ A * (q : ℤ) ^ B) R t Q Q' r
    S₂.card hRpos hFXY hQpos hr2 ht1 h1 h2' h3 h4
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hpP.two_le
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hqP.two_le
  have hX1 : (1 : ℤ) ≤ (p : ℤ) ^ A := one_le_pow₀ (by linarith)
  have hY1 : (1 : ℤ) ≤ (q : ℤ) ^ B := one_le_pow₀ (by linarith)
  have hc := core_r ((p : ℤ) ^ A) ((q : ℤ) ^ B) FX FY t ((τ : ℤ) + 1) (A : ℤ) (B : ℤ)
    ((p : ℤ) - 1) ((q : ℤ) - 1) (r : ℤ) (S₂.card : ℤ) _ _ _ (by linarith) (by linarith)
    (by exact_mod_cast hA1) (by exact_mod_cast hB1) ht1 (Nat.cast_nonneg _) hX1 hY1 rfl rfl
    (by rw [hFXd]; exact sum_closed p A) (by rw [hFYd]; exact sum_closed q B)
    rfl hN1 hNr
  simp only [sub_add_cancel] at hc
  rw [← hτZ] at hc
  -- bounds on t G
  have ht0 : 0 < t := by linarith
  have hA0 : (0 : ℤ) ≤ A := Nat.cast_nonneg _
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg _
  have hτp : (τ : ℤ) = ((A : ℤ) + 1) * ((B : ℤ) + 1) * t := hτZ
  have htle : t * (((A : ℤ) + 1) * ((p : ℤ) - 1) ^ 2 + (A : ℤ) * ((p : ℤ) - 1) - 1) <
      (τ : ℤ) * (p : ℤ) ^ 2 := by
    have e : t * (((A : ℤ) + 1) * ((p : ℤ) - 1) ^ 2 + (A : ℤ) * ((p : ℤ) - 1) - 1) =
        (τ : ℤ) * (p : ℤ) ^ 2 - (((A : ℤ) + 1) * t * (p : ℤ) ^ 2 * B +
          t * (((A : ℤ) + 2) * p)) := by rw [hτp]; ring
    have j1 : 0 ≤ ((A : ℤ) + 1) * t * (p : ℤ) ^ 2 * B := by positivity
    have j2 : 0 < t * (((A : ℤ) + 2) * p) := by
      apply mul_pos ht0; apply mul_pos <;> linarith
    linarith
  have htle' : t * (((B : ℤ) + 1) * ((q : ℤ) - 1) ^ 2 + (B : ℤ) * ((q : ℤ) - 1) - 1) <
      (τ : ℤ) * (q : ℤ) ^ 2 := by
    have e : t * (((B : ℤ) + 1) * ((q : ℤ) - 1) ^ 2 + (B : ℤ) * ((q : ℤ) - 1) - 1) =
        (τ : ℤ) * (q : ℤ) ^ 2 - (((B : ℤ) + 1) * t * (q : ℤ) ^ 2 * A +
          t * (((B : ℤ) + 2) * q)) := by rw [hτp]; ring
    have j1 : 0 ≤ ((B : ℤ) + 1) * t * (q : ℤ) ^ 2 * A := by positivity
    have j2 : 0 < t * (((B : ℤ) + 2) * q) := by
      apply mul_pos ht0; apply mul_pos <;> linarith
    linarith
  have hcardZ : ((s.card : ℕ) : ℤ) = (S₂.card : ℤ) + 2 := by rw [hcard, hcard2]; push_cast; ring
  rcases hc with hc | hc | hc
  · left
    obtain ⟨W, hW⟩ : ∃ W : ℤ, W = (τ : ℤ) * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) := ⟨_, rfl⟩
    have hW1 : 1 ≤ W := by
      have k1 : (1 : ℤ) ≤ τ := by
        rw [hτp]
        have : (1 : ℤ) ≤ ((A : ℤ) + 1) * ((B : ℤ) + 1) := by nlinarith only [hA0, hB0]
        nlinarith only [this, ht1]
      have k2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
        have : (1 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith only [hp2]
        have : (1 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [hq2]
        nlinarith only [‹(1 : ℤ) ≤ (p : ℤ) ^ 2›, this]
      rw [hW]; nlinarith only [k1, k2]
    have hm0 : (0 : ℤ) ≤ S₂.card := Nat.cast_nonneg _
    have hc' : (r : ℤ) < (S₂.card : ℤ) + 1 + 2 * (S₂.card : ℤ) * W := by
      rw [hW]; linarith [hc, show 2 * (S₂.card : ℤ) * (τ : ℤ) * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) =
        2 * (S₂.card : ℤ) * ((τ : ℤ) * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2)) by ring]
    have key : (S₂.card : ℤ) + 1 + 2 * (S₂.card : ℤ) * W ≤ 3 * ((S₂.card : ℤ) + 2) * W := by
      nlinarith only [hW1, hm0]
    have : (r : ℤ) < ((3 * s.card * τ * (p ^ 2 * q ^ 2) : ℕ) : ℤ) := by
      have e : ((3 * s.card * τ * (p ^ 2 * q ^ 2) : ℕ) : ℤ) = 3 * ((S₂.card : ℤ) + 2) * W := by
        push_cast; rw [hcardZ, hW]; ring
      rw [e]; linarith
    exact_mod_cast this
  · right; left
    have : ((q ^ B : ℕ) : ℤ) < ((6 * τ * p ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    rw [← hB]; exact_mod_cast this
  · right; right
    have : ((p ^ A : ℕ) : ℤ) < ((6 * τ * q ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    rw [← hA]; exact_mod_cast this

/-- **Two-rung ladder, any `ω ≥ 3`.** The second prime `q` and third prime `r` of a fixed point
with `p > 433`, `τ ≤ 2(p - 1)` satisfy `q < 4 ω τ p²` and (`r < 3 ω τ p² q²` or `q^b < 6 τ p²`
or `p^a < 6 τ q²`). -/
theorem ladder {n : ℕ} (hn : 1 < n) (hfix : a n = n) (hmin : 433 < n.minFac)
    (hτn : n.divisors.card ≤ 2 * (n.minFac - 1)) (h3 : 3 ≤ n.primeFactors.card) :
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, n.minFac < q ∧ q < r ∧
      (∀ x ∈ n.primeFactors, n.minFac < x → q ≤ x) ∧ (∀ x ∈ n.primeFactors, q < x → r ≤ x) ∧
      q < 4 * n.primeFactors.card * n.divisors.card * n.minFac ^ 2 ∧
      (r < 3 * n.primeFactors.card * n.divisors.card * (n.minFac ^ 2 * q ^ 2) ∨
        q ^ n.factorization q < 6 * n.divisors.card * n.minFac ^ 2 ∨
        n.minFac ^ n.factorization n.minFac < 6 * n.divisors.card * q ^ 2) := by
  obtain ⟨q', hq', hq'1, hq'2⟩ := second_prime hn hfix hmin hτn (by omega)
  obtain ⟨q, hq, r, hr, h1, h2, h3', h4, h5⟩ := third_prime hn hfix h3
  exact ⟨q, hq, r, hr, h1, h2, h3', h4, lt_of_le_of_lt (h3' q' hq' hq'1) hq'2, h5⟩
theorem prod_geι {ι : Type*} [DecidableEq ι] (s : Finset ι) (B C : ι → ℤ) (hs : s.Nonempty) (hB : ∀ i ∈ s, 1 ≤ B i)
    (hC : ∀ i ∈ s, B i + 1 ≤ C i) : (∏ i ∈ s, B i) + 1 ≤ ∏ i ∈ s, C i := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hBj := hB j (Finset.mem_insert_self j s)
    have hCj := hC j (Finset.mem_insert_self j s)
    have hPB : 1 ≤ ∏ i ∈ s, B i := by
      have : ∀ i ∈ s, (1 : ℤ) ≤ B i := fun i hi => hB i (Finset.mem_insert_of_mem hi)
      exact Finset.one_le_prod this
    have hBC : ∏ i ∈ s, B i ≤ ∏ i ∈ s, C i := by
      apply Finset.prod_le_prod
      · intro i hi; have := hB i (Finset.mem_insert_of_mem hi); linarith
      · intro i hi; have := hC i (Finset.mem_insert_of_mem hi); linarith
    nlinarith only [hBj, hCj, hPB, hBC]


theorem pigeon {κ : Type*} (W : Finset κ) (w : κ → ℤ) (K : ℤ) (N : ℕ) (hK : 0 ≤ K)
    (hW : W.card ≤ N) (hs : K < ∑ x ∈ W, w x) : ∃ x ∈ W, K < (N : ℤ) * w x := by
  by_contra h
  push Not at h
  have hle : ∑ x ∈ W, (N : ℤ) * w x ≤ W.card • K := Finset.sum_le_card_nsmul _ _ _ h
  rw [← Finset.mul_sum, nsmul_eq_mul] at hle
  have hne : W.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hs; linarith
  have hc : (1 : ℤ) ≤ W.card := by exact_mod_cast hne.card_pos
  have hN : (W.card : ℤ) ≤ N := by exact_mod_cast hW
  have h1 : (W.card : ℤ) * K ≤ N * K := mul_le_mul_of_nonneg_right hN hK
  have h2 : (N : ℤ) * (∑ x ∈ W, w x) ≤ N * K := le_trans hle h1
  have hNpos : (0 : ℤ) < N := by linarith
  have := le_of_mul_le_mul_left h2 hNpos
  linarith

/-- **General step (algebraic core).** Blocks `i ∈ I` with `U_i F_i = X_i G_i + 1`; `A ⊆ I` the
blocks already controlled, `B = I \ A`. If `N = T ∏ X - c ∏ F ≥ 0` (and `N (q-1-m) < m c ∏ F`
when `N ≥ 1`), then either the next prime is bounded or some nonempty part `B \ T'` of `B` is
bounded by the blocks in `A` and the `G`'s. -/
theorem gen_core {ι : Type*} [DecidableEq ι] (I A : Finset ι) (hA : A ⊆ I)
    (X G U F : ι → ℤ) (T c N m q : ℤ)
    (hX : ∀ i ∈ I, 1 ≤ X i) (hG : ∀ i ∈ I, 1 ≤ G i) (hU : ∀ i ∈ I, 1 ≤ U i)
    (hUF : ∀ i ∈ I, U i * F i = X i * G i + 1) (hc : 1 ≤ c)
    (hN : N = T * ∏ i ∈ I, X i - c * ∏ i ∈ I, F i) (hN0 : 0 ≤ N)
    (hNq : 1 ≤ N → 1 ≤ m ∧ N * (q - 1 - m) < m * c * ∏ i ∈ I, F i)
    (hne : (I \ A).Nonempty ∨ 1 ≤ N) :
    (1 ≤ N ∧ (q - 1 - m) * ∏ i ∈ I \ A, X i < 2 * m * c * ∏ i ∈ I, (X i * G i + 1)) ∨
    ∃ SA ⊆ A, ∃ T' ⊆ I \ A, T' ≠ I \ A ∧
      ∏ i ∈ (I \ A) \ T', X i < 2 ^ (I.card + 1) * c * (∏ i ∈ SA, (X i * G i)) *
        ∏ i ∈ T', G i := by
  obtain ⟨B, hBd⟩ : ∃ B, B = I \ A := ⟨_, rfl⟩
  rw [← hBd]
  have hBI : B ⊆ I := hBd ▸ Finset.sdiff_subset
  have hsplit : ∀ g : ι → ℤ, ∏ i ∈ I, g i = (∏ i ∈ B, g i) * ∏ i ∈ A, g i := fun g => by
    rw [hBd, Finset.prod_sdiff hA]
  have hf1 : ∀ i ∈ I, 1 ≤ X i * G i := fun i hi => by
    nlinarith only [hX i hi, hG i hi]
  have hUFp : (∏ i ∈ I, U i) * ∏ i ∈ I, F i = ∏ i ∈ I, (X i * G i + 1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl hUF
  have hUpos : 0 < ∏ i ∈ I, U i := Finset.prod_pos (fun i hi => by linarith [hU i hi])
  have hXB : 0 < ∏ i ∈ B, X i := Finset.prod_pos (fun i hi => by linarith [hX i (hBI hi)])
  have hPA : 1 ≤ ∏ i ∈ A, (X i * G i + 1) :=
    Finset.one_le_prod (fun i hi => by linarith [hf1 i (hA hi)])
  have hfB : ∏ i ∈ B, (X i * G i) = (∏ i ∈ B, X i) * ∏ i ∈ B, G i := Finset.prod_mul_distrib
  -- the integer N_A
  have hid : (∏ i ∈ I, U i) * N + c * (∏ i ∈ A, (X i * G i + 1)) *
      ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) =
      (∏ i ∈ B, X i) * ((∏ i ∈ A, X i) * T * (∏ i ∈ I, U i) -
        c * (∏ i ∈ B, G i) * ∏ i ∈ A, (X i * G i + 1)) := by
    rw [hN, hsplit X]
    have e1 := hsplit (fun i => X i * G i + 1)
    linear_combination (-c) * hUFp - c * e1 - c * (∏ i ∈ A, (X i * G i + 1)) * hfB
  have hDB0 : 0 ≤ (∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i) := by
    have : ∏ i ∈ B, (X i * G i) ≤ ∏ i ∈ B, (X i * G i + 1) :=
      Finset.prod_le_prod (fun i hi => by linarith [hf1 i (hBI hi)])
        (fun i hi => by linarith)
    linarith
  have hM0 : 0 ≤ (∏ i ∈ I, U i) * N := mul_nonneg hUpos.le hN0
  have hLpos : 0 < (∏ i ∈ I, U i) * N + c * (∏ i ∈ A, (X i * G i + 1)) *
      ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) := by
    rcases hne with hB | hN1
    · rw [← hBd] at hB
      have := prod_geι B (fun i => X i * G i) (fun i => X i * G i + 1) hB
        (fun i hi => hf1 i (hBI hi)) (fun i hi => le_refl _)
      have : 1 ≤ c * (∏ i ∈ A, (X i * G i + 1)) *
          ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) := by
        have h1 : 1 ≤ c * ∏ i ∈ A, (X i * G i + 1) := by nlinarith only [hc, hPA]
        have h2 : 1 ≤ (∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i) := by linarith
        nlinarith only [h1, h2]
      linarith
    · have : 1 ≤ (∏ i ∈ I, U i) * N := by nlinarith only [hUpos, hN1]
      have : 0 ≤ c * (∏ i ∈ A, (X i * G i + 1)) *
          ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDB0
      linarith
  have hge : ∏ i ∈ B, X i ≤ (∏ i ∈ I, U i) * N + c * (∏ i ∈ A, (X i * G i + 1)) *
      ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) := by
    rw [hid] at hLpos ⊢
    have hNA : 0 < (∏ i ∈ A, X i) * T * (∏ i ∈ I, U i) -
        c * (∏ i ∈ B, G i) * ∏ i ∈ A, (X i * G i + 1) := pos_of_mul_pos_right hLpos hXB.le
    nlinarith only [hNA, hXB]
  by_cases hreg : ∏ i ∈ B, X i ≤ 2 * ((∏ i ∈ I, U i) * N)
  · left
    have hN1 : 1 ≤ N := by
      by_contra h
      have : N = 0 := by omega
      rw [this, mul_zero, mul_zero] at hreg; linarith
    obtain ⟨hm1, hNq'⟩ := hNq hN1
    refine ⟨hN1, ?_⟩
    have hRHS : 0 < 2 * m * c * ∏ i ∈ I, (X i * G i + 1) := by
      have : 1 ≤ ∏ i ∈ I, (X i * G i + 1) :=
        Finset.one_le_prod (fun i hi => by linarith [hf1 i hi])
      have h1 : 1 ≤ m * c := by nlinarith only [hm1, hc]
      nlinarith only [h1, this]
    by_cases hs : q - 1 - m ≤ 0
    · nlinarith only [hs, hXB, hRHS]
    · push Not at hs
      have k1 : (q - 1 - m) * ∏ i ∈ B, X i ≤ (q - 1 - m) * (2 * ((∏ i ∈ I, U i) * N)) :=
        mul_le_mul_of_nonneg_left hreg hs.le
      have k2 : (∏ i ∈ I, U i) * (N * (q - 1 - m)) <
          (∏ i ∈ I, U i) * (m * c * ∏ i ∈ I, F i) := mul_lt_mul_of_pos_left hNq' hUpos
      have k3 : (∏ i ∈ I, U i) * (m * c * ∏ i ∈ I, F i) =
          m * c * ∏ i ∈ I, (X i * G i + 1) := by rw [← hUFp]; ring
      have k4 : (q - 1 - m) * (2 * ((∏ i ∈ I, U i) * N)) =
          2 * ((∏ i ∈ I, U i) * (N * (q - 1 - m))) := by ring
      linarith
  · right
    push Not at hreg
    have hbig : ∏ i ∈ B, X i < ∑ x ∈ A.powerset ×ˢ (B.powerset.erase B),
        2 * c * ((∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, (X i * G i)) := by
      have eA := Finset.prod_add_one (f := fun i => X i * G i) A
      have eB := Finset.prod_add_one (f := fun i => X i * G i) B
      have eE := Finset.sum_erase_eq_sub (f := fun t => ∏ i ∈ t, (X i * G i))
        (Finset.mem_powerset_self B)
      have eP : (∑ x ∈ A.powerset ×ˢ (B.powerset.erase B),
          2 * c * ((∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, (X i * G i))) =
          2 * c * ((∑ S ∈ A.powerset, ∏ i ∈ S, (X i * G i)) *
            ∑ S ∈ B.powerset.erase B, ∏ i ∈ S, (X i * G i)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
      rw [eP, eE, ← eA, ← eB]
      linarith
    have hcard : (A.powerset ×ˢ (B.powerset.erase B)).card ≤ 2 ^ I.card := by
      rw [Finset.card_product, Finset.card_powerset]
      have h1 := Finset.card_erase_le (s := B.powerset) (a := B)
      rw [Finset.card_powerset] at h1
      have h2 : B.card + A.card = I.card := by
        rw [hBd]; exact Finset.card_sdiff_add_card_eq_card hA
      calc 2 ^ A.card * (B.powerset.erase B).card ≤ 2 ^ A.card * 2 ^ B.card :=
            Nat.mul_le_mul_left _ h1
        _ = 2 ^ I.card := by rw [← pow_add, ← h2, add_comm]
    obtain ⟨x, hx, hxlt⟩ := pigeon _ _ _ _ hXB.le hcard hbig
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_erase, Finset.mem_powerset] at hx
    obtain ⟨hSA, hTne, hTB⟩ := hx
    refine ⟨x.1, hSA, x.2, hTB, hTne, ?_⟩
    have hT : ∏ i ∈ x.2, (X i * G i) = (∏ i ∈ x.2, X i) * ∏ i ∈ x.2, G i :=
      Finset.prod_mul_distrib
    have hTpos : 0 < ∏ i ∈ x.2, X i :=
      Finset.prod_pos (fun i hi => by linarith [hX i (hBI (hTB hi))])
    have hsd : ∏ i ∈ B, X i = (∏ i ∈ B \ x.2, X i) * ∏ i ∈ x.2, X i :=
      (Finset.prod_sdiff hTB).symm
    rw [hsd, hT] at hxlt
    have : (∏ i ∈ B \ x.2, X i) * ∏ i ∈ x.2, X i <
        (2 ^ (I.card + 1) * c * (∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, G i) *
          ∏ i ∈ x.2, X i := by
      have e : ((2 ^ I.card : ℕ) : ℤ) * (2 * c * ((∏ i ∈ x.1, (X i * G i)) *
          ((∏ i ∈ x.2, X i) * ∏ i ∈ x.2, G i))) =
          (2 ^ (I.card + 1) * c * (∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, G i) *
          ∏ i ∈ x.2, X i := by push_cast; ring
      linarith
    exact lt_of_mul_lt_mul_right this hTpos.le

/-- **General step, any `n`.** For a fixed point, any set `I` of its primes and any `A ⊆ I`
(`B = I \ A`, `J` = the other primes, `c = τ(∏_J p^e)`, `X_i = i^(e_i)`,
`G_i = (e_i+1)(i-1)² + e_i(i-1) - 1`): either the least prime `q` of `J` satisfies
`(q - 1 - |J|) ∏_B X < 2 |J| c ∏_I (X G + 1)`, or some nonempty part `B \ T'` of `B` satisfies
`∏_{B \ T'} X < 2^(|I|+1) c ∏_{SA} X G ∏_{T'} G` for some `SA ⊆ A`. -/
theorem gen_step {n : ℕ} (hn : 1 < n) (hfix : a n = n) (I A : Finset ℕ)
    (hI : I ⊆ n.primeFactors) (hA : A ⊆ I)
    (hne : (I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) :
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      ((q : ℤ) - 1 - (n.primeFactors \ I).card) * ∏ i ∈ I \ A, (i : ℤ) ^ n.factorization i <
        2 * (n.primeFactors \ I).card *
          (∏ i ∈ n.primeFactors \ I, ((n.factorization i : ℤ) + 1)) *
          ∏ i ∈ I, ((i : ℤ) ^ n.factorization i *
            (((n.factorization i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 +
              (n.factorization i : ℤ) * ((i : ℤ) - 1) - 1) + 1)) ∨
    ∃ SA ⊆ A, ∃ T' ⊆ I \ A, T' ≠ I \ A ∧
      ∏ i ∈ (I \ A) \ T', (i : ℤ) ^ n.factorization i <
        2 ^ (I.card + 1) * (∏ i ∈ n.primeFactors \ I, ((n.factorization i : ℤ) + 1)) *
          (∏ i ∈ SA, ((i : ℤ) ^ n.factorization i *
            (((n.factorization i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 +
              (n.factorization i : ℤ) * ((i : ℤ) - 1) - 1))) *
          ∏ i ∈ T', (((n.factorization i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 +
              (n.factorization i : ℤ) * ((i : ℤ) - 1) - 1) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  rw [← hs] at hI hne ⊢
  rw [← hv]
  have hsP : ∀ x ∈ s, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have hsd : ∀ x ∈ s, x ∣ n := fun x hx => Nat.dvd_of_mem_primeFactors (hs ▸ hx)
  have hrep : n = ∏ x ∈ s, x ^ v x := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, hv]
  have hτc : n.divisors.card = ∏ x ∈ s, (v x + 1) := by
    rw [Nat.card_divisors hn0, hs, hv]
  have hm := moment_eq hn0
  rw [hfix] at hm
  have hGf : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod s v hsP]
    exact Finset.prod_congr rfl (fun x hx => full_prime_pow (hsP x hx))
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = n.divisors.card := ⟨_, rfl⟩
  have hidN : (∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j) = (τ + 1) * n := by
    rw [← hGf, hm, ← hτd]; ring
  have hvpos : ∀ x ∈ s, 1 ≤ v x := by
    intro x hx; rw [hv]; exact (hsP x hx).factorization_pos_of_dvd hn0 (hsd x hx)
  obtain ⟨J, hJd⟩ : ∃ J, J = s \ I := ⟨_, rfl⟩
  rw [← hJd] at hne ⊢
  have hsplit : ∀ g : ℕ → ℤ, ∏ x ∈ s, g x = (∏ x ∈ J, g x) * ∏ x ∈ I, g x := fun g => by
    rw [hJd, Finset.prod_sdiff hI]
  have hJs : ∀ x ∈ J, x ∈ s := fun x hx => (Finset.mem_sdiff.mp (hJd ▸ hx)).1
  have hSP : ∀ x ∈ J, x.Prime := fun x hx => hsP x (hJs x hx)
  have hvposJ : ∀ x ∈ J, 1 ≤ v x := fun x hx => hvpos x (hJs x hx)
  have hIP : ∀ x ∈ I, x.Prime := fun x hx => hsP x (hI hx)
  obtain ⟨FR, hFRd⟩ : ∃ F : ℤ,
      F = ∏ x ∈ J, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨FI, hFId⟩ : ∃ F : ℤ,
      F = ∏ x ∈ I, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℤ, R = ∏ x ∈ J, (x : ℤ) ^ v x := ⟨_, rfl⟩
  obtain ⟨XI, hXId⟩ : ∃ R : ℤ, R = ∏ x ∈ I, (x : ℤ) ^ v x := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℤ, t = ∏ x ∈ J, ((v x : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ J, (x : ℤ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ J, ((x : ℤ) - 1) := ⟨_, rfl⟩
  rw [← htd]
  have h1 : FI * FR = ((τ : ℤ) + 1) * XI * R := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hidN
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [hsplit] at this
    have hnZ : (n : ℤ) = R * XI := by
      conv_lhs => rw [hrep]
      push_cast; rw [hsplit, hRd, hXId]
    rw [hnZ] at this
    rw [hFId, hFRd]; linear_combination this

  have hXg : ∀ i ∈ I, (1 : ℤ) ≤ (i : ℤ) ^ v i := fun i hi =>
    one_le_pow₀ (by exact_mod_cast (hIP i hi).one_lt.le)
  have hGg : ∀ i ∈ I, (1 : ℤ) ≤ ((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1 := by
    intro i hi
    have hp2 : (2 : ℤ) ≤ i := by exact_mod_cast (hIP i hi).two_le
    have he : (1 : ℤ) ≤ v i := by exact_mod_cast hvpos i (hI hi)
    have h1' : (1 : ℤ) ≤ ((i : ℤ) - 1) ^ 2 := by nlinarith only [hp2]
    nlinarith only [h1', he, hp2]
  have hUg : ∀ i ∈ I, (1 : ℤ) ≤ ((i : ℤ) - 1) ^ 2 := by
    intro i hi
    have hp2 : (2 : ℤ) ≤ i := by exact_mod_cast (hIP i hi).two_le
    nlinarith only [hp2]
  have hUFg : ∀ i ∈ I, ((i : ℤ) - 1) ^ 2 *
      ((∑ j ∈ Finset.range (v i + 1), (j + 1) * i ^ j : ℕ) : ℤ) =
      (i : ℤ) ^ v i * (((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1) + 1 :=
    fun i _ => sum_closed i (v i)
  by_cases hJne : J.Nonempty
  · obtain ⟨q, hqd⟩ : ∃ q, q = J.min' hJne := ⟨_, rfl⟩
    have hqJ : q ∈ J := hqd ▸ J.min'_mem hJne
    have hqle : ∀ x ∈ J, q ≤ x := fun x hx => hqd ▸ J.min'_le x hx
    have hRpos : 0 < R := by
      rw [hRd]; exact Finset.prod_pos (fun x hx => by
        have : (0 : ℤ) < x := by exact_mod_cast (hSP x hx).pos
        positivity)
    have hQpos : 0 < Q := by
      rw [hQd]; exact Finset.prod_pos (fun x hx => by exact_mod_cast (hSP x hx).pos)
    have hFpos : ∀ (x e : ℕ), (1 : ℤ) ≤ ((∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
      intro x e
      have : 1 ≤ ∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j := by
        rw [Finset.sum_range_succ']; simp
      exact_mod_cast this
    have ht1 : 1 ≤ t := by
      rw [htd]; exact Finset.one_le_prod (fun x hx => by
        have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
        linarith)
    have h2' : t * R + 1 ≤ FR := by
      have hpg := prod_ge J (fun x => ((v x : ℤ) + 1) * (x : ℤ) ^ v x)
        (fun x => ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ)) hJne
        (fun x hx => by
          have : (1 : ℤ) ≤ (x : ℤ) ^ v x := one_le_pow₀ (by exact_mod_cast (hSP x hx).one_lt.le)
          have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
          nlinarith only [this, ‹(1 : ℤ) ≤ (x : ℤ) ^ v x›])
        (fun x hx => by
          have hv1 := hvposJ x hx
          obtain ⟨k, hk⟩ : ∃ k, v x = k + 1 := ⟨v x - 1, by omega⟩
          have hl := sum_lower x k
          rw [hk, show k + 1 + 1 = k + 2 from rfl]
          have hx1 : 1 ≤ x ^ k := Nat.one_le_pow _ _ (hSP x hx).pos
          have : (k + 2) * x ^ (k + 1) + 1 ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * x ^ j := by
            rw [pow_succ]
            have : 1 ≤ (k + 1) * x ^ k := by nlinarith only [hx1]
            omega
          have := (Nat.cast_le (α := ℤ)).mpr this
          push_cast at this ⊢
          linarith)
      rw [Finset.prod_mul_distrib, ← htd, ← hRd, ← hFRd] at hpg
      exact hpg
    have h3 : FR * Q' < t * R * Q := by
      have hu : ∀ x ∈ J, ((x : ℤ) - 1) * ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) <
          (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) := by
        intro x hx
        have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
        have hU : (2 : ℤ) ≤ (x : ℤ) ^ v x := by
          have : (x : ℤ) ≤ (x : ℤ) ^ v x := by
            calc (x : ℤ) = (x : ℤ) ^ 1 := (pow_one _).symm
              _ ≤ (x : ℤ) ^ v x := pow_le_pow_right₀ (by linarith) (hvposJ x hx)
          linarith
        have h := f_upper (x : ℤ) (v x) ((x : ℤ) ^ v x) _ hp2 hU (sum_closed x (v x))
        have hU0 : (0 : ℤ) ≤ (x : ℤ) ^ v x := by positivity
        have : (x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) + v x) ≤
            (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) :=
          mul_le_mul_of_nonneg_left (by linarith) hU0
        linarith
      have hpos : ∀ x ∈ J, 0 < ((x : ℤ) - 1) *
          ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
        intro x hx
        have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
        have hF := hFpos x (v x)
        exact mul_pos (by linarith) (by linarith)
      have hlt := Finset.prod_lt_prod_of_nonempty hpos hu hJne
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        ← hQ'd, ← hFRd, ← hRd, ← htd, ← hQd] at hlt
      linarith [hlt, show Q' * FR = FR * Q' by ring, show R * (t * Q) = t * R * Q by ring]
    have h4 : ((q : ℤ) - 1 - J.card) * Q ≤ ((q : ℤ) - 1) * Q' := by
      have hk := key_prod J (fun x => (x : ℤ) - 1) ((q : ℤ) - 1)
        (by have : (2 : ℤ) ≤ q := by exact_mod_cast (hSP q hqJ).two_le
            linarith)
        (fun x hx => by have : (q : ℤ) ≤ x := by exact_mod_cast hqle x hx
                        linarith)
      simp only [sub_add_cancel] at hk
      rw [← hQd, ← hQ'd] at hk
      exact hk
    have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast (hSP q hqJ).two_le
    have hFIpos : 0 < FI := by
      rw [hFId]; exact Finset.prod_pos (fun x _ => by linarith [hFpos x (v x)])
    obtain ⟨hN1, hNq⟩ := combine FI FR ((τ : ℤ) + 1) XI R t Q Q' q J.card hRpos hFIpos hQpos
      hq2 ht1 h1 h2' h3 h4
    have hm1 : (1 : ℤ) ≤ J.card := by exact_mod_cast hJne.card_pos
    have hc := gen_core I A hA (fun i => (i : ℤ) ^ v i)
      (fun i => ((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1)
      (fun i => ((i : ℤ) - 1) ^ 2)
      (fun i => ((∑ j ∈ Finset.range (v i + 1), (j + 1) * i ^ j : ℕ) : ℤ))
      ((τ : ℤ) + 1) t (((τ : ℤ) + 1) * XI - t * FI) (J.card : ℤ) (q : ℤ)
      hXg hGg hUg hUFg ht1 (by rw [hXId, hFId]) (by linarith)
      (fun _ => ⟨hm1, by simpa only [hFId] using hNq⟩) (Or.inr hN1)
    rcases hc with ⟨_, hc⟩ | hc
    · exact Or.inl ⟨q, hqJ, hqle, hc⟩
    · exact Or.inr hc
  · have hJe : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJne
    have ht1 : (1 : ℤ) ≤ t := by rw [htd, hJe, Finset.prod_empty]
    have hN0 : ((τ : ℤ) + 1) * XI - t * FI = 0 := by
      have e1 : FR = 1 := by rw [hFRd, hJe, Finset.prod_empty]
      have e2 : R = 1 := by rw [hRd, hJe, Finset.prod_empty]
      have e3 : t = 1 := by rw [htd, hJe, Finset.prod_empty]
      rw [e1, e2] at h1; rw [e3]; linarith
    have hBne : (I \ A).Nonempty := by
      rcases hne with h | h
      · exact h
      · exact absurd h hJne
    have hc := gen_core I A hA (fun i => (i : ℤ) ^ v i)
      (fun i => ((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1)
      (fun i => ((i : ℤ) - 1) ^ 2)
      (fun i => ((∑ j ∈ Finset.range (v i + 1), (j + 1) * i ^ j : ℕ) : ℤ))
      ((τ : ℤ) + 1) t (((τ : ℤ) + 1) * XI - t * FI) (J.card : ℤ) 0
      hXg hGg hUg hUFg ht1 (by rw [hXId, hFId]) (le_of_eq hN0.symm)
      (fun h => absurd h (by rw [hN0]; norm_num)) (Or.inl hBne)
    rcases hc with ⟨h, _⟩ | hc
    · rw [hN0] at h; norm_num at h
    · exact Or.inr hc

theorem prod_sub_le (s t : Finset ℕ) (f : ℕ → ℤ) (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have ha : 1 ≤ ∏ i ∈ t \ s, f i := Finset.one_le_prod (fun i hi => h1 i (Finset.sdiff_subset hi))
  have hb : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => by linarith [h1 i (hst hi)])
  nlinarith only [ha, hb]

/-- **General step, plain form.** For a fixed point, any set `I` of its primes and any `A ⊆ I`
(`J` = the other primes): either the least prime `q` of `J` has
`q < |J| + 1 + 2 |J| τ(n) ∏_I i² ∏_A i^(e_i)`, or some nonempty part `(I \ A) \ T` of `I \ A`
has `∏ i^(e_i) < 2^(|I|+1) τ(n) ∏_A i^(e_i) ∏_{A ∪ T} i²`. -/
theorem gen_nat {n : ℕ} (hn : 1 < n) (hfix : a n = n) (I A : Finset ℕ)
    (hI : I ⊆ n.primeFactors) (hA : A ⊆ I)
    (hne : (I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) :
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      q < (n.primeFactors \ I).card + 1 + 2 * (n.primeFactors \ I).card * n.divisors.card *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i) ∨
    ∃ T ⊆ I \ A, T ≠ I \ A ∧ ∏ i ∈ (I \ A) \ T, i ^ n.factorization i <
      2 ^ (I.card + 1) * n.divisors.card * (∏ i ∈ A, i ^ n.factorization i) *
        ∏ i ∈ A ∪ T, i ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hg := gen_step hn hfix I A hI hA hne
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  rw [← hs, ← hv] at hg ⊢
  rw [← hs] at hI
  have hτc : n.divisors.card = ∏ x ∈ s, (v x + 1) := by rw [Nat.card_divisors hn0, hs, hv]
  rw [hτc]
  have hIP : ∀ x ∈ I, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hI hx)
  have hτZ : ((∏ x ∈ s, (v x + 1) : ℕ) : ℤ) =
      (∏ x ∈ s \ I, ((v x : ℤ) + 1)) * ∏ x ∈ I, ((v x : ℤ) + 1) := by
    push_cast; rw [Finset.prod_sdiff hI]
  have hc1 : (1 : ℤ) ≤ ∏ x ∈ s \ I, ((v x : ℤ) + 1) :=
    Finset.one_le_prod (fun x _ => by have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _; linarith)
  have he1 : ∀ x ∈ I, (1 : ℤ) ≤ (v x : ℤ) + 1 := fun x _ => by
    have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _; linarith
  have hX1 : ∀ x ∈ I, (1 : ℤ) ≤ (x : ℤ) ^ v x := fun x hx =>
    one_le_pow₀ (by exact_mod_cast (hIP x hx).one_lt.le)
  have hsq1 : ∀ x ∈ I, (1 : ℤ) ≤ (x : ℤ) ^ 2 := fun x hx => by
    have : (2 : ℤ) ≤ x := by exact_mod_cast (hIP x hx).two_le
    nlinarith only [this]
  -- per-prime bounds
  have hGe : ∀ x ∈ I, ((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1 =
      ((v x : ℤ) + 1) * (x : ℤ) ^ 2 - ((v x : ℤ) + 2) * x := fun x _ => by ring
  have hGle : ∀ x ∈ I, ((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1 ≤
      ((v x : ℤ) + 1) * (x : ℤ) ^ 2 := fun x hx => by
    rw [hGe x hx]
    have : (0 : ℤ) ≤ ((v x : ℤ) + 2) * x := by positivity
    linarith
  have hG0 : ∀ x ∈ I, 0 ≤ ((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1 :=
    fun x hx => by
    have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hIP x hx).two_le
    have h0 : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
    have h1' : (1 : ℤ) ≤ ((x : ℤ) - 1) ^ 2 := by nlinarith only [hp2]
    nlinarith only [h1', h0, hp2]
  have hXGle : ∀ x ∈ I, (x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
      (v x : ℤ) * ((x : ℤ) - 1) - 1) + 1 ≤ ((v x : ℤ) + 1) * (x : ℤ) ^ 2 * (x : ℤ) ^ v x :=
    fun x hx => by
    rw [hGe x hx]
    have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hIP x hx).two_le
    have h0 : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
    have hX := hX1 x hx
    have : (1 : ℤ) ≤ ((v x : ℤ) + 2) * x * (x : ℤ) ^ v x := by
      have : (2 : ℤ) ≤ ((v x : ℤ) + 2) * x := by nlinarith only [hp2, h0]
      nlinarith only [this, hX]
    nlinarith only [this]
  rcases hg with ⟨q, hqJ, hqle, hq⟩ | ⟨SA, hSA, T, hT, hTne, hlt⟩
  · left
    refine ⟨q, hqJ, hqle, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ((s \ I).card : ℤ) := ⟨_, rfl⟩
    obtain ⟨c, hcd⟩ : ∃ c : ℤ, c = ∏ x ∈ s \ I, ((v x : ℤ) + 1) := ⟨_, rfl⟩
    rw [← hm, ← hcd] at hq
    rw [← hcd] at hτZ hc1
    have hm0 : (0 : ℤ) ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    have hP : ∏ x ∈ I, ((x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
        (v x : ℤ) * ((x : ℤ) - 1) - 1) + 1) ≤
        (∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ I, (x : ℤ) ^ 2) *
          ((∏ x ∈ I \ A, (x : ℤ) ^ v x) * ∏ x ∈ A, (x : ℤ) ^ v x) := by
      rw [Finset.prod_sdiff hA, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro x hx; have := hX1 x hx; have := hG0 x hx; positivity
      · exact hXGle
    have hBpos : 0 < ∏ x ∈ I \ A, (x : ℤ) ^ v x :=
      Finset.prod_pos (fun x hx => by linarith [hX1 x (Finset.sdiff_subset hx)])
    have hk : ((q : ℤ) - 1 - m) * ∏ x ∈ I \ A, (x : ℤ) ^ v x <
        (2 * m * ((c * ∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ I, (x : ℤ) ^ 2) *
          ∏ x ∈ A, (x : ℤ) ^ v x)) * ∏ x ∈ I \ A, (x : ℤ) ^ v x := by
      have h2m : 0 ≤ 2 * m * c := by positivity
      have := mul_le_mul_of_nonneg_left hP h2m
      calc ((q : ℤ) - 1 - m) * ∏ x ∈ I \ A, (x : ℤ) ^ v x < _ := hq
        _ ≤ _ := this
        _ = _ := by ring
    have hk2 := lt_of_mul_lt_mul_right hk hBpos.le
    have hτZ' : ∏ x ∈ s, ((v x : ℤ) + 1) = c * ∏ x ∈ I, ((v x : ℤ) + 1) := by
      push_cast at hτZ; exact hτZ
    have e : 2 * m * ((c * ∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ I, (x : ℤ) ^ 2) *
        ∏ x ∈ A, (x : ℤ) ^ v x) = 2 * m * (c * ∏ x ∈ I, ((v x : ℤ) + 1)) *
        (∏ x ∈ I, (x : ℤ) ^ 2) * ∏ x ∈ A, (x : ℤ) ^ v x := by ring
    have : (q : ℤ) < (((s \ I).card + 1 + 2 * (s \ I).card * (∏ x ∈ s, (v x + 1)) *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ v i : ℕ) : ℤ) := by
      push_cast; rw [← hm, hτZ']; linarith [hk2, e]
    exact_mod_cast this
  · right
    refine ⟨T, hT, hTne, ?_⟩
    obtain ⟨c, hcd⟩ : ∃ c : ℤ, c = ∏ x ∈ s \ I, ((v x : ℤ) + 1) := ⟨_, rfl⟩
    rw [← hcd] at hlt hτZ hc1
    have hτZ' : ∏ x ∈ s, ((v x : ℤ) + 1) = c * ∏ x ∈ I, ((v x : ℤ) + 1) := by
      push_cast at hτZ; exact hτZ
    have hTI : T ⊆ I := hT.trans Finset.sdiff_subset
    have hdis : Disjoint SA T :=
      Finset.disjoint_of_subset_left hSA (Finset.disjoint_of_subset_right hT Finset.disjoint_sdiff)
    have hUI : SA ∪ T ⊆ I := Finset.union_subset (hSA.trans hA) hTI
    have hUA : SA ∪ T ⊆ A ∪ T := Finset.union_subset_union hSA (subset_refl T)
    have hATI : A ∪ T ⊆ I := Finset.union_subset hA hTI
    have b1 : ∏ x ∈ SA, ((x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
        (v x : ℤ) * ((x : ℤ) - 1) - 1)) ≤
        (∏ x ∈ SA, ((v x : ℤ) + 1)) * (∏ x ∈ SA, (x : ℤ) ^ 2) * ∏ x ∈ SA, (x : ℤ) ^ v x := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro x hx
        have := hX1 x (hA (hSA hx)); have := hG0 x (hA (hSA hx)); positivity
      · intro x hx; have := hXGle x (hA (hSA hx)); linarith
    have b2 : ∏ x ∈ T, (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1) ≤
        (∏ x ∈ T, ((v x : ℤ) + 1)) * ∏ x ∈ T, (x : ℤ) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun x hx => hG0 x (hTI hx)) (fun x hx => hGle x (hTI hx))
    have hGT0 : 0 ≤ ∏ x ∈ T, (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
        (v x : ℤ) * ((x : ℤ) - 1) - 1) := Finset.prod_nonneg (fun x hx => hG0 x (hTI hx))
    have hK : (0 : ℤ) < 2 ^ (I.card + 1) := by positivity
    have hc0 : (0 : ℤ) ≤ c := by linarith
    have p1 : 0 ≤ ∏ x ∈ SA, ((v x : ℤ) + 1) := Finset.prod_nonneg (fun x hx => by linarith [he1 x (hA (hSA hx))])
    have p2 : 0 ≤ ∏ x ∈ SA, (x : ℤ) ^ 2 := Finset.prod_nonneg (fun x _ => by positivity)
    have p3 : 0 ≤ ∏ x ∈ SA, (x : ℤ) ^ v x := Finset.prod_nonneg (fun x _ => by positivity)
    have p4 : 0 ≤ ∏ x ∈ T, ((v x : ℤ) + 1) := Finset.prod_nonneg (fun x hx => by linarith [he1 x (hTI hx)])
    have p5 : 0 ≤ ∏ x ∈ T, (x : ℤ) ^ 2 := Finset.prod_nonneg (fun x _ => by positivity)
    have p6 : 0 ≤ ∏ x ∈ SA ∪ T, (x : ℤ) ^ 2 := Finset.prod_nonneg (fun x _ => by positivity)
    have p7 : 0 ≤ ∏ x ∈ SA ∪ T, ((v x : ℤ) + 1) := Finset.prod_nonneg (fun x hx => by linarith [he1 x (hUI hx)])
    have b3 : c * ∏ x ∈ SA ∪ T, ((v x : ℤ) + 1) ≤ c * ∏ x ∈ I, ((v x : ℤ) + 1) :=
      mul_le_mul_of_nonneg_left (prod_sub_le _ _ _ hUI he1) hc0
    have b4 : ∏ x ∈ SA, (x : ℤ) ^ v x ≤ ∏ x ∈ A, (x : ℤ) ^ v x :=
      prod_sub_le _ _ _ hSA (fun x hx => hX1 x (hA hx))
    have b5 : ∏ x ∈ SA ∪ T, (x : ℤ) ^ 2 ≤ ∏ x ∈ A ∪ T, (x : ℤ) ^ 2 :=
      prod_sub_le _ _ _ hUA (fun x hx => hsq1 x (hATI hx))
    have fin : ∏ x ∈ (I \ A) \ T, (x : ℤ) ^ v x <
        2 ^ (I.card + 1) * (c * ∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ A, (x : ℤ) ^ v x) *
          ∏ x ∈ A ∪ T, (x : ℤ) ^ 2 := by
      calc ∏ x ∈ (I \ A) \ T, (x : ℤ) ^ v x < _ := hlt
        _ ≤ 2 ^ (I.card + 1) * c * ((∏ x ∈ SA, ((v x : ℤ) + 1)) * (∏ x ∈ SA, (x : ℤ) ^ 2) *
              ∏ x ∈ SA, (x : ℤ) ^ v x) * ((∏ x ∈ T, ((v x : ℤ) + 1)) * ∏ x ∈ T, (x : ℤ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left b1 (by positivity)) b2 hGT0 (by positivity)
        _ = 2 ^ (I.card + 1) * (c * ∏ x ∈ SA ∪ T, ((v x : ℤ) + 1)) *
              (∏ x ∈ SA ∪ T, (x : ℤ) ^ 2) * ∏ x ∈ SA, (x : ℤ) ^ v x := by
            rw [Finset.prod_union hdis, Finset.prod_union hdis]; ring
        _ ≤ 2 ^ (I.card + 1) * (c * ∏ x ∈ I, ((v x : ℤ) + 1)) *
              (∏ x ∈ A ∪ T, (x : ℤ) ^ 2) * ∏ x ∈ A, (x : ℤ) ^ v x := by
            apply mul_le_mul _ b4 p3 (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left b3 hK.le) b5 p6 (by positivity)
        _ = _ := by ring
    have : ((∏ i ∈ (I \ A) \ T, i ^ v i : ℕ) : ℤ) < ((2 ^ (I.card + 1) * (∏ x ∈ s, (v x + 1)) *
        (∏ i ∈ A, i ^ v i) * ∏ i ∈ A ∪ T, i ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hτZ']; exact fin
    exact_mod_cast this

/-- The leaf's hypotheses, `ω(n) = 4`, and the two-rung ladder bounds on the second and third
primes, and the general step for every `I`, `A`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
    padicValNat 2 (n.divisors.card + 1) →
  3 ≤ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card → (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 2 = 1 →
  (∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, n.minFac < q ∧ q < r ∧
    (∀ x ∈ n.primeFactors, n.minFac < x → q ≤ x) ∧ (∀ x ∈ n.primeFactors, q < x → r ≤ x) ∧
    q < 4 * n.primeFactors.card * n.divisors.card * n.minFac ^ 2 ∧
    (r < 3 * n.primeFactors.card * n.divisors.card * (n.minFac ^ 2 * q ^ 2) ∨
      q ^ n.factorization q < 6 * n.divisors.card * n.minFac ^ 2 ∨
      n.minFac ^ n.factorization n.minFac < 6 * n.divisors.card * q ^ 2)) →
  (∀ I A : Finset ℕ, I ⊆ n.primeFactors → A ⊆ I →
    ((I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) →
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      q < (n.primeFactors \ I).card + 1 + 2 * (n.primeFactors \ I).card * n.divisors.card *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i) ∨
    ∃ T ⊆ I \ A, T ≠ I \ A ∧ ∏ i ∈ (I \ A) \ T, i ^ n.factorization i <
      2 ^ (I.card + 1) * n.divisors.card * (∏ i ∈ A, i ^ n.factorization i) *
        ∏ i ∈ A ∪ T, i ^ 2) →
  n.primeFactors.card = 4 →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- The leaf's hypotheses, `ω(n) ≥ 5`, and the two-rung ladder bounds on the second and third
primes, and the general step for every `I`, `A`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
    padicValNat 2 (n.divisors.card + 1) →
  3 ≤ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card → (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 2 = 1 →
  (∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, n.minFac < q ∧ q < r ∧
    (∀ x ∈ n.primeFactors, n.minFac < x → q ≤ x) ∧ (∀ x ∈ n.primeFactors, q < x → r ≤ x) ∧
    q < 4 * n.primeFactors.card * n.divisors.card * n.minFac ^ 2 ∧
    (r < 3 * n.primeFactors.card * n.divisors.card * (n.minFac ^ 2 * q ^ 2) ∨
      q ^ n.factorization q < 6 * n.divisors.card * n.minFac ^ 2 ∨
      n.minFac ^ n.factorization n.minFac < 6 * n.divisors.card * q ^ 2)) →
  (∀ I A : Finset ℕ, I ⊆ n.primeFactors → A ⊆ I →
    ((I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) →
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      q < (n.primeFactors \ I).card + 1 + 2 * (n.primeFactors \ I).card * n.divisors.card *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i) ∨
    ∃ T ⊆ I \ A, T ≠ I \ A ∧ ∏ i ∈ (I \ A) \ T, i ^ n.factorization i <
      2 ^ (I.card + 1) * n.divisors.card * (∏ i ∈ A, i ^ n.factorization i) *
        ∏ i ∈ A ∪ T, i ^ 2) →
  5 ≤ n.primeFactors.card →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmin hd hle h4 x6 x7 x8 x9 x10 x11 x12 x13
  by_cases hfix : a n = n
  · have hq := ladder hn hfix hmin hd (by omega)
    have hg := fun I A hI hA hne => gen_nat hn hfix I A hI hA hne
    by_cases h44 : n.primeFactors.card = 4
    · exact h1 n hn hmin hd hle h4 x6 x7 x8 x9 x10 x11 x12 x13 hq hg h44
    · exact h2 n hn hmin hd hle h4 x6 x7 x8 x9 x10 x11 x12 x13 hq hg (by omega)
  · exact Or.inl hfix

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
