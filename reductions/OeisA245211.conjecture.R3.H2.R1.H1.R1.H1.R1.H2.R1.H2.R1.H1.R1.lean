import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1 (`ω(n) = 3`, least prime `p > 433`,
`τ(n) ≤ 2(p - 1)`, `n ≤ p^(τ(n)-1)`, `p ≤ τ(n)`, `e τ(n) < (e+1) s` for every `s^e ∥ n`,
`τ(n)` odd, every exponent even, exactly one `≡ 2 (mod 4)`). Proves the middle-prime bound and an exponent bound
(every exponent `≤ 160`), and splits on the size of the largest prime.

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`. Let
`n = X Y Z`, `X = p^A`, `Y = q^B`, `Z = r^C`, `p = n.minFac < q < r`, `T = τ + 1`, `u = p - 1`,
`v = q - 1`, and `G_s = (e+1)(s-1)^2 + e(s-1) - 1`, so that `(s-1)^2 F(s^e) = s^e G_s + 1`.

* **Middle prime.** `F(Y) F(Z) < (B+1)(C+1) Y Z · q r / ((q-1)(r-1))` and the integer
  `D = (A+1) u^2 (T X - (B+1)(C+1) F(X)) = (A+1) X K - τ`, `K = u^2 - A(B+1)(C+1)u + (B+1)(C+1)`,
  is positive (so `K ≥ 1`). Hence `D q < 2 (A+1) T X u^2`, and `D ≥ (2/3)(A+1) X` (`A ≥ 2`) or
  `D ≥ 2u^2` (`A = 1`, using `τ ≤ 2u`): **`q < 3 T (p-1)^2`**, polynomial in `p` and `τ`.
* **Regime split.** `L = T u^2 v^2 - (C+1) G_p G_q` and
  `M = X Y L - (C+1)(X G_p + Y G_q + 1) = u^2 v^2 F(X) F(Y) F(r^(C-1)) / Z > 0`, so `L ≥ 1`, and
  `(r-1) M < C u^2 v^2 F(X) F(Y)`. If `2M ≥ XY`: **`r ≤ 2C(A+1)(B+1)(p-1)p(q-1)q`** (H1: all three
  primes are polynomial in `p` and `τ`). Otherwise **`XY < 2(C+1)(X G_p + Y G_q + 1)`** (H2: then
  `Y < 6(C+1)G_p` or `X < 6(C+1)G_q`, a prime power polynomial in `p` and `τ`).
* **Exponent bound.** Put `Δ = T u^2 v^2 w^2 - G_p G_q G_r` (`w = r - 1`). Then
  `XYZ Δ = YZ G_q G_r + XZ G_p G_r + XY G_p G_q + X G_p + Y G_q + Z G_r + 1 > 0`, so `Δ ≥ 1`, and
  the integers `X_i Δ - G_j G_k` (`{i, j, k} = {X, Y, Z}`) are `≥ 1` too. Every `G_s ≤ p s^2` and
  `F(s^e) ≤ p^2 s^e`. In the first regime all three primes are `≤ p^12`, so every `G ≤ p^25`; the
  first identity puts one block below `7 p^50` and the second then bounds the other two, all
  `≤ p^160`. In the second regime one of `X, Y` (call it `W`) is `≤ p^11`; `W Δ - G_j G_k ≥ 1`
  bounds `Z` or the other small block `U` by a polynomial in `p` times `G_r`. In the last case
  `J = F(W) F(U) / Z` is an integer `≤ T W F(W)`, and reducing `T W U = (C+1) F(W) F(U) + J F(r^(C-1))`
  mod `U` gives `U ∣ (C+1) F(W) + J (s-1)^2 F(r^(C-1))`; with `Z ∣ F(W) F(U)` this bounds `r` (or
  `Z` outright) by a power of `p`. So every block `s^e` is `≤ p^160` with `s ≥ p`: **every exponent
  is `≤ 160`** in both children, `τ(n) ≤ 161^3`, and with the leaf's bound on `p` in terms of `τ(n)`
  each child is a finite (very large) search.

Every `n` with `q ≥ 3T(p-1)^2`, with `r` above the H1 bound and
`XY ≥ 2(C+1)(XG_p + YG_q + 1)`, or with some exponent `> 160` is removed.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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

/-- `ω(n) = 3`: the primes are `n.minFac < q < r`. -/
theorem three_primes {n : ℕ} (hn : 1 < n) (h3 : n.primeFactors.card = 3) :
    ∃ q r, n.minFac < q ∧ q < r ∧ n.primeFactors = {n.minFac, q, r} := by
  have hn0 : n ≠ 0 := by omega
  have hpm : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩
  have hc2 : (n.primeFactors.erase n.minFac).card = 2 := by
    rw [Finset.card_erase_of_mem hpm, h3]
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 hc2
  have hx : x ∈ n.primeFactors.erase n.minFac := by rw [hs]; simp
  have hy : y ∈ n.primeFactors.erase n.minFac := by rw [hs]; simp
  have hlt : ∀ z ∈ n.primeFactors.erase n.minFac, n.minFac < z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_erase.1 hz
    have := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hz2).two_le
      (Nat.dvd_of_mem_primeFactors hz2)
    omega
  have hins : n.primeFactors = insert n.minFac (n.primeFactors.erase n.minFac) :=
    (Finset.insert_erase hpm).symm
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, hlt x hx, h, by rw [hins, hs]⟩
  · refine ⟨y, x, hlt y hy, h, ?_⟩
    rw [hins, hs, Finset.pair_comm]

/-- A fixed point with `n.primeFactors = {p, q, r}`: `n = p^A q^B r^C`, `τ = (A+1)(B+1)(C+1)` and
`F(n) = S(p,A) S(q,B) S(r,C) = (τ+1) n`, with `S(s,e) = ∑_{j ≤ e} (j+1) s^j`. -/
theorem decomp3 {n p q r : ℕ} (hn : 1 < n) (hfix : a n = n)
    (hpf : n.primeFactors = {p, q, r}) (hpq : p < q) (hqr : q < r) :
    n = p ^ n.factorization p * q ^ n.factorization q * r ^ n.factorization r ∧
    n.divisors.card = (n.factorization p + 1) * (n.factorization q + 1) * (n.factorization r + 1) ∧
    (∑ j ∈ range (n.factorization p + 1), (j + 1) * p ^ j) *
      (∑ j ∈ range (n.factorization q + 1), (j + 1) * q ^ j) *
      (∑ j ∈ range (n.factorization r + 1), (j + 1) * r ^ j) = n * (n.divisors.card + 1) ∧
    1 ≤ n.factorization p ∧ 1 ≤ n.factorization q ∧ 1 ≤ n.factorization r ∧
    p.Prime ∧ q.Prime ∧ r.Prime := by
  have hn0 : n ≠ 0 := by omega
  have hpm : p ∈ n.primeFactors := by rw [hpf]; simp
  have hqm : q ∈ n.primeFactors := by rw [hpf]; simp
  have hrm : r ∈ n.primeFactors := by rw [hpf]; simp
  have pp := Nat.prime_of_mem_primeFactors hpm
  have qp := Nat.prime_of_mem_primeFactors hqm
  have rp := Nat.prime_of_mem_primeFactors hrm
  have hnp : p ∉ ({q, r} : Finset ℕ) := by simp; omega
  have hnq : q ∉ ({r} : Finset ℕ) := by simp; omega
  have e1 : ∀ s ∈ n.primeFactors, 1 ≤ n.factorization s := fun s hs =>
    ((Nat.prime_of_mem_primeFactors hs).dvd_iff_one_le_factorization hn0).1
      (Nat.dvd_of_mem_primeFactors hs)
  have hprod : n = ∏ x ∈ n.primeFactors, x ^ n.factorization x := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
  have hprod3 : n = p ^ n.factorization p * q ^ n.factorization q * r ^ n.factorization r := by
    conv_lhs => rw [hprod]
    rw [hpf, prod_insert hnp, prod_insert hnq, prod_singleton, mul_assoc]
  have hτ : n.divisors.card =
      (n.factorization p + 1) * (n.factorization q + 1) * (n.factorization r + 1) := by
    rw [Nat.card_divisors hn0, hpf, prod_insert hnp, prod_insert hnq, prod_singleton, mul_assoc]
  have hF : (∑ d ∈ n.divisors, d * d.divisors.card) = n * (n.divisors.card + 1) := by
    rw [moment_eq hn0, hfix]; ring
  have hcop1 : (p ^ n.factorization p * q ^ n.factorization q).Coprime (r ^ n.factorization r) := by
    apply Nat.Coprime.mul_left
    · exact Nat.coprime_pow_primes _ _ pp rp (by omega)
    · exact Nat.coprime_pow_primes _ _ qp rp (by omega)
  have hcop2 : (p ^ n.factorization p).Coprime (q ^ n.factorization q) :=
    Nat.coprime_pow_primes _ _ pp qp (by omega)
  refine ⟨hprod3, hτ, ?_, e1 p hpm, e1 q hqm, e1 r hrm, pp, qp, rp⟩
  rw [← hF]
  conv_rhs => rw [hprod3]
  rw [full_mul hcop1, full_mul hcop2, full_prime_pow pp, full_prime_pow qp, full_prime_pow rp]

/-- `(s-1)^2 S(s,e) = s^e ((e+1) s (s-1) - s) + 1` over `ℤ`. -/
theorem S_closed (s : ℤ) (e : ℕ) :
    (s - 1) ^ 2 * ((∑ j ∈ range (e + 1), ((j : ℤ) + 1) * s ^ j)) =
      s ^ e * (((e : ℤ) + 1) * s * (s - 1) - s) + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem S_upper (s : ℤ) (hs : 2 ≤ s) (e : ℕ) :
    (s - 1) * (∑ j ∈ range (e + 1), ((j : ℤ) + 1) * s ^ j) < ((e : ℤ) + 1) * s ^ (e + 1) := by
  have h := S_closed s e
  have h1 : 1 < s ^ (e + 1) := one_lt_pow₀ (by omega) (by omega)
  have hs1 : 0 < s - 1 := by omega
  have key : (s - 1) * ((s - 1) * (∑ j ∈ range (e + 1), ((j : ℤ) + 1) * s ^ j)) <
      (s - 1) * (((e : ℤ) + 1) * s ^ (e + 1)) := by
    have e1 : (s - 1) * ((s - 1) * (∑ j ∈ range (e + 1), ((j : ℤ) + 1) * s ^ j)) =
      s ^ e * (((e : ℤ) + 1) * s * (s - 1) - s) + 1 := by rw [← h]; ring
    have e2 : (s - 1) * (((e : ℤ) + 1) * s ^ (e + 1)) =
      s ^ e * (((e : ℤ) + 1) * s * (s - 1) - s) + 1 + (s ^ (e + 1) - 1) := by rw [pow_succ]; ring
    rw [e1, e2]; linarith
  exact lt_of_mul_lt_mul_left key hs1.le

/-- The facts about `S(s,e)` used below, for `e ≥ 1`, cast to `ℤ`. -/
theorem S_facts (s e : ℕ) (hs : 2 ≤ s) (he : 1 ≤ e) :
    ((s : ℤ) - 1) ^ 2 * (↑(∑ j ∈ range (e + 1), (j + 1) * s ^ j) : ℤ) =
      (s : ℤ) ^ e * (((e : ℤ) + 1) * ((s : ℤ) - 1) ^ 2 + e * ((s : ℤ) - 1) - 1) + 1 ∧
    ((s : ℤ) - 1) * (↑(∑ j ∈ range (e + 1), (j + 1) * s ^ j) : ℤ) <
      ((e : ℤ) + 1) * (s : ℤ) ^ e * s ∧
    ((e : ℤ) + 1) * (s : ℤ) ^ e < (↑(∑ j ∈ range (e + 1), (j + 1) * s ^ j) : ℤ) ∧
    (↑(∑ j ∈ range (e + 1), (j + 1) * s ^ j) : ℤ) =
      ((e : ℤ) + 1) * (s : ℤ) ^ e + ∑ j ∈ range e, ((j : ℤ) + 1) * (s : ℤ) ^ j ∧
    0 < ∑ j ∈ range e, ((j : ℤ) + 1) * (s : ℤ) ^ j ∧
    ((s : ℤ) - 1) * ∑ j ∈ range e, ((j : ℤ) + 1) * (s : ℤ) ^ j < (e : ℤ) * (s : ℤ) ^ e := by
  have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
  push_cast
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hsplit : (∑ j ∈ range (k + 1 + 1), ((j : ℤ) + 1) * (s : ℤ) ^ j) =
      (((k + 1 : ℕ) : ℤ) + 1) * (s : ℤ) ^ (k + 1) +
        ∑ j ∈ range (k + 1), ((j : ℤ) + 1) * (s : ℤ) ^ j := by
    rw [sum_range_succ]; push_cast; ring
  have hpos : 0 < ∑ j ∈ range (k + 1), ((j : ℤ) + 1) * (s : ℤ) ^ j :=
    sum_pos (fun j _ => by positivity) ⟨0, by simp⟩
  have hup := S_upper (s : ℤ) hs' k
  have hup2 := S_upper (s : ℤ) hs' (k + 1)
  have hcl := S_closed (s : ℤ) (k + 1)
  push_cast at hsplit hup hup2 hcl ⊢
  refine ⟨?_, ?_, ?_, hsplit, hpos, ?_⟩
  · rw [hcl]; ring
  · rw [pow_succ] at hup2; linarith
  · rw [hsplit]; linarith
  · linarith

/-- Middle prime (integer core). With `F(X) F(Y) F(Z) = T X Y Z`, `T = τ + 1`, `p < q < r`:
`q < 3 T (p-1)^2`. -/
theorem mid_core (p q r a b c X Y Z FX FY FZ t T u : ℤ)
    (ht : t = (b + 1) * (c + 1)) (hT : T = (a + 1) * t + 1) (hu : u = p - 1)
    (hp : 434 ≤ p) (hpq : p < q) (hqr : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hX0 : 0 < X) (hY0 : 0 < Y) (hZ0 : 0 < Z)
    (hXe : u ^ 2 * FX = X * ((a + 1) * u ^ 2 + a * u - 1) + 1)
    (hYl : (b + 1) * Y < FY) (hZl : (c + 1) * Z < FZ)
    (hYu : (q - 1) * FY < (b + 1) * Y * q) (hZu : (r - 1) * FZ < (c + 1) * Z * r)
    (hfix : FX * FY * FZ = T * X * Y * Z)
    (hτ : (a + 1) * t ≤ 2 * u)
    (hXa : a = 1 ∧ X = p ∨ 2 ≤ a ∧ p ^ 2 ≤ X) :
    q < 3 * T * u ^ 2 := by
  have ht1 : 4 ≤ t := by rw [ht]; nlinarith
  have hu1 : 433 ≤ u := by omega
  have hq1 : 0 < q - 1 := by omega
  have hr1 : 0 < r - 1 := by omega
  have hG : 0 ≤ (a + 1) * u ^ 2 + a * u - 1 := by nlinarith
  have hFX0 : 0 < FX := by
    have h : 0 < u ^ 2 * FX := by rw [hXe]; positivity
    exact pos_of_mul_pos_right h (by positivity)
  have hFY0 : 0 < FY := by nlinarith
  have hFZ0 : 0 < FZ := by nlinarith
  have hlow : t * FX < T * X := by
    have h0 : (b + 1) * Y * ((c + 1) * Z) < FY * FZ :=
      mul_lt_mul'' hYl hZl (by positivity) (by positivity)
    have h1 : FX * ((b + 1) * Y * ((c + 1) * Z)) < FX * (FY * FZ) :=
      mul_lt_mul_of_pos_left h0 hFX0
    have h2 : (t * FX) * (Y * Z) < (T * X) * (Y * Z) := by
      have e1 : (t * FX) * (Y * Z) = FX * ((b + 1) * Y * ((c + 1) * Z)) := by rw [ht]; ring
      have e2 : (T * X) * (Y * Z) = FX * (FY * FZ) := by linear_combination (-1 : ℤ) * hfix
      rw [e1, e2]; exact h1
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  have hup : T * X * ((q - 1) * (r - 1)) < t * FX * (q * r) := by
    have h1 : ((q - 1) * FY) * ((r - 1) * FZ) < ((b + 1) * Y * q) * ((c + 1) * Z * r) :=
      mul_lt_mul'' hYu hZu (by positivity) (by positivity)
    have h2 : (T * X * ((q - 1) * (r - 1))) * (Y * Z) < (t * FX * (q * r)) * (Y * Z) := by
      have e1 : (T * X * ((q - 1) * (r - 1))) * (Y * Z) =
          FX * (((q - 1) * FY) * ((r - 1) * FZ)) := by
        linear_combination (-(q - 1) * (r - 1)) * hfix
      have e2 : (t * FX * (q * r)) * (Y * Z) = FX * (((b + 1) * Y * q) * ((c + 1) * Z * r)) := by
        rw [ht]; ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_left h1 hFX0
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  obtain ⟨D, hD⟩ : ∃ D, D = (a + 1) * u ^ 2 * (T * X - t * FX) := ⟨_, rfl⟩
  have hDK : D = (a + 1) * X * (u ^ 2 - a * t * u + t) - (a + 1) * t := by
    have : D = (a + 1) * T * X * u ^ 2 - (a + 1) * t * (u ^ 2 * FX) := by rw [hD]; ring
    rw [this, hXe, hT]; ring
  have hD0 : 0 < D := by rw [hD]; apply mul_pos (by positivity); linarith
  have hT0 : 0 < T := by rw [hT]; positivity
  have hDq : D * q < 2 * (a + 1) * T * X * u ^ 2 := by
    have h3 : D * (q * r) < (a + 1) * T * X * u ^ 2 * (q + r - 1) := by
      have h := mul_lt_mul_of_pos_left hup (show 0 < (a + 1) * u ^ 2 by positivity)
      have e : D * (q * r) = (a + 1) * T * X * u ^ 2 * (q * r) -
          (a + 1) * u ^ 2 * (t * FX * (q * r)) := by
        rw [hD]; ring
      have e2 : (a + 1) * T * X * u ^ 2 * (q + r - 1) = (a + 1) * T * X * u ^ 2 * (q * r) -
          (a + 1) * u ^ 2 * (T * X * ((q - 1) * (r - 1))) := by ring
      rw [e, e2]; linarith
    have hTX : 0 < (a + 1) * T * X * u ^ 2 := by positivity
    have h4 : (a + 1) * T * X * u ^ 2 * (q + r - 1) < (a + 1) * T * X * u ^ 2 * (2 * r) :=
      mul_lt_mul_of_pos_left (by omega) hTX
    have h5 : (D * q) * r < (2 * (a + 1) * T * X * u ^ 2) * r := by
      have e : (D * q) * r = D * (q * r) := by ring
      have e2 : (2 * (a + 1) * T * X * u ^ 2) * r = (a + 1) * T * X * u ^ 2 * (2 * r) := by ring
      rw [e, e2]; linarith
    exact lt_of_mul_lt_mul_right h5 (by omega)
  rcases hXa with ⟨ha1, hXp⟩ | ⟨ha2, hXp⟩
  · rw [ha1] at hDK hDq hτ
    have htu : t ≤ u := by linarith
    have hD2 : 2 * u ^ 2 ≤ D := by
      have : D - 2 * u ^ 2 = 2 * u ^ 2 * (u - t) := by rw [hDK, hXp, hu]; ring
      have : 0 ≤ 2 * u ^ 2 * (u - t) := by apply mul_nonneg (by positivity); linarith
      linarith
    have h8 : (2 * u ^ 2) * q < (2 * u ^ 2) * (2 * T * p) := by
      have h := mul_le_mul_of_nonneg_right hD2 (show 0 ≤ q by omega)
      have e : (2 * u ^ 2) * (2 * T * p) = 2 * (1 + 1) * T * X * u ^ 2 := by rw [hXp]; ring
      rw [e]; linarith
    have h7 : q < 2 * T * p := lt_of_mul_lt_mul_left h8 (by positivity)
    have h9 : 2 * p ≤ 3 * u ^ 2 := by rw [hu]; nlinarith
    have : 2 * T * p ≤ 3 * T * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h9 hT0.le
      linarith
    linarith
  · have hK : 1 ≤ u ^ 2 - a * t * u + t := by
      by_contra hk
      have hk' : u ^ 2 - a * t * u + t ≤ 0 := by omega
      have h1 : (a + 1) * X * (u ^ 2 - a * t * u + t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hk'
      have h2 : 0 < (a + 1) * t := by positivity
      linarith
    have h6u : 6 * u ≤ X := by
      have : 434 * p ≤ p ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hp (by omega)
      linarith
    have hXbig : 3 * ((a + 1) * t) ≤ (a + 1) * X := by
      have : X ≤ (a + 1) * X := le_mul_of_one_le_left hX0.le (by linarith)
      linarith
    have hD3 : 2 * ((a + 1) * X) ≤ 3 * D := by
      have : (a + 1) * X ≤ (a + 1) * X * (u ^ 2 - a * t * u + t) :=
        le_mul_of_one_le_right (by positivity) hK
      rw [hDK]; linarith
    have h7 : (2 * ((a + 1) * X)) * q < (2 * ((a + 1) * X)) * (3 * T * u ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hD3 (show 0 ≤ q by omega)
      have e : (2 * ((a + 1) * X)) * (3 * T * u ^ 2) = 3 * (2 * (a + 1) * T * X * u ^ 2) := by ring
      rw [e]; linarith
    exact lt_of_mul_lt_mul_left h7 (by positivity)

/-- Regime split (integer core). With `L = T u² v² - (c+1) G_p G_q` and
`M = X Y L - (c+1)(X G_p + Y G_q + 1) = u² v² F(X) F(Y) F(r^(c-1)) / Z > 0`: `L ≥ 1`; if `2M ≥ XY`
then `r ≤ 2c(a+1)(b+1) u p v q`, otherwise `XY < 2(c+1)(X G_p + Y G_q + 1)`. -/
theorem regime_core (p q r a b c X Y Z FX FY FZ F' T u v : ℤ)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hr : 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hX0 : 0 < X) (hY0 : 0 < Y) (hZ0 : 0 < Z)
    (hXe : u ^ 2 * FX = X * ((a + 1) * u ^ 2 + a * u - 1) + 1)
    (hYe : v ^ 2 * FY = Y * ((b + 1) * v ^ 2 + b * v - 1) + 1)
    (hXu : u * FX < (a + 1) * X * p) (hYu : v * FY < (b + 1) * Y * q)
    (hFZ : FZ = (c + 1) * Z + F') (hF'0 : 0 < F') (hF'u : (r - 1) * F' < c * Z)
    (hfix : FX * FY * FZ = T * X * Y * Z) :
    r ≤ 2 * c * (a + 1) * (b + 1) * u * p * v * q ∨
      X * Y < 2 * (c + 1) * (X * ((a + 1) * u ^ 2 + a * u - 1) +
        Y * ((b + 1) * v ^ 2 + b * v - 1) + 1) := by
  obtain ⟨GX, hGX⟩ : ∃ G, G = (a + 1) * u ^ 2 + a * u - 1 := ⟨_, rfl⟩
  obtain ⟨GY, hGY⟩ : ∃ G, G = (b + 1) * v ^ 2 + b * v - 1 := ⟨_, rfl⟩
  rw [← hGX] at hXe ⊢; rw [← hGY] at hYe ⊢
  have hGX0 : 0 ≤ GX := by rw [hGX]; nlinarith
  have hGY0 : 0 ≤ GY := by rw [hGY]; nlinarith
  have hFX0 : 0 < FX := by
    have h : 0 < u ^ 2 * FX := by rw [hXe]; positivity
    exact pos_of_mul_pos_right h (by positivity)
  have hFY0 : 0 < FY := by
    have h : 0 < v ^ 2 * FY := by rw [hYe]; positivity
    exact pos_of_mul_pos_right h (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = T * u ^ 2 * v ^ 2 - (c + 1) * GX * GY := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = X * Y * L - (c + 1) * (X * GX + Y * GY + 1) := ⟨_, rfl⟩
  have hMZ : M * Z = u ^ 2 * v ^ 2 * FX * FY * F' := by
    have e : M = u ^ 2 * v ^ 2 * T * X * Y - (c + 1) * (u ^ 2 * FX) * (v ^ 2 * FY) := by
      rw [hM, hL, hXe, hYe]; ring
    rw [e]; rw [hFZ] at hfix
    linear_combination (-(u ^ 2 * v ^ 2)) * hfix
  have hM0 : 0 < M := by
    have : 0 < M * Z := by rw [hMZ]; positivity
    exact pos_of_mul_pos_left this hZ0.le
  have hL1 : 1 ≤ L := by
    by_contra h
    have h' : L ≤ 0 := by omega
    have : X * Y * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
    have : 0 < (c + 1) * (X * GX + Y * GY + 1) := by positivity
    linarith
  have hrM : (r - 1) * M < c * (u ^ 2 * v ^ 2 * FX * FY) := by
    have h1 : ((r - 1) * M) * Z < (c * (u ^ 2 * v ^ 2 * FX * FY)) * Z := by
      have e1 : ((r - 1) * M) * Z = (u ^ 2 * v ^ 2 * FX * FY) * ((r - 1) * F') := by
        rw [mul_assoc, hMZ]; ring
      have e2 : (c * (u ^ 2 * v ^ 2 * FX * FY)) * Z = (u ^ 2 * v ^ 2 * FX * FY) * (c * Z) := by ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_left hF'u (by positivity)
    exact lt_of_mul_lt_mul_right h1 hZ0.le
  by_cases hA : X * Y ≤ 2 * M
  · left
    have h1 : (r - 1) * (X * Y) < (2 * c * (u * v)) * ((u * FX) * (v * FY)) := by
      have h0 : (r - 1) * (X * Y) ≤ (r - 1) * (2 * M) := mul_le_mul_of_nonneg_left hA (by omega)
      have e : (2 * c * (u * v)) * ((u * FX) * (v * FY)) = 2 * (c * (u ^ 2 * v ^ 2 * FX * FY)) := by
        ring
      rw [e]; linarith
    have h2 : (u * FX) * (v * FY) < ((a + 1) * X * p) * ((b + 1) * Y * q) :=
      mul_lt_mul'' hXu hYu (by positivity) (by positivity)
    have h3 : (r - 1) * (X * Y) < (2 * c * (a + 1) * (b + 1) * u * p * v * q) * (X * Y) := by
      have h4 := mul_lt_mul_of_pos_left h2 (show 0 < 2 * c * (u * v) by positivity)
      have e : (2 * c * (u * v)) * (((a + 1) * X * p) * ((b + 1) * Y * q)) =
        (2 * c * (a + 1) * (b + 1) * u * p * v * q) * (X * Y) := by ring
      linarith
    have h4 : r - 1 < 2 * c * (a + 1) * (b + 1) * u * p * v * q :=
      lt_of_mul_lt_mul_right h3 (by positivity)
    linarith
  · right
    have hA' : 2 * M < X * Y := lt_of_not_ge hA
    have h1 : X * Y ≤ X * Y * L := le_mul_of_one_le_right (by positivity) hL1
    have e : 2 * M = 2 * (X * Y * L) - 2 * (c + 1) * (X * GX + Y * GY + 1) := by rw [hM]; ring
    linarith

theorem G_cast {s e : ℕ} (hs : 2 ≤ s) (he : 1 ≤ e) :
    (((e + 1) * (s - 1) ^ 2 + e * (s - 1) - 1 : ℕ) : ℤ) =
      ((e : ℤ) + 1) * ((s : ℤ) - 1) ^ 2 + e * ((s : ℤ) - 1) - 1 := by
  have h1 : 1 ≤ e * (s - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  rw [Nat.cast_sub (by nlinarith)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ s)]
  ring

/-- `ω(n) = 3` fixed point with primes `434 ≤ p < q < r` and `τ ≤ 2(p-1)`: the middle prime
bound and the regime split, stated in `ℕ`. -/
theorem regime_nat {n p q r : ℕ} (hn : 1 < n) (hfix : a n = n)
    (hpf : n.primeFactors = {p, q, r}) (hpq : p < q) (hqr : q < r) (hp : 434 ≤ p)
    (hτ : n.divisors.card ≤ 2 * (p - 1)) :
    q < 3 * (n.divisors.card + 1) * (p - 1) ^ 2 ∧
    (r ≤ 2 * n.factorization r * (n.factorization p + 1) * (n.factorization q + 1) *
        (p - 1) * p * (q - 1) * q ∨
      p ^ n.factorization p * q ^ n.factorization q < 2 * (n.factorization r + 1) *
        (p ^ n.factorization p *
            ((n.factorization p + 1) * (p - 1) ^ 2 + n.factorization p * (p - 1) - 1) +
          q ^ n.factorization q *
            ((n.factorization q + 1) * (q - 1) ^ 2 + n.factorization q * (q - 1) - 1) + 1)) := by
  obtain ⟨hn3, hτ3, hF3, ha1, hb1, hc1, pp, qp, rp⟩ := decomp3 hn hfix hpf hpq hqr
  set A := n.factorization p with hA
  set B := n.factorization q with hB
  set C := n.factorization r with hC
  have h2p : 2 ≤ p := pp.two_le
  have h2q : 2 ≤ q := qp.two_le
  have h2r : 2 ≤ r := rp.two_le
  obtain ⟨hXe, hXu, hXl, -, -, -⟩ := S_facts p A h2p ha1
  obtain ⟨hYe, hYu, hYl, -, -, -⟩ := S_facts q B h2q hb1
  obtain ⟨-, hZu, hZl, hZs, hZ0', hZu'⟩ := S_facts r C h2r hc1
  have hfixZ : (↑(∑ j ∈ range (A + 1), (j + 1) * p ^ j) : ℤ) *
      ↑(∑ j ∈ range (B + 1), (j + 1) * q ^ j) * ↑(∑ j ∈ range (C + 1), (j + 1) * r ^ j) =
      (((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) + 1) * (p : ℤ) ^ A * (q : ℤ) ^ B *
        (r : ℤ) ^ C := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hF3
    rw [hτ3] at this; rw [hn3] at this
    push_cast at this ⊢
    linear_combination this
  have hp' : (434 : ℤ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℤ) < q := by exact_mod_cast hpq
  have hqr' : (q : ℤ) < r := by exact_mod_cast hqr
  have hτZ : ((A : ℤ) + 1) * (((B : ℤ) + 1) * ((C : ℤ) + 1)) ≤ 2 * ((p : ℤ) - 1) := by
    have : (n.divisors.card : ℤ) ≤ 2 * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hτ
    rw [hτ3] at this; push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this; linarith
  have hXa : (A : ℤ) = 1 ∧ (p : ℤ) ^ A = p ∨ 2 ≤ (A : ℤ) ∧ (p : ℤ) ^ 2 ≤ (p : ℤ) ^ A := by
    rcases Nat.lt_or_ge A 2 with h | h
    · left; have : A = 1 := by omega
      rw [this]; simp
    · right; exact ⟨by exact_mod_cast h, pow_le_pow_right₀ (by omega) h⟩
  have hmid := mid_core (p : ℤ) q r A B C ((p : ℤ) ^ A) ((q : ℤ) ^ B) ((r : ℤ) ^ C) _ _ _
    (((B : ℤ) + 1) * ((C : ℤ) + 1)) (((A : ℤ) + 1) * (((B : ℤ) + 1) * ((C : ℤ) + 1)) + 1)
    ((p : ℤ) - 1) rfl rfl rfl hp' hpq' hqr' (by exact_mod_cast ha1) (by exact_mod_cast hb1)
    (by exact_mod_cast hc1) (by positivity) (by positivity) (by positivity) hXe hYl hZl
    (by linarith) (by linarith) (by linear_combination hfixZ) hτZ hXa
  have hreg := regime_core (p : ℤ) q r A B C ((p : ℤ) ^ A) ((q : ℤ) ^ B) ((r : ℤ) ^ C) _ _ _ _
    (((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) + 1) ((p : ℤ) - 1) ((q : ℤ) - 1)
    (by linarith) (by linarith) (by exact_mod_cast h2r)
    (by exact_mod_cast ha1) (by exact_mod_cast hb1) (by exact_mod_cast hc1)
    (by positivity) (by positivity) (by positivity) hXe hYe (by linarith) (by linarith)
    hZs hZ0' hZu' hfixZ
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  constructor
  · have : (q : ℤ) < 3 * ((n.divisors.card : ℤ) + 1) * ((p - 1 : ℕ) : ℤ) ^ 2 := by
      rw [hp1, hτ3]; push_cast; linear_combination hmid
    exact_mod_cast this
  · rcases hreg with h | h
    · left
      have : (r : ℤ) ≤ 2 * (C : ℤ) * ((A : ℤ) + 1) * ((B : ℤ) + 1) * ((p - 1 : ℕ) : ℤ) * p *
          ((q - 1 : ℕ) : ℤ) * q := by rw [hp1, hq1]; exact h
      exact_mod_cast this
    · right
      have : (p : ℤ) ^ A * (q : ℤ) ^ B < 2 * ((C : ℤ) + 1) *
          ((p : ℤ) ^ A * (((A + 1) * (p - 1) ^ 2 + A * (p - 1) - 1 : ℕ) : ℤ) +
            (q : ℤ) ^ B * (((B + 1) * (q - 1) ^ 2 + B * (q - 1) - 1 : ℕ) : ℤ) + 1) := by
        rw [G_cast h2p ha1, G_cast h2q hb1]; exact h
      exact_mod_cast this

theorem delta_ineq (P₁ P₂ P₃ F₁ F₂ F₃ G₁ G₂ G₃ u₁ u₂ u₃ T : ℤ)
    (h1 : u₁ ^ 2 * F₁ = P₁ * G₁ + 1) (h2 : u₂ ^ 2 * F₂ = P₂ * G₂ + 1)
    (h3 : u₃ ^ 2 * F₃ = P₃ * G₃ + 1) (hfix : F₁ * F₂ * F₃ = T * P₁ * P₂ * P₃)
    (hP1 : 0 < P₁) (hP2 : 0 < P₂) (hP3 : 0 < P₃)
    (hG1 : 0 ≤ G₁) (hG2 : 0 ≤ G₂) (hG3 : 0 ≤ G₃) :
    P₁ * P₂ * P₃ ≤ P₂ * P₃ * G₂ * G₃ + P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ +
        P₁ * G₁ + P₂ * G₂ + P₃ * G₃ + 1 ∧
    P₂ * P₃ ≤ P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ + P₃ * G₃ + P₂ * G₂ + P₁ * G₁ + 1 := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = T * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 - G₁ * G₂ * G₃ := ⟨_, rfl⟩
  have hid : P₁ * P₂ * P₃ * Δ = P₂ * P₃ * G₂ * G₃ + P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ +
      P₁ * G₁ + P₂ * G₂ + P₃ * G₃ + 1 := by
    have e : (u₁ ^ 2 * F₁) * (u₂ ^ 2 * F₂) * (u₃ ^ 2 * F₃) = T * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 * (P₁ * P₂ * P₃) := by
      linear_combination (u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2) * hfix
    rw [h1, h2, h3] at e
    rw [hΔ]; linear_combination (-1 : ℤ) * e
  have hR : 0 < P₂ * P₃ * G₂ * G₃ + P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ +
      P₁ * G₁ + P₂ * G₂ + P₃ * G₃ + 1 := by positivity
  have hΔ1 : 1 ≤ Δ := by
    by_contra h
    have : P₁ * P₂ * P₃ * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    linarith
  constructor
  · have : P₁ * P₂ * P₃ ≤ P₁ * P₂ * P₃ * Δ := le_mul_of_one_le_right (by positivity) hΔ1
    linarith
  · have hrest : P₂ * P₃ * (P₁ * Δ - G₂ * G₃) =
        P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ + P₃ * G₃ + P₂ * G₂ + P₁ * G₁ + 1 := by
      linear_combination hid
    have hpos : 0 < P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ + P₃ * G₃ + P₂ * G₂ + P₁ * G₁ + 1 := by
      positivity
    have h1' : 1 ≤ P₁ * Δ - G₂ * G₃ := by
      by_contra h
      have : P₂ * P₃ * (P₁ * Δ - G₂ * G₃) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      linarith
    have : P₂ * P₃ ≤ P₂ * P₃ * (P₁ * Δ - G₂ * G₃) := le_mul_of_one_le_right (by positivity) h1'
    linarith


theorem s4_cases (P₁ P₂ P₃ G₁ G₂ G₃ Γ : ℤ) (hP1 : 0 < P₁) (hP2 : 0 < P₂) (hP3 : 0 < P₃)
    (hG1 : 0 ≤ G₁) (hG2 : 0 ≤ G₂) (hG3 : 0 ≤ G₃) (hΓ : 1 ≤ Γ)
    (hG1' : G₁ ≤ Γ) (hG2' : G₂ ≤ Γ) (hG3' : G₃ ≤ Γ)
    (h : P₁ * P₂ * P₃ ≤ P₂ * P₃ * G₂ * G₃ + P₁ * P₃ * G₁ * G₃ + P₁ * P₂ * G₁ * G₂ +
        P₁ * G₁ + P₂ * G₂ + P₃ * G₃ + 1) :
    P₁ ≤ 7 * Γ ^ 2 ∨ P₂ ≤ 7 * Γ ^ 2 ∨ P₃ ≤ 7 * Γ ^ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hΓ2 : Γ ≤ Γ ^ 2 := by nlinarith
  have t1 : 7 * (P₂ * P₃ * G₂ * G₃) ≤ 7 * Γ ^ 2 * (P₂ * P₃) := by
    have : G₂ * G₃ ≤ Γ ^ 2 := by rw [sq]; exact mul_le_mul hG2' hG3' hG3 (by linarith)
    nlinarith [mul_pos hP2 hP3]
  have t2 : 7 * (P₁ * P₃ * G₁ * G₃) ≤ 7 * Γ ^ 2 * (P₁ * P₃) := by
    have : G₁ * G₃ ≤ Γ ^ 2 := by rw [sq]; exact mul_le_mul hG1' hG3' hG3 (by linarith)
    nlinarith [mul_pos hP1 hP3]
  have t3 : 7 * (P₁ * P₂ * G₁ * G₂) ≤ 7 * Γ ^ 2 * (P₁ * P₂) := by
    have : G₁ * G₂ ≤ Γ ^ 2 := by rw [sq]; exact mul_le_mul hG1' hG2' hG2 (by linarith)
    nlinarith [mul_pos hP1 hP2]
  have hP23 : 7 * Γ ^ 2 < P₂ * P₃ := by nlinarith
  have hP13 : 7 * Γ ^ 2 < P₁ * P₃ := by nlinarith
  have hP12 : 7 * Γ ^ 2 < P₁ * P₂ := by nlinarith
  have u1 : 7 * Γ ^ 2 * (P₂ * P₃) < P₁ * (P₂ * P₃) := mul_lt_mul_of_pos_right h1 (by positivity)
  have u2 : 7 * Γ ^ 2 * (P₁ * P₃) < P₂ * (P₁ * P₃) := mul_lt_mul_of_pos_right h2 (by positivity)
  have u3 : 7 * Γ ^ 2 * (P₁ * P₂) < P₃ * (P₁ * P₂) := mul_lt_mul_of_pos_right h3 (by positivity)
  have v1 : 7 * (P₁ * G₁) < P₁ * (P₂ * P₃) := by nlinarith
  have v2 : 7 * (P₂ * G₂) < P₂ * (P₁ * P₃) := by nlinarith
  have v3 : 7 * (P₃ * G₃) < P₃ * (P₁ * P₂) := by nlinarith
  have w : 7 < P₁ * P₂ * P₃ := by nlinarith
  nlinarith

theorem s5_cases (Pi Pj Pk Gi Gj Gk : ℤ) (hPi : 0 < Pi) (hPj : 0 < Pj) (hPk : 0 < Pk)
    (hGi : 0 ≤ Gi) (hGj : 0 ≤ Gj) (hGk : 0 ≤ Gk)
    (h : Pj * Pk ≤ Pi * Pk * Gi * Gk + Pi * Pj * Gi * Gj + Pk * Gk + Pj * Gj + Pi * Gi + 1) :
    Pj ≤ 6 * (Pi * Gi * Gk) ∨ Pk ≤ 6 * (Pi * Gi * Gj) ∨ Pj ≤ 6 * Gk ∨ Pk ≤ 6 * Gj ∨
      Pj * Pk ≤ 6 * (Pi * Gi + 1) := by
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have a1 : 6 * (Pi * Pk * Gi * Gk) < Pj * Pk := by nlinarith
  have a2 : 6 * (Pi * Pj * Gi * Gj) < Pj * Pk := by nlinarith
  have a3 : 6 * (Pk * Gk) < Pj * Pk := by nlinarith
  have a4 : 6 * (Pj * Gj) < Pj * Pk := by nlinarith
  have hpos : 0 < Pj * Pk := mul_pos hPj hPk
  linarith


theorem lift_ineq (PW PU V FW FU FV GU GV uU uV T f F' : ℤ)
    (hU : uU ^ 2 * FU = PU * GU + 1) (hV : uV ^ 2 * FV = V * GV + 1)
    (hW0 : 0 < PW) (hU0 : 0 < PU) (hV0 : 0 < V) (hFW : 0 < FW) (hFU : 0 < FU) (hT : 0 < T)
    (hf : 0 ≤ f) (hF' : 0 < F')
    (hfix : FW * FU * FV = T * PW * PU * V) (hFV : FV = (f + 1) * V + F') :
    V ∣ FW * FU ∧ PU ≤ (f + 1) * FW + T * PW * FW * uU ^ 2 * F' := by
  have hcopV : IsCoprime V FV := ⟨-GV, uV ^ 2, by linear_combination hV⟩
  have hcopU : IsCoprime PU FU := ⟨-GU, uU ^ 2, by linear_combination hU⟩
  have hdV : V ∣ FW * FU := by
    have : V ∣ FW * FU * FV := ⟨T * PW * PU, by rw [hfix]; ring⟩
    exact hcopV.dvd_of_dvd_mul_right this
  have hdU : PU ∣ FW * FV := by
    have : PU ∣ FW * FV * FU := ⟨T * PW * V, by linear_combination hfix⟩
    exact hcopU.dvd_of_dvd_mul_right this
  refine ⟨hdV, ?_⟩
  obtain ⟨J, hJ⟩ := hdV
  obtain ⟨K, hK⟩ := hdU
  have hFV0 : 0 < FV := by rw [hFV]; positivity
  have hJF : J * FV = T * PW * PU := by
    have : V * (J * FV) = V * (T * PW * PU) := by rw [← mul_assoc, ← hJ]; linear_combination hfix
    exact mul_left_cancel₀ hV0.ne' this
  have hJ0 : 0 < J := by
    have : 0 < J * FV := by rw [hJF]; positivity
    exact pos_of_mul_pos_left this hFV0.le
  have hK0 : 0 < K := by
    have : 0 < PU * K := by rw [← hK]; positivity
    exact pos_of_mul_pos_right this hU0.le
  have hJle : J ≤ T * PW * FW := by
    have e : J * K = T * PW * FW := by
      have : PU * (J * K) = PU * (T * PW * FW) := by
        have h0 : J * (FW * FV) = T * PW * FW * PU := by linear_combination FW * hJF
        rw [hK] at h0; linear_combination h0
      exact mul_left_cancel₀ hU0.ne' this
    nlinarith
  have hsum : T * PW * PU = (f + 1) * (FW * FU) + J * F' := by rw [← hJF, hFV, hJ]; ring
  have hdiv : PU ∣ (f + 1) * FW + J * uU ^ 2 * F' := by
    have h1 : PU ∣ uU ^ 2 * ((f + 1) * (FW * FU) + J * F') := by
      rw [← hsum]; exact Dvd.intro (uU ^ 2 * T * PW) (by ring)
    have h2 : uU ^ 2 * ((f + 1) * (FW * FU) + J * F') =
        ((f + 1) * FW + J * uU ^ 2 * F') + PU * ((f + 1) * FW * GU) := by
      linear_combination ((f + 1) * FW) * hU
    rw [h2] at h1
    exact (dvd_add_left (Dvd.intro _ rfl)).1 h1
  have hpos : 0 < (f + 1) * FW + J * uU ^ 2 * F' := by
    have : 0 ≤ J * uU ^ 2 * F' := by positivity
    have : 0 < (f + 1) * FW := by positivity
    linarith
  have hle := Int.le_of_dvd hpos hdiv
  have : J * uU ^ 2 * F' ≤ T * PW * FW * uU ^ 2 * F' := by
    have h0 : 0 ≤ uU ^ 2 * F' := by positivity
    nlinarith
  linarith


theorem dvd_fix (P₁ P₂ P₃ F₁ F₂ F₃ G₃ u₃ T : ℤ) (h3 : u₃ ^ 2 * F₃ = P₃ * G₃ + 1)
    (hfix : F₁ * F₂ * F₃ = T * P₁ * P₂ * P₃) : P₃ ∣ F₁ * F₂ := by
  have hcop : IsCoprime P₃ F₃ := ⟨-G₃, u₃ ^ 2, by linear_combination h3⟩
  exact hcop.dvd_of_dvd_mul_right ⟨T * P₁ * P₂, by rw [hfix]; ring⟩

theorem third_le (P₁ P₂ P₃ F₁ F₂ F₃ G₃ u₃ T p A B : ℤ) (h3 : u₃ ^ 2 * F₃ = P₃ * G₃ + 1)
    (hfix : F₁ * F₂ * F₃ = T * P₁ * P₂ * P₃) (hF1 : 0 < F₁) (hF2 : 0 < F₂) (hp : 0 ≤ p)
    (hF1' : F₁ ≤ p * P₁) (hF2' : F₂ ≤ p * P₂) (hA : P₁ ≤ A) (hB : P₂ ≤ B) :
    P₃ ≤ p ^ 2 * A * B := by
  have hd := dvd_fix P₁ P₂ P₃ F₁ F₂ F₃ G₃ u₃ T h3 hfix
  have h0 := Int.le_of_dvd (by positivity) hd
  have hP1 : 0 ≤ p * P₁ := by linarith
  have hP2 : 0 ≤ p * P₂ := by linarith
  have e1 : F₁ * F₂ ≤ (p * P₁) * (p * P₂) := mul_le_mul hF1' hF2' hF2.le hP1
  have e2 : (p * P₁) * (p * P₂) ≤ (p * A) * (p * B) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA hp) (mul_le_mul_of_nonneg_left hB hp) hP2
      (le_trans hP1 (mul_le_mul_of_nonneg_left hA hp))
  calc P₃ ≤ F₁ * F₂ := h0
    _ ≤ (p * A) * (p * B) := le_trans e1 e2
    _ = p ^ 2 * A * B := by ring

theorem finishA (P₁ P₂ P₃ F₁ F₂ F₃ G₁ G₂ G₃ u₁ u₂ u₃ T p W Γ : ℤ)
    (h1 : u₁ ^ 2 * F₁ = P₁ * G₁ + 1) (h2 : u₂ ^ 2 * F₂ = P₂ * G₂ + 1)
    (h3 : u₃ ^ 2 * F₃ = P₃ * G₃ + 1) (hfix : F₁ * F₂ * F₃ = T * P₁ * P₂ * P₃)
    (hP1 : 0 < P₁) (hP2 : 0 < P₂) (hP3 : 0 < P₃)
    (hF1 : 0 < F₁) (hF2 : 0 < F₂) (hF3 : 0 < F₃)
    (hG1 : 0 ≤ G₁) (hG2 : 0 ≤ G₂) (hG3 : 0 ≤ G₃)
    (hG1' : G₁ ≤ Γ) (hG2' : G₂ ≤ Γ) (hG3' : G₃ ≤ Γ) (hΓ : 1 ≤ Γ) (hp : 1 ≤ p)
    (hF1' : F₁ ≤ p * P₁) (hF2' : F₂ ≤ p * P₂) (hF3' : F₃ ≤ p * P₃) (hW : P₁ ≤ W) :
    P₁ ≤ 12 * p ^ 2 * W ^ 2 * Γ ^ 2 ∧ P₂ ≤ 12 * p ^ 2 * W ^ 2 * Γ ^ 2 ∧
      P₃ ≤ 12 * p ^ 2 * W ^ 2 * Γ ^ 2 := by
  have hW1 : 1 ≤ W := by linarith
  obtain ⟨W₂, hW₂⟩ : ∃ W₂, W₂ = 12 * W * Γ ^ 2 := ⟨_, rfl⟩
  have hΓ2 : Γ ≤ Γ ^ 2 := by nlinarith
  have hWG : W ≤ W * Γ ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
  have hW₂W : W ≤ W₂ := by rw [hW₂]; linarith
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp
  have hB : 12 * p ^ 2 * W ^ 2 * Γ ^ 2 = p ^ 2 * W * W₂ := by rw [hW₂]; ring
  have hWB : W₂ ≤ p ^ 2 * W * W₂ := by
    have h0 : 1 ≤ p ^ 2 * W := one_le_mul_of_one_le_of_one_le hp2 hW1
    have : 0 ≤ W₂ := by linarith
    nlinarith
  have hB1 : P₁ ≤ p ^ 2 * W * W₂ := le_trans hW (le_trans hW₂W hWB)
  rw [hB]
  have hs5 := (delta_ineq P₁ P₂ P₃ F₁ F₂ F₃ G₁ G₂ G₃ u₁ u₂ u₃ T h1 h2 h3 hfix hP1 hP2 hP3
    hG1 hG2 hG3).2
  have hPG : P₁ * G₁ ≤ W * Γ := mul_le_mul hW hG1' hG1 (by linarith)
  have hPGG : ∀ G, 0 ≤ G → G ≤ Γ → 6 * (P₁ * G₁ * G) ≤ W₂ := by
    intro G hG hG'
    have h0 : P₁ * G₁ * G ≤ W * Γ * Γ := mul_le_mul hPG hG' hG (by nlinarith)
    have : W * Γ * Γ = W * Γ ^ 2 := by ring
    rw [hW₂]; linarith
  have h6G : ∀ G, G ≤ Γ → 6 * G ≤ W₂ := by
    intro G hG'
    rw [hW₂]; nlinarith
  rcases s5_cases P₁ P₂ P₃ G₁ G₂ G₃ hP1 hP2 hP3 hG1 hG2 hG3 (by linarith) with h | h | h | h | h
  · have h' : P₂ ≤ W₂ := le_trans h (hPGG G₃ hG3 hG3')
    exact ⟨hB1, le_trans h' hWB, third_le P₁ P₂ P₃ F₁ F₂ F₃ G₃ u₃ T p W W₂ h3 hfix hF1 hF2
      (by linarith) hF1' hF2' hW h'⟩
  · have h' : P₃ ≤ W₂ := le_trans h (hPGG G₂ hG2 hG2')
    exact ⟨hB1, third_le P₁ P₃ P₂ F₁ F₃ F₂ G₂ u₂ T p W W₂ h2 (by linear_combination hfix) hF1 hF3
      (by linarith) hF1' hF3' hW h', le_trans h' hWB⟩
  · have h' : P₂ ≤ W₂ := le_trans h (h6G G₃ hG3')
    exact ⟨hB1, le_trans h' hWB, third_le P₁ P₂ P₃ F₁ F₂ F₃ G₃ u₃ T p W W₂ h3 hfix hF1 hF2
      (by linarith) hF1' hF2' hW h'⟩
  · have h' : P₃ ≤ W₂ := le_trans h (h6G G₂ hG2')
    exact ⟨hB1, third_le P₁ P₃ P₂ F₁ F₃ F₂ G₂ u₂ T p W W₂ h2 (by linear_combination hfix) hF1 hF3
      (by linarith) hF1' hF3' hW h', le_trans h' hWB⟩
  · have hb : P₂ * P₃ ≤ W₂ := by
      have : 6 * (P₁ * G₁ + 1) ≤ 6 * (W * Γ + 1) := by linarith
      have : 6 * (W * Γ + 1) ≤ W₂ := by
        have : W * Γ ≤ W * Γ ^ 2 := mul_le_mul_of_nonneg_left hΓ2 (by linarith)
        rw [hW₂]; linarith
      linarith
    have h2' : P₂ ≤ W₂ := le_trans (le_mul_of_one_le_right hP2.le (by linarith)) hb
    have h3' : P₃ ≤ W₂ := le_trans (le_mul_of_one_le_left hP3.le (by linarith)) hb
    exact ⟨hB1, le_trans h2' hWB, le_trans h3' hWB⟩
theorem zsq_pred_le {x : ℤ} (hx : 1 ≤ x) : (x - 1) ^ 2 ≤ x ^ 2 := by nlinarith

theorem zpred_mul_le {x : ℤ} (hx : 1 ≤ x) : (x - 1) * x ≤ x ^ 2 := by nlinarith

theorem ztwo_mul_le_sq {x : ℤ} (hx : 2 ≤ x) : 2 * x ≤ x ^ 2 := by nlinarith

theorem zsix_mul_le_sq {x y : ℤ} (hx : 6 ≤ x) (hy : y ≤ x) : 6 * y ≤ x ^ 2 := by nlinarith

theorem pw_mul {p x y : ℤ} {a b : ℕ} (hp : 0 ≤ p) (hx : x ≤ p ^ a) (hy0 : 0 ≤ y)
    (hy : y ≤ p ^ b) : x * y ≤ p ^ (a + b) := by
  rw [pow_add]; exact mul_le_mul hx hy hy0 (pow_nonneg hp a)

theorem pw_mono {p x : ℤ} {a : ℕ} (b : ℕ) (hp : 1 ≤ p) (hx : x ≤ p ^ a) (hab : a ≤ b) :
    x ≤ p ^ b := le_trans hx (pow_le_pow_right₀ hp hab)

theorem pw_cmul {p x k : ℤ} {a : ℕ} (hp : 0 ≤ p) (hk : k ≤ p) (hx0 : 0 ≤ x) (hx : x ≤ p ^ a) :
    k * x ≤ p ^ (a + 1) := by
  rw [pow_succ, mul_comm (p ^ a)]
  exact le_trans (mul_le_mul_of_nonneg_right hk hx0) (mul_le_mul_of_nonneg_left hx hp)

theorem pw_add {p x y : ℤ} {a : ℕ} (hp : 2 ≤ p) (hx : x ≤ p ^ a) (hy : y ≤ p ^ a) :
    x + y ≤ p ^ (a + 1) := by
  rw [pow_succ]; have := pow_nonneg (by linarith : (0 : ℤ) ≤ p) a; nlinarith

/-- Facts about one prime-power block `P = s^e` with `F = S(s,e)`. -/
theorem blk (p s e P F : ℤ) (hp : 434 ≤ p) (hps : p ≤ s) (he : 1 ≤ e) (hep : e + 1 ≤ p)
    (hP : 0 < P) (hcl : (s - 1) ^ 2 * F = P * ((e + 1) * (s - 1) ^ 2 + e * (s - 1) - 1) + 1)
    (hup : (s - 1) * F < (e + 1) * P * s) :
    1 ≤ (e + 1) * (s - 1) ^ 2 + e * (s - 1) - 1 ∧
    (e + 1) * (s - 1) ^ 2 + e * (s - 1) - 1 ≤ p * s ^ 2 ∧ 0 < F ∧ F ≤ p ^ 2 * P := by
  have hs1 : 433 ≤ s - 1 := by linarith
  have hsq : 1 ≤ (s - 1) ^ 2 := by nlinarith
  have hG1 : 1 ≤ (e + 1) * (s - 1) ^ 2 + e * (s - 1) - 1 := by
    have : 0 ≤ e * (s - 1) := by positivity
    have : 2 * (s - 1) ^ 2 ≤ (e + 1) * (s - 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith)
      (sq_nonneg _)
    linarith
  refine ⟨hG1, ?_, ?_, ?_⟩
  · have : (e + 1) * (s - 1) ^ 2 + e * (s - 1) - 1 ≤ (e + 1) * s ^ 2 := by nlinarith
    have : (e + 1) * s ^ 2 ≤ p * s ^ 2 := mul_le_mul_of_nonneg_right hep (sq_nonneg s)
    linarith
  · have : 0 < (s - 1) ^ 2 * F := by rw [hcl]; nlinarith
    exact pos_of_mul_pos_right this (sq_nonneg _)
  · have h1 : (e + 1) * P * s ≤ (s - 1) * (2 * p * P) := by
      have : (e + 1) * P ≤ p * P := mul_le_mul_of_nonneg_right hep hP.le
      have : (e + 1) * P * s ≤ p * P * s := mul_le_mul_of_nonneg_right this (by linarith)
      have : p * P * s ≤ p * P * (2 * (s - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h3 : F < 2 * p * P := lt_of_mul_lt_mul_left (lt_of_lt_of_le hup h1) (by linarith)
    have : 2 * p ≤ p ^ 2 := by nlinarith
    have : 2 * p * P ≤ p ^ 2 * P := mul_le_mul_of_nonneg_right this hP.le
    linarith

/-- Regime B finish: one small block `P_i ≤ p^11`; lifting removes the large prime `r`. -/
theorem finishB (Pi Pj Pk Fi Fj Fk Gi Gj Gk ui uj uk T p r C F' : ℤ)
    (hi : ui ^ 2 * Fi = Pi * Gi + 1) (hj : uj ^ 2 * Fj = Pj * Gj + 1)
    (hk : uk ^ 2 * Fk = Pk * Gk + 1) (hfix : Fi * Fj * Fk = T * Pi * Pj * Pk)
    (hp : 434 ≤ p) (hPi0 : 0 < Pi) (hPj0 : 0 < Pj) (hPk0 : 0 < Pk)
    (hFi0 : 0 < Fi) (hFj0 : 0 < Fj) (hFk0 : 0 < Fk)
    (hFi : Fi ≤ p ^ 2 * Pi) (hFj : Fj ≤ p ^ 2 * Pj) (hFk : Fk ≤ p ^ 2 * Pk)
    (hGi0 : 0 ≤ Gi) (hGj0 : 0 ≤ Gj) (hGk0 : 0 ≤ Gk)
    (hGi : Gi ≤ p ^ 9) (hGj : Gj ≤ p ^ 9) (hGk : Gk ≤ p * r ^ 2)
    (hPi : Pi ≤ p ^ 11) (huj : uj ^ 2 ≤ p ^ 8)
    (hT0 : 0 < T) (hT : T ≤ p ^ 2) (hC0 : 0 ≤ C) (hC : C + 1 ≤ p)
    (hFks : Fk = (C + 1) * Pk + F') (hF' : 0 < F') (hF'u : (r - 1) * F' < C * Pk)
    (hr : 2 ≤ r) (hrP : r ≤ Pk) :
    Pi ≤ p ^ 160 ∧ Pj ≤ p ^ 160 ∧ Pk ≤ p ^ 160 := by
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hp1 : (1 : ℤ) ≤ p := by linarith
  have hp2 : (2 : ℤ) ≤ p := by linarith
  have hPi' : Pi ≤ p ^ 160 := pw_mono 160 hp1 hPi (by norm_num)
  have hd := (delta_ineq Pi Pj Pk Fi Fj Fk Gi Gj Gk ui uj uk T hi hj hk hfix hPi0 hPj0 hPk0
    hGi0 hGj0 hGk0).2
  have hPG : Pi * Gi ≤ p ^ 20 := pw_mul hp0 hPi hGi0 hGi
  have hPG0 : 0 ≤ Pi * Gi := by positivity
  have hD : 6 * (Pi * Gi + 1) ≤ p ^ 22 := by
    have h1 : Pi * Gi + 1 ≤ p ^ 21 := pw_add hp2 hPG (one_le_pow₀ hp1)
    exact pw_cmul hp0 (by linarith) (by linarith) h1
  have hthird : ∀ (a : ℕ), Pk ≤ p ^ a → Pj ≤ p ^ (4 + 11 + a) := by
    intro a ha
    have := third_le Pi Pk Pj Fi Fk Fj Gj uj T (p ^ 2) (p ^ 11) (p ^ a) hj
      (by linear_combination hfix) hFi0 hFk0 (by positivity) hFi hFk hPi ha
    calc Pj ≤ (p ^ 2) ^ 2 * p ^ 11 * p ^ a := this
      _ = p ^ (4 + 11 + a) := by ring
  -- the big case: `P_j ≤ 6 (P_i G_i + 1) G_k`
  have hbig : Pj ≤ 6 * (Pi * Gi + 1) * Gk → Pi ≤ p ^ 160 ∧ Pj ≤ p ^ 160 ∧ Pk ≤ p ^ 160 := by
    intro hb
    obtain ⟨hdv, hU⟩ := lift_ineq Pi Pj Pk Fi Fj Fk Gj Gk uj uk T C F' hj hk hPi0 hPj0 hPk0
      hFi0 hFj0 hT0 hC0 hF' hfix hFks
    have hZ : Pk ≤ Fi * Fj := Int.le_of_dvd (mul_pos hFi0 hFj0) hdv
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = Fi * p ^ 2 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α, α = (C + 1) * Fi := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = T * Pi * Fi * uj ^ 2 * C := ⟨_, rfl⟩
    have hZ' : Pk ≤ κ * Pj := by
      have : Fi * Fj ≤ Fi * (p ^ 2 * Pj) := mul_le_mul_of_nonneg_left hFj hFi0.le
      rw [hκ]; linarith
    have hFi13 : Fi ≤ p ^ 13 := by
      have : p ^ 2 * Pi ≤ p ^ 2 * p ^ 11 := mul_le_mul_of_nonneg_left hPi (by positivity)
      calc Fi ≤ p ^ 2 * p ^ 11 := le_trans hFi this
        _ = p ^ 13 := by ring
    have hκ15 : κ ≤ p ^ 15 := by rw [hκ]; exact pw_mul hp0 hFi13 (by positivity) le_rfl
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    have hα14 : α ≤ p ^ 14 := by rw [hα]; exact pw_cmul hp0 hC hFi0.le hFi13
    have hα0 : 0 ≤ α := by rw [hα]; positivity
    have hβ35 : β ≤ p ^ 35 := by
      have e1 : T * Pi ≤ p ^ 13 := pw_mul hp0 hT hPi0.le hPi
      have e2 : T * Pi * Fi ≤ p ^ 26 := pw_mul hp0 e1 hFi0.le hFi13
      have e3 : T * Pi * Fi * uj ^ 2 ≤ p ^ 34 := pw_mul hp0 e2 (sq_nonneg _) huj
      have e4 : T * Pi * Fi * uj ^ 2 * C ≤ p ^ 35 :=
        pw_mul (b := 1) hp0 e3 hC0 (by rw [pow_one]; linarith)
      rw [hβ]; exact e4
    have hβ0 : 0 ≤ β := by rw [hβ]; positivity
    have hU' : (r - 1) * Pj ≤ (r - 1) * α + β * Pk := by
      have h0 : 0 ≤ T * Pi * Fi * uj ^ 2 := by positivity
      have e1 : (r - 1) * Pj ≤ (r - 1) * ((C + 1) * Fi + T * Pi * Fi * uj ^ 2 * F') :=
        mul_le_mul_of_nonneg_left hU (by linarith)
      have e2 : (T * Pi * Fi * uj ^ 2) * ((r - 1) * F') ≤ (T * Pi * Fi * uj ^ 2) * (C * Pk) :=
        mul_le_mul_of_nonneg_left hF'u.le h0
      rw [hα, hβ]; linear_combination e1 + e2
    have hGkr : ∀ (a : ℕ), r ≤ p ^ a → Gk ≤ p ^ (1 + 2 * a) := by
      intro a ha
      have : r ^ 2 ≤ (p ^ a) ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
      calc Gk ≤ p * r ^ 2 := hGk
        _ ≤ p * (p ^ a) ^ 2 := mul_le_mul_of_nonneg_left this hp0
        _ = p ^ (1 + 2 * a) := by ring
    by_cases hr' : r - 1 ≤ 2 * κ * β
    · have hκβ : κ * β ≤ p ^ 50 := pw_mul hp0 hκ15 hβ0 hβ35
      have hr51 : r ≤ p ^ 51 := by
        have : 2 * (κ * β) + 1 ≤ p ^ 51 := by
          have h1 : (1 : ℤ) ≤ p ^ 50 := one_le_pow₀ hp1
          have : 2 * (κ * β) + 1 ≤ 3 * p ^ 50 := by linarith
          have : 3 * p ^ 50 ≤ p ^ 51 := by
            have := pw_cmul hp0 (k := 3) (by linarith) (by positivity) (le_refl (p ^ 50)); exact this
          linarith
        linarith
      have hGk' := hGkr 51 hr51
      have hPj : Pj ≤ p ^ 125 := le_trans hb (pw_mul hp0 hD hGk0 hGk')
      have hPk : Pk ≤ p ^ 140 := le_trans hZ' (pw_mul hp0 hκ15 hPj0.le hPj)
      exact ⟨hPi', pw_mono 160 hp1 hPj (by norm_num), pw_mono 160 hp1 hPk (by norm_num)⟩
    · have hlt : 2 * κ * β < r - 1 := lt_of_not_ge hr'
      have e1 : (r - 1) * Pk ≤ κ * ((r - 1) * Pj) := by
        have := mul_le_mul_of_nonneg_left hZ' (by linarith : (0 : ℤ) ≤ r - 1)
        linarith [show (r - 1) * (κ * Pj) = κ * ((r - 1) * Pj) by ring]
      have e2 : κ * ((r - 1) * Pj) ≤ κ * ((r - 1) * α + β * Pk) :=
        mul_le_mul_of_nonneg_left hU' hκ0
      have e3 : 2 * κ * β * Pk < (r - 1) * Pk := mul_lt_mul_of_pos_right hlt hPk0
      have e4 : (r - 1) * Pk < (r - 1) * (2 * κ * α) := by
        linear_combination 2 * e1 + 2 * e2 + e3
      have hPk : Pk < 2 * κ * α := lt_of_mul_lt_mul_left e4 (by linarith)
      have hPk30 : Pk ≤ p ^ 30 := by
        have : κ * α ≤ p ^ 29 := pw_mul hp0 hκ15 hα0 hα14
        have : 2 * (κ * α) ≤ p ^ 30 := pw_cmul hp0 (by linarith) (by positivity) this
        linarith
      have hGk' := hGkr 30 (le_trans hrP hPk30)
      have hPj : Pj ≤ p ^ 83 := le_trans hb (pw_mul hp0 hD hGk0 hGk')
      exact ⟨hPi', pw_mono 160 hp1 hPj (by norm_num), pw_mono 160 hp1 hPk30 (by norm_num)⟩
  rcases s5_cases Pi Pj Pk Gi Gj Gk hPi0 hPj0 hPk0 hGi0 hGj0 hGk0 hd with h | h | h | h | h
  · apply hbig
    have e : 6 * (Pi * Gi + 1) * Gk = 6 * (Pi * Gi * Gk) + 6 * Gk := by ring
    linarith
  · have hPk : Pk ≤ p ^ 30 := by
      have h1 : Pi * Gi * Gj ≤ p ^ 29 := pw_mul hp0 hPG hGj0 hGj
      have : 6 * (Pi * Gi * Gj) ≤ p ^ 30 := pw_cmul hp0 (k := 6) (by linarith) (by positivity) h1
      linarith
    have hPj := hthird 30 hPk
    exact ⟨hPi', pw_mono 160 hp1 hPj (by norm_num), pw_mono 160 hp1 hPk (by norm_num)⟩
  · apply hbig
    have e : 6 * (Pi * Gi + 1) * Gk = 6 * (Pi * Gi * Gk) + 6 * Gk := by ring
    have : 0 ≤ Pi * Gi * Gk := by positivity
    linarith
  · have hPk : Pk ≤ p ^ 10 := le_trans h (pw_cmul hp0 (by linarith) hGj0 hGj)
    have hPj := hthird 10 hPk
    exact ⟨hPi', pw_mono 160 hp1 hPj (by norm_num), pw_mono 160 hp1 hPk (by norm_num)⟩
  · have hb : Pj * Pk ≤ p ^ 22 := le_trans h hD
    have h2' : Pj ≤ p ^ 22 := le_trans (le_mul_of_one_le_right hPj0.le (by linarith)) hb
    have h3' : Pk ≤ p ^ 22 := le_trans (le_mul_of_one_le_left hPk0.le (by linarith)) hb
    exact ⟨hPi', pw_mono 160 hp1 h2' (by norm_num), pw_mono 160 hp1 h3' (by norm_num)⟩

/-- Regime A finish: all three primes `≤ p^12`, so every `G ≤ p^25`. -/
theorem finishA' (P₁ P₂ P₃ F₁ F₂ F₃ G₁ G₂ G₃ u₁ u₂ u₃ T p : ℤ)
    (h1 : u₁ ^ 2 * F₁ = P₁ * G₁ + 1) (h2 : u₂ ^ 2 * F₂ = P₂ * G₂ + 1)
    (h3 : u₃ ^ 2 * F₃ = P₃ * G₃ + 1) (hfix : F₁ * F₂ * F₃ = T * P₁ * P₂ * P₃)
    (hp : 434 ≤ p) (hP1 : 0 < P₁) (hP2 : 0 < P₂) (hP3 : 0 < P₃)
    (hF1 : 0 < F₁) (hF2 : 0 < F₂) (hF3 : 0 < F₃)
    (hF1' : F₁ ≤ p ^ 2 * P₁) (hF2' : F₂ ≤ p ^ 2 * P₂) (hF3' : F₃ ≤ p ^ 2 * P₃)
    (hG1 : 0 ≤ G₁) (hG2 : 0 ≤ G₂) (hG3 : 0 ≤ G₃)
    (hG1' : G₁ ≤ p ^ 25) (hG2' : G₂ ≤ p ^ 25) (hG3' : G₃ ≤ p ^ 25) :
    P₁ ≤ p ^ 160 ∧ P₂ ≤ p ^ 160 ∧ P₃ ≤ p ^ 160 := by
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hp1 : (1 : ℤ) ≤ p := by linarith
  have hΓ : (1 : ℤ) ≤ p ^ 25 := one_le_pow₀ hp1
  have hκ : (1 : ℤ) ≤ p ^ 2 := one_le_pow₀ hp1
  have hd := (delta_ineq P₁ P₂ P₃ F₁ F₂ F₃ G₁ G₂ G₃ u₁ u₂ u₃ T h1 h2 h3 hfix hP1 hP2 hP3
    hG1 hG2 hG3).1
  have hfin : 12 * (p ^ 2) ^ 2 * (7 * (p ^ 25) ^ 2) ^ 2 * (p ^ 25) ^ 2 ≤ p ^ 160 := by
    have e : 12 * (p ^ 2) ^ 2 * (7 * (p ^ 25) ^ 2) ^ 2 * (p ^ 25) ^ 2 = 588 * p ^ 154 := by ring
    have h588 : (588 : ℤ) ≤ p ^ 2 := by nlinarith
    have : 588 * p ^ 154 ≤ p ^ (2 + 154) := pw_mul hp0 h588 (by positivity) le_rfl
    rw [e]; exact pw_mono 160 hp1 this (by norm_num)
  rcases s4_cases P₁ P₂ P₃ G₁ G₂ G₃ (p ^ 25) hP1 hP2 hP3 hG1 hG2 hG3 hΓ hG1' hG2' hG3' hd with
    h | h | h
  · obtain ⟨a1, a2, a3⟩ := finishA P₁ P₂ P₃ F₁ F₂ F₃ G₁ G₂ G₃ u₁ u₂ u₃ T (p ^ 2) _ (p ^ 25)
      h1 h2 h3 hfix hP1 hP2 hP3 hF1 hF2 hF3 hG1 hG2 hG3 hG1' hG2' hG3' hΓ hκ hF1' hF2' hF3' h
    exact ⟨le_trans a1 hfin, le_trans a2 hfin, le_trans a3 hfin⟩
  · obtain ⟨a1, a2, a3⟩ := finishA P₂ P₁ P₃ F₂ F₁ F₃ G₂ G₁ G₃ u₂ u₁ u₃ T (p ^ 2) _ (p ^ 25)
      h2 h1 h3 (by linear_combination hfix) hP2 hP1 hP3 hF2 hF1 hF3 hG2 hG1 hG3 hG2' hG1' hG3'
      hΓ hκ hF2' hF1' hF3' h
    exact ⟨le_trans a2 hfin, le_trans a1 hfin, le_trans a3 hfin⟩
  · obtain ⟨a1, a2, a3⟩ := finishA P₃ P₂ P₁ F₃ F₂ F₁ G₃ G₂ G₁ u₃ u₂ u₁ T (p ^ 2) _ (p ^ 25)
      h3 h2 h1 (by linear_combination hfix) hP3 hP2 hP1 hF3 hF2 hF1 hG3 hG2 hG1 hG3' hG2' hG1'
      hΓ hκ hF3' hF2' hF1' h
    exact ⟨le_trans a3 hfin, le_trans a2 hfin, le_trans a1 hfin⟩
theorem regB_split (X Y GX GY C : ℤ) (hX : 0 < X) (hY : 0 < Y) (hGX : 1 ≤ GX) (hGY : 1 ≤ GY)
    (hC : 0 ≤ C) (h : X * Y < 2 * (C + 1) * (X * GX + Y * GY + 1)) :
    X ≤ 6 * (C + 1) * GY ∨ Y ≤ 6 * (C + 1) * GX := by
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have a1 : 6 * (C + 1) * GY * Y < X * Y := mul_lt_mul_of_pos_right h1 hY
  have a2 : 6 * (C + 1) * GX * X < Y * X := mul_lt_mul_of_pos_right h2 hX
  have a3 : 6 * (C + 1) < X * Y := by
    have : 6 * (C + 1) ≤ 6 * (C + 1) * GY := le_mul_of_one_le_right (by linarith) hGY
    have : X ≤ X * Y := le_mul_of_one_le_right hX.le (by linarith)
    linarith
  nlinarith

/-- The exponent bound for `ω = 3`, over `ℤ`: every prime-power block is `≤ p^160`. -/
theorem bounds_core (p q r A B C X Y Z FX FY FZ F' T : ℤ)
    (hp : 434 ≤ p) (hpq : p < q) (hqr : q < r)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hX0 : 0 < X) (hY0 : 0 < Y) (hZ0 : 0 < Z) (hrZ : r ≤ Z)
    (hT : T = (A + 1) * (B + 1) * (C + 1) + 1) (hτ : (A + 1) * ((B + 1) * (C + 1)) ≤ 2 * (p - 1))
    (hXe : (p - 1) ^ 2 * FX = X * ((A + 1) * (p - 1) ^ 2 + A * (p - 1) - 1) + 1)
    (hYe : (q - 1) ^ 2 * FY = Y * ((B + 1) * (q - 1) ^ 2 + B * (q - 1) - 1) + 1)
    (hZe : (r - 1) ^ 2 * FZ = Z * ((C + 1) * (r - 1) ^ 2 + C * (r - 1) - 1) + 1)
    (hXu : (p - 1) * FX < (A + 1) * X * p) (hYu : (q - 1) * FY < (B + 1) * Y * q)
    (hZu : (r - 1) * FZ < (C + 1) * Z * r)
    (hZs : FZ = (C + 1) * Z + F') (hF'0 : 0 < F') (hZu' : (r - 1) * F' < C * Z)
    (hfix : FX * FY * FZ = T * X * Y * Z)
    (hmid : q < 3 * T * (p - 1) ^ 2)
    (hreg : r ≤ 2 * C * (A + 1) * (B + 1) * (p - 1) * p * (q - 1) * q ∨
      X * Y < 2 * (C + 1) * (X * ((A + 1) * (p - 1) ^ 2 + A * (p - 1) - 1) +
        Y * ((B + 1) * (q - 1) ^ 2 + B * (q - 1) - 1) + 1)) :
    X ≤ p ^ 160 ∧ Y ≤ p ^ 160 ∧ Z ≤ p ^ 160 := by
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hp1 : (1 : ℤ) ≤ p := by linarith
  have h4BC : 4 ≤ (B + 1) * (C + 1) := by nlinarith
  have h4AC : 4 ≤ (A + 1) * (C + 1) := by nlinarith
  have h4AB : 4 ≤ (A + 1) * (B + 1) := by nlinarith
  have hAp : A + 1 ≤ p := by
    have : (A + 1) * 4 ≤ (A + 1) * ((B + 1) * (C + 1)) :=
      mul_le_mul_of_nonneg_left h4BC (by linarith)
    linarith
  have hBp : B + 1 ≤ p := by
    have : (B + 1) * 4 ≤ (B + 1) * ((A + 1) * (C + 1)) :=
      mul_le_mul_of_nonneg_left h4AC (by linarith)
    have e : (B + 1) * ((A + 1) * (C + 1)) = (A + 1) * ((B + 1) * (C + 1)) := by ring
    linarith
  have hCp : C + 1 ≤ p := by
    have : (C + 1) * 4 ≤ (C + 1) * ((A + 1) * (B + 1)) :=
      mul_le_mul_of_nonneg_left h4AB (by linarith)
    have e : (C + 1) * ((A + 1) * (B + 1)) = (A + 1) * ((B + 1) * (C + 1)) := by ring
    linarith
  have hT2p : T ≤ 2 * p := by
    have e : (A + 1) * (B + 1) * (C + 1) = (A + 1) * ((B + 1) * (C + 1)) := by ring
    rw [hT, e]; linarith
  have hT0 : 0 < T := by rw [hT]; positivity
  have hT2 : T ≤ p ^ 2 := le_trans hT2p (ztwo_mul_le_sq (by linarith))
  obtain ⟨hGX1, hGX, hFX0, hFX⟩ := blk p p A X FX hp le_rfl hA hAp hX0 hXe hXu
  obtain ⟨hGY1, hGY, hFY0, hFY⟩ := blk p q B Y FY hp hpq.le hB hBp hY0 hYe hYu
  obtain ⟨hGZ1, hGZ, hFZ0, hFZ⟩ := blk p r C Z FZ hp (by linarith) hC hCp hZ0 hZe hZu
  have hq4 : q ≤ p ^ 4 := by
    have h1 : T * (p - 1) ^ 2 ≤ 2 * p * p ^ 2 :=
      mul_le_mul hT2p (le_trans (zsq_pred_le hp1) le_rfl) (sq_nonneg _) (by linarith)
    have h2 : 6 * p ^ 3 ≤ p ^ 4 := by
      have : p ^ 4 = p * p ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : 3 * (2 * p * p ^ 2) = 6 * p ^ 3 := by ring
    linarith
  have hq8 : q ^ 2 ≤ p ^ 8 := by
    have : q ^ 2 ≤ (p ^ 4) ^ 2 := pow_le_pow_left₀ (by linarith) hq4 2
    calc q ^ 2 ≤ (p ^ 4) ^ 2 := this
      _ = p ^ 8 := by ring
  have hGX3 : (A + 1) * (p - 1) ^ 2 + A * (p - 1) - 1 ≤ p ^ 3 := by
    calc _ ≤ p * p ^ 2 := hGX
      _ = p ^ 3 := by ring
  have hGY9 : (B + 1) * (q - 1) ^ 2 + B * (q - 1) - 1 ≤ p ^ 9 := by
    calc _ ≤ p * q ^ 2 := hGY
      _ ≤ p * p ^ 8 := mul_le_mul_of_nonneg_left hq8 hp0
      _ = p ^ 9 := by ring
  have hGX9 : (A + 1) * (p - 1) ^ 2 + A * (p - 1) - 1 ≤ p ^ 9 := pw_mono 9 hp1 hGX3 (by norm_num)
  have hXc : (p - 1) ^ 2 * FX = X * ((A + 1) * (p - 1) ^ 2 + A * (p - 1) - 1) + 1 := hXe
  rcases hreg with hra | hrb
  · -- regime A: `r ≤ p^12`
    have hr12 : r ≤ p ^ 12 := by
      have e : 2 * C * (A + 1) * (B + 1) * (p - 1) * p * (q - 1) * q =
          (2 * (C * (A + 1) * (B + 1))) * ((p - 1) * p) * ((q - 1) * q) := by ring
      have f1 : 2 * (C * (A + 1) * (B + 1)) ≤ p ^ 2 := by
        have e : (A + 1) * ((B + 1) * (C + 1)) = C * (A + 1) * (B + 1) + (A + 1) * (B + 1) := by
          ring
        have : 0 ≤ (A + 1) * (B + 1) := by positivity
        have : 6 * p ≤ p ^ 2 := zsix_mul_le_sq (by linarith) le_rfl
        linarith
      have f2 : (p - 1) * p ≤ p ^ 2 := zpred_mul_le hp1
      have f3 : (q - 1) * q ≤ p ^ 8 := le_trans (zpred_mul_le (by linarith)) hq8
      have g1 := pw_mul hp0 f1 (mul_nonneg (by linarith) hp0) f2
      have g2 := pw_mul hp0 g1 (mul_nonneg (by linarith) (by linarith)) f3
      rw [e] at hra; exact le_trans hra g2
    have hGZ25 : (C + 1) * (r - 1) ^ 2 + C * (r - 1) - 1 ≤ p ^ 25 := by
      have : r ^ 2 ≤ (p ^ 12) ^ 2 := pow_le_pow_left₀ (by linarith) hr12 2
      calc _ ≤ p * r ^ 2 := hGZ
        _ ≤ p * (p ^ 12) ^ 2 := mul_le_mul_of_nonneg_left this hp0
        _ = p ^ 25 := by ring
    exact finishA' X Y Z FX FY FZ _ _ _ (p - 1) (q - 1) (r - 1) T p hXe hYe hZe hfix hp hX0 hY0
      hZ0 hFX0 hFY0 hFZ0 hFX hFY hFZ (by linarith) (by linarith) (by linarith)
      (pw_mono 25 hp1 hGX3 (by norm_num)) (pw_mono 25 hp1 hGY9 (by norm_num)) hGZ25
  · -- regime B: one of `X, Y` is `≤ p^11`
    have hC0 : (0 : ℤ) ≤ C := by linarith
    have h6 : 6 * (C + 1) ≤ p ^ 2 := zsix_mul_le_sq (by linarith) hCp
    rcases regB_split X Y _ _ C hX0 hY0 hGX1 hGY1 hC0 hrb with hx | hy
    · have hX11 : X ≤ p ^ 11 := le_trans hx (pw_mul hp0 h6 (by linarith) hGY9)
      exact finishB X Y Z FX FY FZ _ _ _ (p - 1) (q - 1) (r - 1) T p r C F' hXe hYe hZe hfix hp
        hX0 hY0 hZ0 hFX0 hFY0 hFZ0 hFX hFY hFZ (by linarith) (by linarith) (by linarith)
        hGX9 hGY9 hGZ hX11 (le_trans (zsq_pred_le (by linarith)) hq8) hT0 hT2 hC0 hCp hZs hF'0 hZu'
        (by linarith) hrZ
    · have hY11 : Y ≤ p ^ 11 :=
        le_trans hy (pw_mono 11 hp1 (pw_mul hp0 h6 (by linarith) hGX3) (by norm_num))
      obtain ⟨b1, b2, b3⟩ := finishB Y X Z FY FX FZ _ _ _ (q - 1) (p - 1) (r - 1) T p r C F' hYe
        hXe hZe (by linear_combination hfix) hp hY0 hX0 hZ0 hFY0 hFX0 hFZ0 hFY hFX hFZ
        (by linarith) (by linarith) (by linarith) hGY9 hGX9 hGZ hY11
        (le_trans (zsq_pred_le hp1) (pw_mono 8 hp1 (le_refl (p ^ 2)) (by norm_num)))
        hT0 hT2 hC0 hCp hZs hF'0 hZu' (by linarith) hrZ
      exact ⟨b2, b1, b3⟩
/-- **Exponent bound.** An `ω(n) = 3` fixed point with primes `434 ≤ p < q < r` and
`τ(n) ≤ 2(p-1)` has every exponent `≤ 160`. -/
theorem exp_nat {n p q r : ℕ} (hn : 1 < n) (hfix : a n = n)
    (hpf : n.primeFactors = {p, q, r}) (hpq : p < q) (hqr : q < r) (hp : 434 ≤ p)
    (hτ : n.divisors.card ≤ 2 * (p - 1)) :
    n.factorization p ≤ 160 ∧ n.factorization q ≤ 160 ∧ n.factorization r ≤ 160 := by
  obtain ⟨hn3, hτ3, hF3, ha1, hb1, hc1, pp, qp, rp⟩ := decomp3 hn hfix hpf hpq hqr
  set A := n.factorization p with hA
  set B := n.factorization q with hB
  set C := n.factorization r with hC
  have h2p : 2 ≤ p := pp.two_le
  have h2q : 2 ≤ q := qp.two_le
  have h2r : 2 ≤ r := rp.two_le
  obtain ⟨hXe, hXu, hXl, -, -, -⟩ := S_facts p A h2p ha1
  obtain ⟨hYe, hYu, hYl, -, -, -⟩ := S_facts q B h2q hb1
  obtain ⟨hZe, hZu, hZl, hZs, hZ0', hZu'⟩ := S_facts r C h2r hc1
  have hfixZ : (↑(∑ j ∈ range (A + 1), (j + 1) * p ^ j) : ℤ) *
      ↑(∑ j ∈ range (B + 1), (j + 1) * q ^ j) * ↑(∑ j ∈ range (C + 1), (j + 1) * r ^ j) =
      (((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) + 1) * (p : ℤ) ^ A * (q : ℤ) ^ B *
        (r : ℤ) ^ C := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hF3
    rw [hτ3] at this; rw [hn3] at this
    push_cast at this ⊢
    linear_combination this
  have hp' : (434 : ℤ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℤ) < q := by exact_mod_cast hpq
  have hqr' : (q : ℤ) < r := by exact_mod_cast hqr
  have hτZ : ((A : ℤ) + 1) * (((B : ℤ) + 1) * ((C : ℤ) + 1)) ≤ 2 * ((p : ℤ) - 1) := by
    have : (n.divisors.card : ℤ) ≤ 2 * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hτ
    rw [hτ3] at this; push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this; linarith
  have hXa : (A : ℤ) = 1 ∧ (p : ℤ) ^ A = p ∨ 2 ≤ (A : ℤ) ∧ (p : ℤ) ^ 2 ≤ (p : ℤ) ^ A := by
    rcases Nat.lt_or_ge A 2 with h | h
    · left; have : A = 1 := by omega
      rw [this]; simp
    · right; exact ⟨by exact_mod_cast h, pow_le_pow_right₀ (by omega) h⟩
  have hmid := mid_core (p : ℤ) q r A B C ((p : ℤ) ^ A) ((q : ℤ) ^ B) ((r : ℤ) ^ C) _ _ _
    (((B : ℤ) + 1) * ((C : ℤ) + 1)) (((A : ℤ) + 1) * (((B : ℤ) + 1) * ((C : ℤ) + 1)) + 1)
    ((p : ℤ) - 1) rfl rfl rfl hp' hpq' hqr' (by exact_mod_cast ha1) (by exact_mod_cast hb1)
    (by exact_mod_cast hc1) (by positivity) (by positivity) (by positivity) hXe hYl hZl
    (by linarith) (by linarith) (by linear_combination hfixZ) hτZ hXa
  have hreg := regime_core (p : ℤ) q r A B C ((p : ℤ) ^ A) ((q : ℤ) ^ B) ((r : ℤ) ^ C) _ _ _ _
    (((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) + 1) ((p : ℤ) - 1) ((q : ℤ) - 1)
    (by linarith) (by linarith) (by exact_mod_cast h2r)
    (by exact_mod_cast ha1) (by exact_mod_cast hb1) (by exact_mod_cast hc1)
    (by positivity) (by positivity) (by positivity) hXe hYe (by linarith) (by linarith)
    hZs hZ0' hZu' hfixZ
  have hrZ : (r : ℤ) ≤ (r : ℤ) ^ C := le_self_pow₀ (by exact_mod_cast rp.one_lt.le) (by omega)
  obtain ⟨bX, bY, bZ⟩ := bounds_core (p : ℤ) q r A B C ((p : ℤ) ^ A) ((q : ℤ) ^ B) ((r : ℤ) ^ C)
    _ _ _ _ (((A : ℤ) + 1) * ((B : ℤ) + 1) * ((C : ℤ) + 1) + 1) hp' hpq' hqr'
    (by exact_mod_cast ha1) (by exact_mod_cast hb1) (by exact_mod_cast hc1)
    (by positivity) (by positivity) (by positivity) hrZ rfl hτZ hXe hYe hZe hXu hYu hZu hZs hZ0'
    hZu' hfixZ (lt_of_lt_of_eq hmid (by ring)) hreg
  have nX : p ^ A ≤ p ^ 160 := by exact_mod_cast bX
  have nY : q ^ B ≤ p ^ 160 := by exact_mod_cast bY
  have nZ : r ^ C ≤ p ^ 160 := by exact_mod_cast bZ
  have hpY : p ^ B ≤ p ^ 160 := le_trans (Nat.pow_le_pow_left hpq.le B) nY
  have hpZ : p ^ C ≤ p ^ 160 := le_trans (Nat.pow_le_pow_left (by omega) C) nZ
  exact ⟨(Nat.pow_le_pow_iff_right (by omega)).1 nX, (Nat.pow_le_pow_iff_right (by omega)).1 hpY,
    (Nat.pow_le_pow_iff_right (by omega)).1 hpZ⟩

/-- The leaf's hypotheses; primes `p = n.minFac < q < r`, every exponent `≤ 160`,
`q < 3(τ+1)(p-1)^2`, and `r ≤ 2C(A+1)(B+1)(p-1)p(q-1)q` (`A, B, C` the exponents of `p, q, r`). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  n.primeFactors.card = 3 → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card = 1 →
  (∃ q r : ℕ, n.minFac < q ∧ q < r ∧ n.primeFactors = {n.minFac, q, r} ∧
    n.factorization n.minFac ≤ 160 ∧ n.factorization q ≤ 160 ∧ n.factorization r ≤ 160 ∧
    q < 3 * (n.divisors.card + 1) * (n.minFac - 1) ^ 2 ∧
    r ≤ 2 * n.factorization r * (n.factorization n.minFac + 1) * (n.factorization q + 1) *
      (n.minFac - 1) * n.minFac * (q - 1) * q) →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- The leaf's hypotheses; primes `p = n.minFac < q < r`, every exponent `≤ 160`,
`q < 3(τ+1)(p-1)^2`, and `p^A q^B < 2(C+1)(p^A G_p + q^B G_q + 1)` with
`G_s = (e+1)(s-1)^2 + e(s-1) - 1`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  n.primeFactors.card = 3 → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card = 1 →
  (∃ q r : ℕ, n.minFac < q ∧ q < r ∧ n.primeFactors = {n.minFac, q, r} ∧
    n.factorization n.minFac ≤ 160 ∧ n.factorization q ≤ 160 ∧ n.factorization r ≤ 160 ∧
    q < 3 * (n.divisors.card + 1) * (n.minFac - 1) ^ 2 ∧
    n.minFac ^ n.factorization n.minFac * q ^ n.factorization q < 2 * (n.factorization r + 1) *
      (n.minFac ^ n.factorization n.minFac * ((n.factorization n.minFac + 1) * (n.minFac - 1) ^ 2 +
          n.factorization n.minFac * (n.minFac - 1) - 1) +
        q ^ n.factorization q * ((n.factorization q + 1) * (q - 1) ^ 2 +
          n.factorization q * (q - 1) - 1) + 1)) →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hmin hd hle h3 hτ hb ho hev hx
  by_cases hfix : a n = n
  · obtain ⟨q, r, hpq, hqr, hpf⟩ := three_primes hn h3
    obtain ⟨hmid, hreg⟩ := regime_nat hn hfix hpf hpq hqr (by omega) hd
    obtain ⟨eA, eB, eC⟩ := exp_nat hn hfix hpf hpq hqr (by omega) hd
    rcases hreg with h | h
    · exact h1 n hn hmin hd hle h3 hτ hb ho hev hx ⟨q, r, hpq, hqr, hpf, eA, eB, eC, hmid, h⟩
    · exact h2 n hn hmin hd hle h3 hτ hb ho hev hx ⟨q, r, hpq, hqr, hpf, eA, eB, eC, hmid, h⟩
  · exact Or.inl hfix

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
