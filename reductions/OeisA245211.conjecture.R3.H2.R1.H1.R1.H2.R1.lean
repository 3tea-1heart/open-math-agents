import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H2 (`ω(n) ≥ 4`, least prime `p₀ > 433`,
`τ(n) ≤ 2(p₀ - 1)`, `n ≤ p₀^(τ(n)-1)`). Removes **every `n` with `p₀ > ω(n) (τ(n) + 1)`**: what
is left has `τ(n) < p₀ ≤ ω(n)(τ(n) + 1)` (H1) or `p₀ ≤ τ(n)` (H2).

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`.
For a prime power, `(p-1)² F(p^e) = p^e ((e+1)(p-1)² + e(p-1) - 1) + 1`, so
`(p-1) F(p^e) < (e+1) p^e · p`. Multiplying over the `k = ω(n)` primes gives
`(τ + 1) ∏ (p - 1) < τ ∏ p`. But if every `p - 1 ≥ M = k(τ+1)`, induction on the primes
(`(M-j-1)(A+1) ≤ (M-j)A` for `A ≥ M`) gives `(M - k) ∏ p ≤ M ∏ (p - 1)`, i.e.
`τ ∏ p ≤ (τ+1) ∏ (p-1)`. Every prime is at least `p₀`, so `p₀ > k(τ+1)` is impossible.
No size limit on the primes or the exponents is used.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1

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

/-- Least prime `p₀ ≥ ω(n) (τ(n) + 1) + 1`: no fixed point. -/
theorem big_omega {n : ℕ} (hn : 1 < n)
    (hbig : n.primeFactors.card * (n.divisors.card + 1) + 1 ≤ n.minFac) : a n ≠ n := by
  intro hf
  have hn0 : n ≠ 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs ▸ hp)
  have hrep : n = ∏ p ∈ s, p ^ v p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, hv]
  have hτ : n.divisors.card = ∏ p ∈ s, (v p + 1) := by
    rw [Nat.card_divisors hn0, hs, hv]
  have hm := moment_eq hn0
  rw [hf] at hm
  have hG : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ p ∈ s, ∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod s v hsP]
    exact Finset.prod_congr rfl (fun p hp => full_prime_pow (hsP p hp))
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = n.divisors.card := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = s.card := ⟨_, rfl⟩
  rw [← hs, ← hτd, ← hk] at hbig
  have hk1 : 1 ≤ k := by
    rw [hk, hs]
    exact Finset.card_pos.mpr ⟨n.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩⟩
  -- each prime is large, each exponent positive
  have hlarge : ∀ p ∈ s, k * (τ + 1) + 1 ≤ p := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors (hs ▸ hp)
    exact le_trans hbig (Nat.minFac_le_of_dvd (hsP p hp).two_le hpd)
  have hvpos : ∀ p ∈ s, 1 ≤ v p := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors (hs ▸ hp)
    rw [hv]; exact (hsP p hp).factorization_pos_of_dvd hn0 hpd
  -- integer form of the fixed-point identity
  have hidN : (∏ p ∈ s, ∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j) = (τ + 1) * n := by
    rw [← hG, hm, ← hτd]; ring
  have hidZ : (∏ p ∈ s, ((∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j : ℕ) : ℤ)) =
      ((τ : ℤ) + 1) * ∏ p ∈ s, (p : ℤ) ^ v p := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hidN
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [this]
    conv_lhs => rw [hrep]
    push_cast; ring
  -- per-prime strict bound
  have hu : ∀ p ∈ s, ((p : ℤ) - 1) * ((∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j : ℕ) : ℤ) <
      (p : ℤ) ^ v p * (((v p : ℤ) + 1) * p) := by
    intro p hp
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (hsP p hp).two_le
    have hU : (2 : ℤ) ≤ (p : ℤ) ^ v p := by
      have : (p : ℤ) ≤ (p : ℤ) ^ v p := by
        calc (p : ℤ) = (p : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℤ) ^ v p := pow_le_pow_right₀ (by linarith) (hvpos p hp)
      linarith
    have h := f_upper (p : ℤ) (v p) ((p : ℤ) ^ v p) _ hp2 hU (sum_closed p (v p))
    have hU0 : (0 : ℤ) ≤ (p : ℤ) ^ v p := by positivity
    have : (p : ℤ) ^ v p * (((v p : ℤ) + 1) * ((p : ℤ) - 1) + v p) ≤
        (p : ℤ) ^ v p * (((v p : ℤ) + 1) * p) :=
      mul_le_mul_of_nonneg_left (by linarith) hU0
    linarith
  have hpos : ∀ p ∈ s, 0 < ((p : ℤ) - 1) * ((∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j : ℕ) : ℤ) := by
    intro p hp
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (hsP p hp).two_le
    have hF : (1 : ℤ) ≤ ((∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j : ℕ) : ℤ) := by
      obtain ⟨M, hM⟩ := sum_mod p (v p)
      rw [hM]; push_cast; nlinarith [(Nat.cast_nonneg (p * M) : (0:ℤ) ≤ ((p * M : ℕ) : ℤ))]
    nlinarith
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hlt := Finset.prod_lt_prod_of_nonempty hpos hu hne
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hidZ] at hlt
  have hτZ : ((τ : ℕ) : ℤ) = ∏ p ∈ s, ((v p : ℤ) + 1) := by
    rw [hτd, hτ]; push_cast; rfl
  rw [← hτZ] at hlt
  obtain ⟨PU, hPU⟩ : ∃ X : ℤ, X = ∏ p ∈ s, (p : ℤ) ^ v p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ X : ℤ, X = ∏ p ∈ s, ((p : ℤ) - 1) := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ X : ℤ, X = ∏ p ∈ s, (p : ℤ) := ⟨_, rfl⟩
  rw [← hPU, ← hPA, ← hPP] at hlt
  have hPU0 : 0 < PU := by
    rw [hPU]; exact Finset.prod_pos (fun p hp => by
      have : (0 : ℤ) < p := by exact_mod_cast (hsP p hp).pos
      positivity)
  have hcore : ((τ : ℤ) + 1) * PA < (τ : ℤ) * PP := by
    have : (((τ : ℤ) + 1) * PA) * PU < ((τ : ℤ) * PP) * PU := by
      have e1 : PA * (((τ : ℤ) + 1) * PU) = (((τ : ℤ) + 1) * PA) * PU := by ring
      have e2 : PU * ((τ : ℤ) * PP) = ((τ : ℤ) * PP) * PU := by ring
      rw [← e1, ← e2]; exact hlt
    exact lt_of_mul_lt_mul_right this hPU0.le
  -- the key product bound with M = k (τ + 1)
  have hkey := key_prod s (fun p => (p : ℤ) - 1) ((k : ℤ) * ((τ : ℤ) + 1)) (by positivity)
    (fun p hp => by
      have := hlarge p hp
      have : ((k * (τ + 1) + 1 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast this
      push_cast at this; linarith)
  simp only [sub_add_cancel] at hkey
  rw [← hPA, ← hPP, ← hk] at hkey
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk1
  have : (k : ℤ) * ((τ : ℤ) * PP) ≤ (k : ℤ) * (((τ : ℤ) + 1) * PA) := by
    have e : ((k : ℤ) * ((τ : ℤ) + 1) - k) * PP = (k : ℤ) * ((τ : ℤ) * PP) := by ring
    have e' : (k : ℤ) * ((τ : ℤ) + 1) * PA = (k : ℤ) * (((τ : ℤ) + 1) * PA) := by ring
    rw [← e, ← e']; exact hkey
  have := le_of_mul_le_mul_left this hk0
  linarith

/-- `ω(n) ≥ 4`, `τ(n) < p₀ ≤ ω(n)(τ(n) + 1)`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.primeFactors.card * (n.divisors.card + 1) →
  n.divisors.card < n.minFac →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- `ω(n) ≥ 4`, `p₀ ≤ τ(n)`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hmin hd hle h4
  by_cases hs : n.minFac ≤ n.primeFactors.card * (n.divisors.card + 1)
  · by_cases ht : n.divisors.card < n.minFac
    · exact h1 n hn hmin hd hle h4 hs ht
    · exact h2 n hn hmin hd hle h4 (by omega)
  · left
    exact big_omega hn (by omega)

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1
