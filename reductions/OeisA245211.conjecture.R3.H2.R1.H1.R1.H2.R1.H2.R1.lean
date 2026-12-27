import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H2.R1.H2 (`ω(n) ≥ 4`, least prime `p₀ > 433`,
`τ(n) ≤ 2(p₀ - 1)`, `n ≤ p₀^(τ(n)-1)`, `p₀ ≤ τ(n)`). Proves two facts about every fixed point and
passes them on; the children split on the parity of `τ(n)`.

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`.

* **Per-prime bound.** For `p^e ∥ n` and `m = n / p^e > 1`:
  `F(p^e) ≥ (e+1) p^e + e p^(e-1)` and `F(m) ≥ m τ(m) + 1`, while
  `F(p^e) F(m) = ((e+1) τ(m) + 1) p^e m`. This forces `p > e τ(m)`, i.e. `e τ(n) < (e+1) p`.
  At the least prime it removes every `n` with `(e₀+1) p₀ ≤ e₀ τ(n)` (e.g. `p₀ ≤ 2τ/3` when `e₀ = 2`).
* **Parity.** `n` is odd, and `F(p^e) ≡ (e+1)(e+2)/2 (mod 2)` for odd `p`. So `F(n)` is odd iff
  every exponent is `≡ 0, 1 (mod 4)`, and `(τ+1) n` is odd iff `τ` is even. Hence `τ(n)` is even
  and every exponent is `≡ 0, 1 (mod 4)` (H1), or `τ(n)` is odd, every exponent is even and one is
  `≡ 2 (mod 4)` (H2). Every `n` with an exponent `≡ 3 (mod 4)`, or with all exponents `≡ 0 (mod 4)`,
  or with an exponent `≡ 2 (mod 4)` next to an odd one, is removed.

Neither argument uses a size limit on the primes or the exponents.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1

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


theorem sum_lower (p k : ℕ) :
    (k + 2) * (p ^ k * p) + (k + 1) * p ^ k ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * p ^ j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
  have := Nat.zero_le (∑ j ∈ Finset.range k, (j + 1) * p ^ j)
  linarith

theorem sum_gt_self {m : ℕ} (hm : 1 < m) :
    m * m.divisors.card + 1 ≤ ∑ d ∈ m.divisors, d * d.divisors.card := by
  rw [moment_eq (by omega)]
  have h1 : (1 : ℕ) ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
  have : 1 * (1 : ℕ).divisors.card ≤ a m := by
    unfold a
    exact Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun _ _ => Nat.zero_le _) h1
  simp at this
  omega

/-- For a fixed point and a prime `p` with `p^e ∥ n`, `n ≠ p^e`: `e τ(n) < (e+1) p`. -/
theorem prime_bound {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hm : 1 < n / p ^ n.factorization p) (hfix : a n = n) :
    n.factorization p * n.divisors.card < (n.factorization p + 1) * p := by
  have hn0 : n ≠ 0 := by omega
  have he1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).1 hpn
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn0).pow_left _
  have hnm : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 := ⟨n.factorization p - 1, by omega⟩
  set m := n / p ^ n.factorization p with hmdef
  rw [hk] at hcop hnm ⊢
  set t := m.divisors.card with ht
  have hτ : n.divisors.card = (k + 2) * t := by
    rw [← hnm, Nat.Coprime.card_divisors_mul hcop, card_pow hp]
  have hS : (∑ d ∈ n.divisors, d * d.divisors.card) = n * ((k + 2) * t + 1) := by
    rw [moment_eq hn0, hfix, hτ]; ring
  rw [← hnm, full_mul hcop, full_prime_pow hp] at hS
  rw [hτ]
  set X := ∑ j ∈ Finset.range (k + 1 + 1), (j + 1) * p ^ j with hX
  set Y := ∑ d ∈ m.divisors, d * d.divisors.card with hY
  have hXl := sum_lower p k
  have hYl : m * t + 1 ≤ Y := sum_gt_self hm
  have hPpos : 0 < p ^ k := pow_pos hp.pos k
  have hm0 : 0 < m := by omega
  rw [pow_succ] at hS
  suffices hlt : (k + 1) * t < p by
    have h4 : (k + 1) * t + 1 ≤ p := hlt
    have h5 := Nat.mul_le_mul_left (k + 2) h4
    have e : (k + 1) * ((k + 2) * t) = (k + 2) * ((k + 1) * t) := by ring
    rw [e]; linarith
  by_contra hcon
  push_neg at hcon
  have h1 : ((k + 2) * (p ^ k * p) + (k + 1) * p ^ k) * (m * t + 1) ≤ X * Y :=
    Nat.mul_le_mul hXl hYl
  have h2 : p ^ k * m * p ≤ p ^ k * m * ((k + 1) * t) := Nat.mul_le_mul_left _ hcon
  have h3 : 0 < (k + 2) * (p ^ k * p) + (k + 1) * p ^ k := by positivity
  rw [hS] at h1
  linarith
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

theorem gauss_mod (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (j + 1)) % 2 = if e % 4 < 2 then 1 else 0 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases Nat.lt_or_ge e 4 with h | h
    · interval_cases e <;> simp [Finset.sum_range_succ]
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 4 := ⟨e - 4, by omega⟩
      have hf := ih f (by omega)
      rw [show f + 4 + 1 = f + 1 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      generalize (∑ j ∈ Finset.range (f + 1), (j + 1)) = A at hf ⊢
      split_ifs at hf ⊢ <;> omega

theorem odd_sum_mod {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (j + 1) * p ^ j) % 2 =
      (∑ j ∈ Finset.range (e + 1), (j + 1)) % 2 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => j + 1)]
    have hpow : p ^ (k + 1) % 2 = 1 := by rw [Nat.pow_mod, hp]; simp
    have hterm : ((k + 1 + 1) * p ^ (k + 1)) % 2 = (k + 1 + 1) % 2 := by
      rw [Nat.mul_mod, hpow, mul_one, Nat.mod_mod]
    generalize (∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j) = A at ih ⊢
    generalize (∑ j ∈ Finset.range (k + 1), (j + 1)) = B at ih ⊢
    generalize ((k + 1 + 1) * p ^ (k + 1)) = C at hterm ⊢
    omega

theorem sum_parity {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    Even (∑ j ∈ Finset.range (e + 1), (j + 1) * p ^ j) ↔ 2 ≤ e % 4 := by
  rw [Nat.even_iff, odd_sum_mod hp, gauss_mod]
  by_cases h : e % 4 < 2
  · rw [if_pos h]
    constructor <;> intro hh <;> omega
  · rw [if_neg h]
    constructor <;> intro hh <;> omega

theorem even_prod_iff (s : Finset ℕ) (f : ℕ → ℕ) :
    Even (∏ i ∈ s, f i) ↔ ∃ i ∈ s, Even (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, Nat.even_mul, ih, Finset.mem_insert, exists_eq_or_imp]

/-- Parity of a fixed point: for odd `n`, `τ(n)` is odd iff some exponent is `≡ 2, 3 (mod 4)`. -/
theorem parity_fix {n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) (hfix : a n = n) :
    (n.divisors.card % 2 = 1 ↔ ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p % 4) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs ▸ hp)
  have hsO : ∀ p ∈ s, p % 2 = 1 := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors (hs ▸ hp)
    rcases (hsP p hp).eq_two_or_odd with h2 | h2
    · subst h2; omega
    · exact h2
  have hrep : n = ∏ p ∈ s, p ^ v p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, hv]
  have hm := moment_eq hn0
  rw [hfix] at hm
  have hG : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ p ∈ s, ∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod s v hsP]
    exact Finset.prod_congr rfl (fun p hp => full_prime_pow (hsP p hp))
  have key : (∑ d ∈ n.divisors, d * d.divisors.card) % 2 = 0 ↔ ∃ p ∈ s, 2 ≤ v p % 4 := by
    rw [hG, ← Nat.even_iff, even_prod_iff]
    exact exists_congr (fun p => and_congr_right (fun hp => sum_parity (hsO p hp) (v p)))
  have hpar : (∑ d ∈ n.divisors, d * d.divisors.card) % 2 = 0 ↔
      n.divisors.card % 2 = 1 := by
    rw [hm, show n + n * n.divisors.card = n * (1 + n.divisors.card) by ring, Nat.mul_mod, hodd,
      one_mul, Nat.mod_mod]
    omega
  rw [← hs, ← hv, ← hpar, key]

theorem odd_of_minFac {n : ℕ} (hmin : 2 < n.minFac) : n % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ n := by omega
  have := Nat.minFac_le_of_dvd (le_refl 2) h2
  omega

theorem all_even_of_odd {n : ℕ} (hn0 : n ≠ 0) (h : n.divisors.card % 2 = 1) :
    ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0 := by
  intro p hp
  rw [Nat.card_divisors hn0] at h
  by_contra hc
  have he : Even (∏ q ∈ n.primeFactors, (n.factorization q + 1)) :=
    (even_prod_iff _ _).2 ⟨p, hp, by rw [Nat.even_iff]; omega⟩
  rw [Nat.even_iff] at he
  omega

theorem not_prime_pow {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (h3 : 2 ≤ n.primeFactors.card) :
    1 < n / p ^ n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
  by_contra hc
  have h1 : n / p ^ n.factorization p = 1 := by omega
  have hnm : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  rw [h1, mul_one] at hnm
  rw [← hnm] at h3
  by_cases he : n.factorization p = 0
  · rw [he, pow_zero] at h3; simp at h3
  · rw [Nat.primeFactors_prime_pow he hp] at h3; simp at h3

/-- `ω(n) ≥ 4`, `p₀ ≤ τ(n)`, `e τ(n) < (e+1) p` for every `p^e ∥ n`; `τ(n)` even and every
exponent `≡ 0, 1 (mod 4)`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 0 → (∀ p ∈ n.primeFactors, n.factorization p % 4 < 2) →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- `ω(n) ≥ 4`, `p₀ ≤ τ(n)`, `e τ(n) < (e+1) p` for every `p^e ∥ n`; `τ(n)` odd, every
exponent even and one `≡ 2 (mod 4)`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmin hd hle h3 hτ
  by_cases hfix : a n = n
  · have hb : ∀ p ∈ n.primeFactors,
        n.factorization p * n.divisors.card < (n.factorization p + 1) * p := fun p hp =>
      prime_bound hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        (not_prime_pow hn (Nat.prime_of_mem_primeFactors hp) (by omega)) hfix
    have hpar := parity_fix hn (odd_of_minFac (by omega)) hfix
    by_cases ho : n.divisors.card % 2 = 1
    · obtain ⟨p, hp, hp2⟩ := hpar.1 ho
      have hev := all_even_of_odd (by omega) ho
      exact h2 n hn hmin hd hle h3 hτ hb ho hev ⟨p, hp, by have := hev p hp; omega⟩
    · exact h1 n hn hmin hd hle h3 hτ hb (by omega) (fun p hp => by
        by_contra hc
        exact ho (hpar.2 ⟨p, hp, by omega⟩))
  · exact Or.inl hfix

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1
