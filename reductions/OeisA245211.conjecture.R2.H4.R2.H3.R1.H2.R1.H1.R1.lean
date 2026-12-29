import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R2.H4.R2.H3.R1.H2.R1.H1 (`ω(n) = k ∈ [4, 304]`, `n` bounded, not
squarefree, `n` not a perfect square, every prime `≥ 3·2^(k-2)`, size condition). Removes every
`n` with an exponent `≡ 2` or `3 (mod 4)`.

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`. Here `n` is
odd. For odd `p`, `F(p^e) ≡ (e+1)(e+2)/2 (mod 2)`, so `F(n)` is odd iff every exponent is
`≡ 0, 1 (mod 4)`, while `(τ+1) n` is odd iff `τ` is even. As `n` is not a square, some exponent is
odd and `τ` is even; so every exponent is `≡ 0, 1 (mod 4)`. The children split on whether some
exponent is `≡ 0 (mod 4)` (H1) or every exponent is `≡ 1 (mod 4)` (H2). No size limit is used.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1_H1_R1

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

theorem prod_mod4 (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i % 2 = 0) :
    (∏ i ∈ s, (f i + 1)) % 4 = 3 ^ (s.filter (fun i => f i % 4 = 2)).card % 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hj2 := hf j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.filter_insert]
    split_ifs with h
    · have hnot : j ∉ s.filter (fun i => f i % 4 = 2) := fun hm => hj (Finset.mem_filter.1 hm).1
      rw [Finset.card_insert_of_notMem hnot, pow_succ, Nat.mul_mod, ih',
        Nat.mul_mod (3 ^ (s.filter (fun i => f i % 4 = 2)).card) 3]
      have h3 : (f j + 1) % 4 = 3 := by omega
      rw [h3]
      generalize 3 ^ (s.filter (fun i => f i % 4 = 2)).card = Q
      omega
    · have h1 : (f j + 1) % 4 = 1 := by omega
      rw [Nat.mul_mod, ih', h1]
      generalize 3 ^ (s.filter (fun i => f i % 4 = 2)).card = Q
      omega

/-- Odd fixed point with all exponents even: the number of exponents `≡ 2 (mod 4)` is odd. -/
theorem count_odd {n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) (hfix : a n = n)
    (hev : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) :
    (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 2 = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hpar := parity_fix hn hodd hfix
  have hsP : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsO : ∀ p ∈ n.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rcases (hsP p hp).eq_two_or_odd with h2 | h2
    · subst h2; omega
    · exact h2
  have hrep : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hG : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), (j + 1) * p ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod n.primeFactors n.factorization hsP]
    exact Finset.prod_congr rfl (fun p hp => full_prime_pow (hsP p hp))
  have hm := moment_eq hn0
  rw [hfix] at hm
  have hτ4 : n.divisors.card % 4 =
      3 ^ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 4 := by
    rw [Nat.card_divisors hn0]
    exact prod_mod4 _ _ hev
  have hdiv : 2 ^ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card ∣
      ∑ d ∈ n.divisors, d * d.divisors.card := by
    rw [hG, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p => n.factorization p % 4 = 2)]
    apply Dvd.dvd.mul_right
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    exact even_iff_two_dvd.1 ((sum_parity (hsO p hp'.1) (n.factorization p)).2 (by omega))
  by_contra hc
  obtain ⟨c, hcdef⟩ : ∃ c, c = (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card :=
    ⟨_, rfl⟩
  rw [← hcdef] at hτ4 hdiv hc
  have h3 : 3 ^ c % 4 = 1 := by
    obtain ⟨m, hm'⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
    rw [hm', pow_mul, Nat.pow_mod]
    norm_num
  have hτ1 : n.divisors.card % 4 = 1 := by omega
  -- c ≠ 0: τ is odd, so some exponent is ≡ 2 (mod 4)
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨p, hp, hp2⟩ := hpar.1 (by omega)
    have hpe := hev p hp
    have hmem : p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) :=
      Finset.mem_filter.2 ⟨hp, by omega⟩
    have hpos := Finset.card_pos.2 ⟨p, hmem⟩
    rw [← hcdef] at hpos
    omega
  have h22 : 2 ^ 2 ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
  have h4 : 4 ∣ ∑ d ∈ n.divisors, d * d.divisors.card := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    exact dvd_trans h22 hdiv
  rw [hm] at h4
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hmod : (n + n * n.divisors.card) % 4 = 2 := by
    rw [show n + n * n.divisors.card = n * (n.divisors.card + 1) by ring, Nat.mul_mod,
      show (n.divisors.card + 1) % 4 = 2 by omega]
    rcases hn4 with h | h <;> simp [h]
  generalize n + n * n.divisors.card = X at h4 hmod
  omega

theorem sq_even {n : ℕ} (hn : n ≠ 0) (h : IsSquare n) :
    ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0 := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  intro p _
  rw [Nat.factorization_mul hm hm, Finsupp.add_apply]
  omega

theorem odd_of_three_le {n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, 3 ≤ p) : n % 2 = 1 := by
  by_contra hc
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, by omega, hn⟩
  have := h 2 h2
  omega

theorem sq_of_even {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) : IsSquare n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add]
  congr 1
  have := h p hp
  omega

/-- `τ(n)` even, every exponent `≡ 0, 1 (mod 4)`, and some exponent `≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → ¬ IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      n.divisors.card % 2 = 0 → (∀ p ∈ n.primeFactors, n.factorization p % 4 < 2) →
      (∃ p ∈ n.primeFactors, n.factorization p % 4 = 0) →
      a n ≠ n

/-- `τ(n)` even and every exponent `≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → ¬ IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      n.divisors.card % 2 = 0 → (∀ p ∈ n.primeFactors, n.factorization p % 4 < 2) →
      (∀ p ∈ n.primeFactors, n.factorization p % 4 = 1) →
      a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hk1 hk2 n hn hcard hsf hsq hpr hsize hfix
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
  have hn1 : 1 < n := by
    by_contra h
    have h1' : n = 1 := by omega
    subst h1'
    simp at hcard
    omega
  have hodd : n % 2 = 1 := odd_of_three_le hn0 (fun p hp =>
    le_trans (by have := Nat.one_le_two_pow (n := k - 2); omega) (hpr p hp))
  have hpar := parity_fix hn1 hodd hfix
  have hτ : n.divisors.card % 2 = 0 := by
    by_contra hc
    exact hsq (sq_of_even hn0 (all_even_of_odd hn0 (by omega)))
  have hlt : ∀ p ∈ n.primeFactors, n.factorization p % 4 < 2 := fun p hp => by
    by_contra hc
    have := hpar.2 ⟨p, hp, by omega⟩
    omega
  by_cases h0 : ∃ p ∈ n.primeFactors, n.factorization p % 4 = 0
  · exact h1 k hk1 hk2 n hn hcard hsf hsq hpr hsize hτ hlt h0 hfix
  · push_neg at h0
    exact h2 k hk1 hk2 n hn hcard hsf hsq hpr hsize hτ hlt (fun p hp => by
      have := hlt p hp; have := h0 p hp; omega) hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1_H1_R1
