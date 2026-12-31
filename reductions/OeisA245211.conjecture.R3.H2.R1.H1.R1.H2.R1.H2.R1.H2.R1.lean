import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2 (`ω(n) ≥ 4`, least prime `p₀ > 433`,
`τ(n) ≤ 2(p₀ - 1)`, `n ≤ p₀^(τ(n)-1)`, `p₀ ≤ τ(n)`, `e τ(n) < (e+1) p` for every `p^e ∥ n`, `τ(n)` odd,
every exponent even and one `≡ 2 (mod 4)`). Proves a 2-adic identity for every fixed point and
splits on the number of exponents `≡ 2 (mod 4)`.

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`, and `n` is
odd.

* **2-adic valuation of a block.** For odd `x` and `S_m(x) = ∑_{j ≤ 2m} (j+1) x^j = F(x^(2m))`:
  `S_m(x) = Φ_(m+1)(x^2) + 2x(1+x) ∑_{i < m} (i+1) x^(2i)` with `Φ_M(y) = 1 + y + … + y^(M-1)`, and
  `Φ_(2K)(y) = (1+y) Φ_K(y^2)`, so `v₂ Φ_M(y) = v₂ M` for `y ≡ 1 (mod 4)`. Induction on `m` then
  gives **`v₂ F(p^(2m)) = v₂(m+1)` for every odd `p`**, independent of `p`.
* **Identity.** `F(n) = ∏_p F(p^(e_p))` and `(τ+1) n` has `v₂ = v₂(τ+1)`, so every fixed point
  satisfies **`∑_p v₂(e_p/2 + 1) = v₂(τ(n) + 1)`** (exponents `≡ 0 (mod 4)` contribute `0`).
  The number `c` of exponents `≡ 2 (mod 4)` is odd (`τ ≡ 3^c (mod 4)`).

Children: the identity holds and `c = 1` (H1: then the one exponent `e ≡ 2 (mod 4)` has
`v₂(e/2+1) = v₂(τ+1)`), or the identity holds and `c ≥ 3` is odd (H2).

Every `n` whose exponents violate the identity is removed (e.g. one exponent `≡ 2 (mod 8)` and all
others `≡ 0 (mod 4)`, since then `τ ≡ 3 (mod 4)` but `v₂(e/2 + 1) = 1`). No size limit is used.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

theorem phi_double (y K : ℕ) :
    (∑ i ∈ range (2 * K), y ^ i) = (1 + y) * ∑ i ∈ range K, (y ^ 2) ^ i := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem phi_parity (y M : ℕ) (hy : y % 2 = 1) : (∑ i ∈ range M, y ^ i) % 2 = M % 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hy, one_pow]
    omega

theorem two_pow_odd {a k o : ℕ} (ho : o % 2 = 1) (h : a = 2 ^ k * o) : padicValNat 2 a = k := by
  have ho0 : o ≠ 0 := by omega
  rw [h, padicValNat.mul (by positivity) ho0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

theorem pv_double {K : ℕ} (hK : K ≠ 0) : padicValNat 2 (2 * K) = padicValNat 2 K + 1 := by
  rw [padicValNat.mul (by norm_num) hK]
  simp [add_comm]

/-- `1 + y + … + y^(M-1) = 2^(v₂ M) · odd` for `y ≡ 1 (mod 4)`. -/
theorem phi_val (M : ℕ) (hM : M ≠ 0) : ∀ y : ℕ, y % 4 = 1 →
    ∃ o, o % 2 = 1 ∧ (∑ i ∈ range M, y ^ i) = 2 ^ padicValNat 2 M * o := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro y hy
    rcases Nat.even_or_odd M with ⟨K, hK⟩ | hodd
    · have hK0 : K ≠ 0 := by omega
      have hMK : M = 2 * K := by omega
      have hy2 : (y ^ 2) % 4 = 1 := by rw [Nat.pow_mod, hy]
      obtain ⟨o, ho, he⟩ := ih K (by omega) hK0 (y ^ 2) hy2
      obtain ⟨h, hh⟩ : ∃ h, 1 + y = 2 * h := ⟨(1 + y) / 2, by omega⟩
      have hh2 : h % 2 = 1 := by omega
      refine ⟨h * o, ?_, ?_⟩
      · rw [Nat.mul_mod, hh2, ho]
      · rw [hMK, phi_double, he, pv_double hK0, pow_succ, hh]; ring
    · refine ⟨∑ i ∈ range M, y ^ i, ?_, ?_⟩
      · rw [phi_parity y M (by omega)]; exact Nat.odd_iff.1 hodd
      · rw [padicValNat.eq_zero_of_not_dvd (by rcases hodd with ⟨t, ht⟩; omega)]; simp

theorem S_rec (x m : ℕ) :
    (∑ j ∈ range (2 * m + 1), (j + 1) * x ^ j) =
      (∑ i ∈ range (m + 1), (x ^ 2) ^ i) +
        2 * x * (1 + x) * ∑ i ∈ range m, (i + 1) * (x ^ 2) ^ i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => (x ^ 2) ^ i) (k + 1),
      sum_range_succ (fun i => (i + 1) * (x ^ 2) ^ i) k]
    ring

/-- **2-adic valuation.** For odd `x`, `F(x^(2m)) = ∑_{j ≤ 2m} (j+1) x^j = 2^(v₂(m+1)) · odd`. -/
theorem S_val (m : ℕ) : ∀ x : ℕ, x % 2 = 1 →
    ∃ o, o % 2 = 1 ∧
      (∑ j ∈ range (2 * m + 1), (j + 1) * x ^ j) = 2 ^ padicValNat 2 (m + 1) * o := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    have hx2 : (x ^ 2) % 4 = 1 := by
      have : x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases this with h | h <;> simp [Nat.pow_mod, h]
    rw [S_rec]
    rcases Nat.even_or_odd (m + 1) with ⟨K, hK⟩ | hodd
    · have hK0 : K ≠ 0 := by omega
      have hm : m = 2 * (K - 1) + 1 := by omega
      obtain ⟨o1, ho1, he1⟩ := ih (K - 1) (by omega) (x ^ 2) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at he1
      obtain ⟨o2, ho2, he2⟩ := phi_val (m + 1) (by omega) (x ^ 2) hx2
      have hS' : (∑ i ∈ range m, (i + 1) * (x ^ 2) ^ i) = 2 ^ padicValNat 2 K * o1 := by
        rw [hm]; exact he1
      have hv : padicValNat 2 (m + 1) = padicValNat 2 K + 1 := by
        rw [show m + 1 = 2 * K by omega, pv_double hK0]
      obtain ⟨c, hc⟩ : ∃ c, x * (1 + x) = 2 * c := by
        refine ⟨x * (1 + x) / 2, ?_⟩
        have : (x * (1 + x)) % 2 = 0 := by rw [Nat.mul_mod, Nat.add_mod, hx]
        omega
      refine ⟨o2 + 2 * (c * o1), by rw [Nat.add_mul_mod_self_left]; exact ho2, ?_⟩
      rw [he2, hS', hv, pow_succ]
      calc 2 ^ padicValNat 2 K * 2 * o2 + 2 * x * (1 + x) * (2 ^ padicValNat 2 K * o1)
          = 2 ^ padicValNat 2 K * 2 * o2 + 2 * (x * (1 + x)) * (2 ^ padicValNat 2 K * o1) := by
            ring
        _ = _ := by rw [hc]; ring
    · have hv : padicValNat 2 (m + 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by rcases hodd with ⟨t, ht⟩; omega)
      refine ⟨(∑ i ∈ range (m + 1), (x ^ 2) ^ i) +
        2 * x * (1 + x) * ∑ i ∈ range m, (i + 1) * (x ^ 2) ^ i, ?_, by rw [hv]; simp⟩
      have h1 := phi_parity (x ^ 2) (m + 1) (by omega)
      have h2 : (m + 1) % 2 = 1 := Nat.odd_iff.1 hodd
      rw [Nat.add_mod, h1, h2]
      have : (2 * x * (1 + x) * ∑ i ∈ range m, (i + 1) * (x ^ 2) ^ i) % 2 = 0 := by
        rw [mul_assoc, mul_assoc, Nat.mul_mod_right]
      rw [this]

theorem prod_two_pow (s : Finset ℕ) (g k : ℕ → ℕ)
    (h : ∀ p ∈ s, ∃ o, o % 2 = 1 ∧ g p = 2 ^ k p * o) :
    ∃ O, O % 2 = 1 ∧ (∏ p ∈ s, g p) = 2 ^ (∑ p ∈ s, k p) * O := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨O, hO, hP⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    obtain ⟨o, ho, hg⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨o * O, by rw [Nat.mul_mod, ho, hO], ?_⟩
    rw [Finset.prod_insert hj, Finset.sum_insert hj, hP, hg, pow_add]
    ring

/-- **2-adic identity.** An odd fixed point with every exponent even satisfies
`∑_p v₂(e_p/2 + 1) = v₂(τ(n) + 1)`. -/
theorem two_adic_fix {n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) (hfix : a n = n)
    (hev : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) :
    (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
      padicValNat 2 (n.divisors.card + 1) := by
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
  have hblk : ∀ p ∈ s, ∃ o, o % 2 = 1 ∧
      (∑ j ∈ Finset.range (v p + 1), (j + 1) * p ^ j) = 2 ^ padicValNat 2 (v p / 2 + 1) * o := by
    intro p hp
    have he : v p = 2 * (v p / 2) := by
      have := hev p (hs ▸ hp); rw [← hv] at this; omega
    obtain ⟨o, ho, h⟩ := S_val (v p / 2) p (hsO p hp)
    refine ⟨o, ho, ?_⟩
    conv_lhs => rw [he]
    exact h
  obtain ⟨O, hO, hP⟩ := prod_two_pow s _ _ hblk
  have hτ0 : n.divisors.card + 1 ≠ 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = padicValNat 2 (n.divisors.card + 1) := ⟨_, rfl⟩
  have hnd : ¬ 2 ^ (k + 1) ∣ n.divisors.card + 1 := by
    rw [hk]; exact pow_succ_padicValNat_not_dvd hτ0
  have hd : 2 ^ k ∣ n.divisors.card + 1 := by rw [hk]; exact pow_padicValNat_dvd
  obtain ⟨c, hc⟩ := hd
  have hcodd : c % 2 = 1 := by
    by_contra h2
    apply hnd
    refine ⟨c / 2, ?_⟩
    rw [hc, pow_succ]
    have : c = 2 * (c / 2) := by omega
    conv_lhs => rw [this]
    ring
  have e1 : (∑ d ∈ n.divisors, d * d.divisors.card) = 2 ^ k * (n * c) := by
    rw [hm, show n + n * n.divisors.card = n * (n.divisors.card + 1) by ring, hc]
    ring
  have v1 := two_pow_odd (by rw [Nat.mul_mod, hodd, hcodd]) e1
  have v2 := two_pow_odd hO (hG.trans hP)
  rw [← hs, ← hv, ← hk, ← v2, v1]

/-- The leaf's hypotheses, the 2-adic identity `∑_p v₂(e_p/2 + 1) = v₂(τ+1)`, and exactly
one exponent `≡ 2 (mod 4)`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
    padicValNat 2 (n.divisors.card + 1) →
  (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card = 1 →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- The leaf's hypotheses, the 2-adic identity `∑_p v₂(e_p/2 + 1) = v₂(τ+1)`, and an odd number
`≥ 3` of exponents `≡ 2 (mod 4)`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
    padicValNat 2 (n.divisors.card + 1) →
  3 ≤ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card → (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 2 = 1 →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmin hd hle h4 hτ hb ho hev hex
  by_cases hfix : a n = n
  · have hodd := odd_of_minFac (n := n) (by omega)
    have hid := two_adic_fix hn hodd hfix hev
    have hc := count_odd hn hodd hfix hev
    by_cases h1c : (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card = 1
    · exact h1 n hn hmin hd hle h4 hτ hb ho hev hex hid h1c
    · exact h2 n hn hmin hd hle h4 hτ hb ho hev hex hid (by omega) hc
  · exact Or.inl hfix

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
