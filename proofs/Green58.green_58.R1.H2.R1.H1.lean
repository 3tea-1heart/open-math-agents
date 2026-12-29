import OMAReductions.R_Green58_green_58_R1_H2_R1

/-!
# Proof of Green58.green_58.R1.H2.R1.H1

Proves the weighted prime harmonic lower bound
`(19 / 20) * M^2 * log N ≤ ∑_{p ≤ M} log p * (2 * M^2 / p - M)`
for all sufficiently large `N` and all `M ≤ N` satisfying `N^49 ≤ (2 * M + 1)^100`.

The proof is completely elementary and self-contained:
1. Chebyshev's upper bound `∏_{p ≤ M} p ≤ 4^M` via central binomial coefficients
   `(2k + 1).choose k ≤ 4^k`, giving `∑_{p ≤ M} log p ≤ 2 * M`.
2. Legendre's formula `v_p(M!) = ∑_{j=1}^M ⌊M / p^j⌋ ≤ M / p + M / (p * (p - 1))`,
   paired with the finite telescoping bound `∑_{p ≤ M} log p / (p * (p - 1)) ≤ 8`
   and `M^M / M! ≤ exp M`, giving Mertens' lower bound `∑_{p ≤ M} log p / p ≥ log M - 9`.
3. Combining the two for `N ≥ 3^800` gives `2 * log M - 20 ≥ (98/100) * log N - 24 ≥ (19/20) * log N`.
-/

namespace OMA.P_Green58_green_58_R1_H2_R1_H1

open Finset Filter

private def P (M : ℕ) : Finset ℕ := (Icc 1 M).filter Nat.Prime

/-- Central binomial upper bound: `(2 * k + 1).choose k ≤ 4 ^ k`. -/
private lemma choose_two_mul_add_one_le (k : ℕ) : (2 * k + 1).choose k ≤ 4 ^ k := by
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using h
  have hsum := Nat.sum_range_choose (2 * k + 1)
  have hmem1 : k ∈ range (2 * k + 2) := mem_range.mpr (by omega)
  have hmem2 : k + 1 ∈ range (2 * k + 2) := mem_range.mpr (by omega)
  have hne : k ≠ k + 1 := by omega
  have hpair : ({k, k + 1} : Finset ℕ) ⊆ range (2 * k + 2) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤
      ∑ m ∈ range (2 * k + 2), (2 * k + 1).choose m := by
    calc
      (2 * k + 1).choose k + (2 * k + 1).choose (k + 1)
          = ∑ m ∈ ({k, k + 1} : Finset ℕ), (2 * k + 1).choose m := by
            rw [sum_pair hne]
      _ ≤ ∑ m ∈ range (2 * k + 2), (2 * k + 1).choose m :=
            sum_le_sum_of_subset hpair
  rw [hsymm, hsum] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  omega

/-- Every prime in `(k + 1, 2 * k + 1]` divides `(2 * k + 1).choose k`. -/
private lemma prime_dvd_choose {k p : ℕ} (hp : p.Prime) (hlo : k + 1 < p) (hhi : p ≤ 2 * k + 1) :
    p ∣ (2 * k + 1).choose k := by
  have hmul : (2 * k + 1).choose k * k.factorial * (k + 1).factorial = (2 * k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using h
  have hdvd_num : p ∣ (2 * k + 1).factorial := hp.dvd_factorial.mpr hhi
  have hndvd_k : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]; omega
  have hndvd_k1 : ¬ p ∣ (k + 1).factorial := by
    rw [hp.dvd_factorial]; omega
  rw [← hmul] at hdvd_num
  rcases hp.dvd_mul.mp hdvd_num with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hndvd_k
  · exact absurd h2 hndvd_k1

/-- Product of distinct primes dividing a positive integer divides that integer. -/
private lemma prod_primes_dvd {S : Finset ℕ} {n : ℕ}
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hpp : p.Prime := hpr p (mem_insert_self p s)
    have hsp : ∀ q ∈ s, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hpp (hsp q hq)).mpr (fun he => hp (he ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih hsp (fun q hq => hdvd q (mem_insert_of_mem hq)))

/-- Chebyshev's primorial bound: `∏_{p ≤ M} p ≤ 4 ^ M`. -/
private lemma prod_primes_le_four_pow (M : ℕ) : (∏ p ∈ P M, p) ≤ 4 ^ M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    match M with
    | 0 =>
      have : P 0 = ∅ := by ext x; simp [P]
      simp [this]
    | 1 =>
      have : P 1 = ∅ := by
        ext x; simp only [P, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
        intro hx hp; have := hp.two_le; omega
      simp [this]
    | 2 =>
      have : P 2 = {2} := by
        ext x; simp only [P, mem_filter, mem_Icc, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
        · rintro rfl; exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      simp [this]
    | m + 3 =>
      by_cases heven : Even (m + 3)
      · have hsub : P (m + 3) = P (m + 2) := by
          ext p
          simp only [P, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            have hne : p ≠ m + 3 := by
              rintro rfl
              obtain ⟨k, hk⟩ := heven
              have h2d : 2 ∣ m + 3 := ⟨k, by omega⟩
              rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
            omega
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        exact (ih (m + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      · obtain ⟨k, hk⟩ : ∃ k, m + 3 = 2 * k + 1 := by
          have := Nat.not_even_iff_odd.mp heven
          obtain ⟨k, hk⟩ := this
          exact ⟨k, hk⟩
        have hkpos : 1 ≤ k := by omega
        have hlt : k + 1 < m + 3 := by omega
        let Q := P (m + 3) \ P (k + 1)
        have hsub : P (k + 1) ⊆ P (m + 3) := by
          intro p hp
          obtain ⟨hp1, hpp⟩ := mem_filter.mp hp
          obtain ⟨hlo, hhi⟩ := mem_Icc.mp hp1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, by omega⟩, hpp⟩
        have hsplit : ∏ p ∈ P (m + 3), p = (∏ p ∈ P (k + 1), p) * (∏ p ∈ Q, p) := by
          rw [← prod_sdiff hsub, mul_comm]
        have hQdvd : (∏ p ∈ Q, p) ∣ (2 * k + 1).choose k := by
          apply prod_primes_dvd
          · intro p hp; exact (mem_filter.mp (mem_sdiff.mp hp).1).2
          · intro p hp
            obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
            obtain ⟨hI1, hpp⟩ := mem_filter.mp hp1
            obtain ⟨_, hhi⟩ := mem_Icc.mp hI1
            have hgt : k + 1 < p := by
              by_contra hle
              apply hp2
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, by omega⟩, hpp⟩
            exact prime_dvd_choose hpp hgt (by omega)
        have hQle : (∏ p ∈ Q, p) ≤ 4 ^ k :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hQdvd).trans (choose_two_mul_add_one_le k)
        have hPle : (∏ p ∈ P (k + 1), p) ≤ 4 ^ (k + 1) := ih (k + 1) hlt
        rw [hsplit]
        calc
          (∏ p ∈ P (k + 1), p) * (∏ p ∈ Q, p) ≤ 4 ^ (k + 1) * 4 ^ k :=
            Nat.mul_le_mul hPle hQle
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
          _ = 4 ^ (m + 3) := by rw [hk]

/-- Chebyshev's theta upper bound: `∑_{p ≤ M} log p ≤ 2 * M`. -/
private lemma sum_log_primes_le (M : ℕ) : (∑ p ∈ P M, Real.log p) ≤ 2 * (M : ℝ) := by
  have hpos : ∀ p ∈ P M, (p : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (mem_filter.mp hp).2.ne_zero
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P M, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  rw [← Real.log_prod hpos]
  have hle : (∏ p ∈ P M, (p : ℝ)) ≤ (4 : ℝ) ^ M := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_primes_le_four_pow M
  have hlog := Real.log_le_log hprod_pos hle
  rw [Real.log_pow] at hlog
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  calc
    Real.log (∏ p ∈ P M, (p : ℝ)) ≤ (M : ℝ) * Real.log 4 := hlog
    _ ≤ (M : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg M)
    _ = 2 * (M : ℝ) := by ring

/-- Counting multiples of `d` up to `n` increases by `1` at `n + 1` iff `d ∣ n + 1`. -/
private lemma div_succ_eq {n d : ℕ} (hd : 0 < d) :
    (n + 1) / d = n / d + if d ∣ n + 1 then 1 else 0 := by
  by_cases hd1 : d = 1
  · subst hd1; simp
  by_cases h : d ∣ n + 1
  · rw [if_pos h]
    obtain ⟨q, hq⟩ := h
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hdq : d * (q - 1) + d = d * q := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hqpos]
    have hn : n = d * (q - 1) + (d - 1) := by omega
    rw [hq, Nat.mul_div_cancel_left q hd, hn, Nat.mul_add_div hd,
      Nat.div_eq_of_lt (by omega : d - 1 < d)]
    omega
  · rw [if_neg h, add_zero]
    have hmod : (n + 1) % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have hlt : n % d + 1 < d := by
      have h1 : (n + 1) % d = (n % d + 1) % d := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
      have h2 := Nat.mod_lt n hd
      by_cases he : n % d + 1 = d
      · exfalso; rw [he, Nat.mod_self] at h1; exact hmod h1
      · omega
    have hn : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    have hn1 : n + 1 = d * (n / d) + (n % d + 1) := by omega
    conv_lhs => rw [hn1]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]

/-- Legendre's formula for the `p`-adic valuation of `M!`. -/
private lemma factorization_factorial_eq {p M K : ℕ} (hp : p.Prime) (hK : M < p ^ (K + 1)) :
    M.factorial.factorization p = ∑ j ∈ Icc 1 K, M / p ^ j := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hlt : m < p ^ (K + 1) := by omega
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih hlt]
    have hstep : ∑ j ∈ Icc 1 K, (m + 1) / p ^ j =
        (∑ j ∈ Icc 1 K, m / p ^ j) + ∑ j ∈ Icc 1 K, if p ^ j ∣ m + 1 then 1 else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => div_succ_eq (pow_pos hp.pos j)
    rw [hstep, add_comm]
    congr 1
    have hval_le : (m + 1).factorization p ≤ K := by
      by_contra hgt
      push Not at hgt
      have hdvd : p ^ (K + 1) ∣ m + 1 :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mpr hgt
      have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      omega
    have hfilt : (Icc 1 K).filter (fun j => p ^ j ∣ m + 1) = Icc 1 ((m + 1).factorization p) := by
      ext j
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m),
        Nat.succ_eq_add_one]
      omega
    rw [sum_boole, hfilt, Nat.card_Icc]
    simp only [Nat.cast_id, Nat.succ_eq_add_one]
    omega

/-- Upper bound on the `p`-adic valuation of `M!`: `v_p(M!) ≤ M / p + M / (p * (p - 1))`. -/
private lemma factorization_factorial_le_real {p M : ℕ} (hp : p.Prime) :
    (M.factorial.factorization p : ℝ) ≤ (M : ℝ) / p + (M : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have h2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast h2
    linarith
  have hK : M < p ^ (M + 1) := by
    calc
      M < 2 ^ M := Nat.lt_two_pow_self
      _ ≤ p ^ M := Nat.pow_le_pow_left h2 M
      _ < p ^ (M + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [factorization_factorial_eq hp hK, Nat.cast_sum]
  have hdiv : ∀ j ∈ Icc 1 M, ((M / p ^ j : ℕ) : ℝ) ≤ (M : ℝ) / (p : ℝ) ^ j := by
    intro j _
    rw [le_div_iff₀ (pow_pos hp_pos j)]
    exact_mod_cast Nat.div_mul_le_self M (p ^ j)
  calc
    (∑ j ∈ Icc 1 M, ((M / p ^ j : ℕ) : ℝ)) ≤ ∑ j ∈ Icc 1 M, (M : ℝ) / (p : ℝ) ^ j :=
      sum_le_sum hdiv
    _ ≤ (M : ℝ) / p + (M : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · have hsplit : Icc 1 M = insert 1 (Icc 2 M) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp), pow_one]
        gcongr
        have hgeom : ((p : ℝ) - 1) * ∑ j ∈ Icc 2 M, (M : ℝ) / (p : ℝ) ^ j ≤ (M : ℝ) / p := by
          have hrec : ∀ K : ℕ, ((p : ℝ) - 1) * ∑ j ∈ range K, (1 : ℝ) / (p : ℝ) ^ (j + 2) =
              1 / (p : ℝ) - 1 / (p : ℝ) ^ (K + 1) := by
            intro K
            induction K with
            | zero => simp
            | succ r ihr =>
              rw [sum_range_succ, mul_add, ihr]
              have hne : (p : ℝ) ^ (r + 1) ≠ 0 := (pow_pos hp_pos _).ne'
              have hne2 : (p : ℝ) ≠ 0 := hp_pos.ne'
              rw [pow_succ (p : ℝ) (r + 1)]
              field_simp
              ring
          have hshift : ∑ j ∈ Icc 2 M, (M : ℝ) / (p : ℝ) ^ j =
              (M : ℝ) * ∑ j ∈ range (M - 1), (1 : ℝ) / (p : ℝ) ^ (j + 2) := by
            rw [mul_sum]
            refine sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
            · intro j hj; simp only [mem_Icc] at hj; simp only [mem_range]; omega
            · intro a ha b hb hab
              simp only [mem_Icc] at ha hb; omega
            · intro r hr
              simp only [mem_range] at hr
              exact ⟨r + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              simp only [mem_Icc] at hj
              rw [show j - 2 + 2 = j by omega, mul_one_div]
          rw [hshift, show ((p : ℝ) - 1) * ((M : ℝ) * ∑ j ∈ range (M - 1), 1 / (p : ℝ) ^ (j + 2)) =
            (M : ℝ) * (((p : ℝ) - 1) * ∑ j ∈ range (M - 1), 1 / (p : ℝ) ^ (j + 2)) by ring,
            hrec (M - 1)]
          have hnn : (0 : ℝ) ≤ (M : ℝ) / (p : ℝ) ^ (M - 1 + 1) := by positivity
          have heq : (M : ℝ) * (1 / (p : ℝ) - 1 / (p : ℝ) ^ (M - 1 + 1)) =
              (M : ℝ) / p - (M : ℝ) / (p : ℝ) ^ (M - 1 + 1) := by ring
          rw [heq]
          linarith
        rw [le_div_iff₀ (mul_pos hp_pos hp1_pos)]
        have hstep := mul_le_mul_of_nonneg_left hgeom hp_pos.le
        rw [mul_div_cancel₀ _ hp_pos.ne'] at hstep
        linarith

/-- Elementary telescoping bound for a single term: `log n / (n * (n - 1)) ≤ 8 / √(n - 1) - 8 / √n`. -/
private lemma log_div_mul_sub_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 8 / Real.sqrt ((n : ℝ) - 1) - 8 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs1_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have hlog : Real.log n ≤ 2 * Real.sqrt n := by
    have hsq : (n : ℝ) = (Real.sqrt n) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    have h1 := Real.log_le_sub_one_of_pos hs_pos
    calc
      Real.log n = Real.log ((Real.sqrt n) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (Real.sqrt n) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt n - 1) := by linarith
      _ ≤ 2 * Real.sqrt n := by linarith
  have hdiff : 8 / Real.sqrt ((n : ℝ) - 1) - 8 / Real.sqrt n =
      8 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt n * (Real.sqrt n + Real.sqrt ((n : ℝ) - 1))) := by
    have hsum_pos : 0 < Real.sqrt n + Real.sqrt ((n : ℝ) - 1) := add_pos hs_pos hs1_pos
    have hrat : (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) *
        (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) = 1 := by
      nlinarith [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
    field_simp [hs_pos.ne', hs1_pos.ne', hsum_pos.ne']
    linarith
  rw [hdiff]
  have h1 : Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (2 * Real.sqrt n) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_le_div_of_nonneg_right hlog (mul_pos hn_pos hn1_pos).le
  refine h1.trans ?_
  have hden_pos : 0 < Real.sqrt ((n : ℝ) - 1) * Real.sqrt n * (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) :=
    mul_pos (mul_pos hs1_pos hs_pos) (add_pos hs_pos hs1_pos)
  rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) hden_pos]
  have hs1_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hsqn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqn1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) = (n : ℝ) - 1 :=
    Real.mul_self_sqrt hn1_pos.le
  have h4 : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbound1 : Real.sqrt n * Real.sqrt ((n : ℝ) - 1) * Real.sqrt n *
      (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) * (n : ℝ) := by
    have ha : Real.sqrt n * Real.sqrt ((n : ℝ) - 1) * Real.sqrt n = (n : ℝ) * Real.sqrt ((n : ℝ) - 1) := by
      calc
        Real.sqrt n * Real.sqrt ((n : ℝ) - 1) * Real.sqrt n
            = (Real.sqrt n * Real.sqrt n) * Real.sqrt ((n : ℝ) - 1) := by ring
        _ = (n : ℝ) * Real.sqrt ((n : ℝ) - 1) := by rw [hsqn]
    rw [ha]
    have hb : Real.sqrt ((n : ℝ) - 1) * (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) := by
      nlinarith [hs1_le, hsqn, hsqn1]
    nlinarith [hb, hn_pos]
  nlinarith [hbound1, h4]

/-- Finite telescoping sum bound: `∑_{p ≤ M} log p / (p * (p - 1)) ≤ 8`. -/
private lemma sum_log_div_p_mul_sub_le (M : ℕ) :
    (∑ p ∈ P M, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
  have hsub : P M ⊆ Icc 2 M := by
    intro p hp
    obtain ⟨h1, hpr⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hpr.two_le, (mem_Icc.mp h1).2⟩
  have hnn : ∀ n ∈ Icc 2 M, 0 ≤ Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro n hn
    obtain ⟨h2, _⟩ := mem_Icc.mp hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    exact div_nonneg (Real.log_nonneg hn1) (mul_pos hn_pos hn1_pos).le
  calc
    (∑ p ∈ P M, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∑ n ∈ Icc 2 M, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)
    _ ≤ ∑ n ∈ Icc 2 M, (8 / Real.sqrt ((n : ℝ) - 1) - 8 / Real.sqrt n) :=
          sum_le_sum fun n hn => log_div_mul_sub_le n (mem_Icc.mp hn).1
    _ ≤ 8 := by
      have htel : ∀ K : ℕ, 1 ≤ K →
          (∑ n ∈ Icc 2 K, (8 / Real.sqrt ((n : ℝ) - 1) - 8 / Real.sqrt n)) =
            8 - 8 / Real.sqrt K := by
        intro K hK
        induction K with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk
            simp
          · have hsplit : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hsplit, sum_insert (by simp), ih (by omega)]
            push_cast
            ring
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · rw [htel M hM]
        have : (0 : ℝ) ≤ 8 / Real.sqrt M := by positivity
        linarith

/-- Mertens' first theorem lower bound: `log M - 9 ≤ ∑_{p ≤ M} log p / p` for `M ≥ 1`. -/
private lemma mertens_lower {M : ℕ} (hM : 1 ≤ M) :
    Real.log M - 9 ≤ ∑ p ∈ P M, Real.log p / p := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hfac_pos : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  -- Lower bound: M * log M - M ≤ log (M!)
  have hlow : (M : ℝ) * Real.log M - M ≤ Real.log (M.factorial) := by
    have hexp := Real.pow_div_factorial_le_exp (M : ℝ) hM_pos.le M
    have hmul : (M : ℝ) ^ M ≤ Real.exp M * M.factorial := by
      rwa [div_le_iff₀ hfac_pos] at hexp
    have hlog := Real.log_le_log (pow_pos hM_pos M) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith
  -- Upper bound: log (M!) = ∑_{p ∈ P M} v_p(M!) * log p
  have hpf_sub : M.factorial.primeFactors ⊆ P M := by
    intro p hp
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hpr.dvd_factorial.mp hdvd⟩, hpr⟩
  have hprod_eq : (M.factorial : ℝ) = ∏ p ∈ P M, (p : ℝ) ^ (M.factorial.factorization p) := by
    have hnat : M.factorial = ∏ p ∈ M.factorial.primeFactors, p ^ (M.factorial.factorization p) := by
      simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero M)).symm
    have hnat' : ∏ p ∈ M.factorial.primeFactors, p ^ (M.factorial.factorization p) =
        ∏ p ∈ P M, p ^ (M.factorial.factorization p) := by
      refine prod_subset hpf_sub fun p _ hnot => ?_
      have hz : M.factorial.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      simp [hz]
    conv_lhs => rw [hnat, hnat']
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p _ => by push_cast; rfl
  have hlog_fac : Real.log (M.factorial) = ∑ p ∈ P M, (M.factorial.factorization p : ℝ) * Real.log p := by
    rw [hprod_eq, Real.log_prod]
    · refine sum_congr rfl fun p _ => by rw [Real.log_pow]
    · intro p hp
      exact (pow_pos (by exact_mod_cast (mem_filter.mp hp).2.pos) _).ne'
  have hup : Real.log (M.factorial) ≤
      (M : ℝ) * (∑ p ∈ P M, Real.log p / p) +
        (M : ℝ) * (∑ p ∈ P M, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [hlog_fac, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hpr := (mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hleg := mul_le_mul_of_nonneg_right (factorization_factorial_le_real (M := M) hpr) hlog_nn
    linarith [show ((M : ℝ) / p + (M : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p =
      (M : ℝ) * (Real.log p / p) + (M : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) by ring]
  have herr := sum_log_div_p_mul_sub_le M
  have hcomb : (M : ℝ) * Real.log M - M ≤ (M : ℝ) * (∑ p ∈ P M, Real.log p / p) + (M : ℝ) * 8 := by
    have hm := mul_le_mul_of_nonneg_left herr hM_pos.le
    linarith
  nlinarith

end OMA.P_Green58_green_58_R1_H2_R1_H1

open Finset Filter OMA.P_Green58_green_58_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green58_green_58_R1_H2_R1.H1 := by
  unfold OMA.R_Green58_green_58_R1_H2_R1.H1
  have hev_log : ∀ᶠ N : ℕ in atTop, (800 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 800)
  have hev_two : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  filter_upwards [hev_log, hev_two] with N hlogN hN2 M hNM _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < N)
  have hM_pos_nat : 1 ≤ M := by
    by_contra h0
    have hMz : M = 0 := by omega
    rw [hMz] at hNM
    simp only [mul_zero, zero_add, one_pow] at hNM
    have hgt : 1 < N ^ 49 := one_lt_pow₀ (by omega : 1 < N) (by decide)
    exact not_lt_of_ge hNM hgt
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos_nat
  -- Lower bound log M ≥ (49/100) * log N - 2
  have hlogM : (49 / 100 : ℝ) * Real.log N - 2 ≤ Real.log M := by
    have h3M : 2 * M + 1 ≤ 3 * M := by omega
    have hpow : N ^ 49 ≤ (3 * M) ^ 100 := hNM.trans (Nat.pow_le_pow_left h3M 100)
    have hpowR : (N : ℝ) ^ 49 ≤ (3 * (M : ℝ)) ^ 100 := by exact_mod_cast hpow
    have hlog := Real.log_le_log (pow_pos hN_pos 49) hpowR
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hM_pos.ne'] at hlog
    push_cast at hlog
    have hlog3_lt : Real.log 3 ≤ 2 := by
      have h1 : (3 : ℝ) ≤ 4 := by norm_num
      have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h1
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow] at h2
      push_cast at h2
      linarith [Real.log_two_lt_d9]
    linarith only [hlog, hlog3_lt]
  clear hNM
  -- Assemble the weighted sum bound
  have hMert := mertens_lower hM_pos_nat
  have hCheb := sum_log_primes_le M
  have hrew : (∑ p ∈ P M, Real.log p * (2 * (M : ℝ) ^ 2 / p - M)) =
      2 * (M : ℝ) ^ 2 * (∑ p ∈ P M, Real.log p / p) - (M : ℝ) * (∑ p ∈ P M, Real.log p) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => by ring
  change (19 / 20 : ℝ) * (M : ℝ) ^ 2 * Real.log N ≤
    ∑ p ∈ P M, Real.log p * (2 * (M : ℝ) ^ 2 / p - M)
  rw [hrew]
  have h1 : 2 * (M : ℝ) ^ 2 * (Real.log M - 9) ≤ 2 * (M : ℝ) ^ 2 * (∑ p ∈ P M, Real.log p / p) :=
    mul_le_mul_of_nonneg_left hMert (mul_nonneg (by norm_num) (sq_nonneg _))
  have h2 : (M : ℝ) * (∑ p ∈ P M, Real.log p) ≤ 2 * (M : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hCheb hM_pos.le
    linarith only [this, show (M : ℝ) * (2 * (M : ℝ)) = 2 * (M : ℝ) ^ 2 by ring]
  have hcoef : (19 / 20 : ℝ) * Real.log N ≤ 2 * (Real.log M - 9) - 2 := by
    linarith only [hlogM, hlogN]
  have h3 := mul_le_mul_of_nonneg_left hcoef (sq_nonneg (M : ℝ))
  linarith only [h1, h2, h3,
    show (M : ℝ) ^ 2 * ((19 / 20 : ℝ) * Real.log N) = (19 / 20 : ℝ) * (M : ℝ) ^ 2 * Real.log N by ring,
    show (M : ℝ) ^ 2 * (2 * (Real.log M - 9) - 2) = 2 * (M : ℝ) ^ 2 * (Real.log M - 9) - 2 * (M : ℝ) ^ 2 by ring]
