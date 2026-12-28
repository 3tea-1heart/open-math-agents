import OMAReductions.R_Erdos685_erdos_685_parts_i_R2

/-
# `Erdos685.erdos_685.parts.i.R2.H1` — `R2`: Kummer split into prime counting and small primes

For a prime `p > k` and `k ≤ n`, `p ∣ n.choose k` iff `n % p < k`: `k!` is prime to `p`, and
`n (n-1) ⋯ (n-k+1)` has a factor divisible by `p` iff some `n - i` with `i < k` is a multiple of `p`.
So `ω (n.choose k) = T n k + A`, where
`T n k = #{p prime : k < p ≤ n, n % p < k}` and `A ≤ π(k)` counts prime factors `p ≤ k`.
`main` proves this identity and the triangle inequality. The two hypotheses split the work:

* `H1` — the analytic core: `T n k = (1 + o(1)) k ∑_{k<p<n} 1/p` uniformly for
  `n^(17/30+η) < k ≤ n^(1-ε)`. This is pure prime counting in the windows `((n-k)/m, n/m]`
  (Younis, arXiv:2409.05761, the large-`k` range of the forum post of 2 April 2026).
* `H2` — the small primes are negligible: `π(k) ≤ δ k ∑_{k<p<n} 1/p` for `n^ε < k ≤ n^(1-ε)`.
  This is elementary (Chebyshev `π(k) = o(k)` and the dyadic lower bound
  `∑_{n^(1-ε)<p<n} 1/p ≥ c(ε) > 0`).
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R2_H1_R2

open Filter Real
open scoped ArithmeticFunction.omega

/-- Kummer: for a prime `p > k` and `k ≤ n`, `p ∣ n.choose k ↔ n % p < k`. -/
theorem prime_dvd_choose_iff {n k p : ℕ} (hp : p.Prime) (hkp : k < p) (hkn : k ≤ n) :
    p ∣ n.choose k ↔ n % p < k := by
  have hfac : ¬ p ∣ k.factorial := fun h => by
    have := (hp.dvd_factorial).mp h
    omega
  have hdesc : n.descFactorial k = k.factorial * n.choose k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have hiff : p ∣ n.choose k ↔ p ∣ n.descFactorial k := by
    rw [hdesc]
    constructor
    · intro h; exact Dvd.dvd.mul_left h _
    · intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact absurd h hfac
      · exact h
  rw [hiff, Nat.descFactorial_eq_prod_range, Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨i, hi, hdvd⟩
    rw [Finset.mem_range] at hi
    have hin : i ≤ n := by omega
    have h2 : i % p = n % p := (Nat.modEq_iff_dvd' hin).mpr hdvd
    rw [← h2, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · intro h
    refine ⟨n % p, Finset.mem_range.mpr h, ?_⟩
    exact Nat.dvd_sub_mod n

/-- `ω (n.choose k)` is the Kummer count plus at most `π(k)`. -/
theorem omega_choose_split {n k : ℕ} (hkn : k ≤ n) :
    ∃ A : ℕ, A ≤ ((Finset.Iic k).filter Nat.Prime).card ∧
      ω (n.choose k) = A + ((Finset.Ioc k n).filter (fun p => p.Prime ∧ n % p < k)).card := by
  have hne : n.choose k ≠ 0 := Nat.choose_ne_zero hkn
  have hc : (n.choose k).primeFactors.card = ω (n.choose k) := by
    simp only [Nat.primeFactors, List.card_toFinset, ArithmeticFunction.cardDistinctFactors_apply]
  refine ⟨((n.choose k).primeFactors.filter (· ≤ k)).card, ?_, ?_⟩
  · apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  · rw [← hc, ← Finset.card_filter_add_card_filter_not (fun p => p ≤ k)]
    congr 1
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Ioc, not_le]
    constructor
    · rintro ⟨⟨hp, hdvd, -⟩, hkp⟩
      have hpn : p ≤ n := by
        by_contra hpn
        push_neg at hpn
        exact absurd ((prime_dvd_choose_iff hp hkp hkn).mp hdvd)
          (by rw [Nat.mod_eq_of_lt hpn]; omega)
      exact ⟨⟨hkp, hpn⟩, hp, (prime_dvd_choose_iff hp hkp hkn).mp hdvd⟩
    · rintro ⟨⟨hkp, -⟩, hp, hmod⟩
      exact ⟨⟨hp, (prime_dvd_choose_iff hp hkp hkn).mpr hmod, hne⟩, hkp⟩

/-- **H1 (prime counting core).** The number of primes `k < p ≤ n` with `n % p < k` is
`(1 + o(1)) k ∑_{k<p<n} 1/p`, uniformly for `n^(17/30+η) < k ≤ n^(1-ε)`. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (n : ℝ) ^ (17 / 30 + η) < (k : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(((Finset.Ioc k n).filter (fun p => p.Prime ∧ n % p < k)).card : ℝ) -
            (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

/-- **H2 (small primes).** `π(k) ≤ δ k ∑_{k<p<n} 1/p` for large `n` and `n^ε < k ≤ n^(1-ε)`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      ((((Finset.Iic k).filter Nat.Prime).card : ℕ) : ℝ) ≤
        δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_i_R2.H1 := by
  intro h1 h2 η hη ε hε δ hδ
  filter_upwards [h1 η hη ε hε (δ / 2) (by positivity), h2 ε hε (δ / 2) (by positivity),
    eventually_ge_atTop 1] with n hT hA hn1 k hk1 hk2 hk3
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hkn : k ≤ n := by
    have : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
    rw [Real.rpow_one] at this
    exact_mod_cast hk3.trans this
  obtain ⟨A, hAle, hω⟩ := omega_choose_split hkn
  have hT' := hT k hk1 hk2 hk3
  have hA' := hA k hk1 hk3
  have hA'' : (A : ℝ) ≤ δ / 2 * ((k : ℝ) * Erdos685.primeRecipSum k n) :=
    (Nat.cast_le.mpr hAle).trans hA'
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  rw [hω, Nat.cast_add]
  set T : ℝ := (((Finset.Ioc k n).filter (fun p => p.Prime ∧ n % p < k)).card : ℝ)
  set M : ℝ := (k : ℝ) * Erdos685.primeRecipSum k n
  rw [abs_le] at hT' ⊢
  constructor <;> nlinarith [hT'.1, hT'.2]

end OMA.R_Erdos685_erdos_685_parts_i_R2_H1_R2
