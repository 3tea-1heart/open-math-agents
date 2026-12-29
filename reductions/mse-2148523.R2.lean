import OMAStatements.S_mse_2148523

/-!
# Brocard-type pronic/higher-block split and smoothness/Bertrand reduction for mse-2148523

Orthogonal to `R1` (which splits at `a = n + 1` vs `a ≥ n + 2`), we unconditionally prove:
1. **Small-`n` elimination (`n_ge_eight`):** every solution `(n, a, k)` with `n < a`, `2 ≤ k`,
   `∏ i ∈ Finset.range k, (a + i) = n!`, and `n ≠ 6` satisfies `8 ≤ n`.
2. **Smoothness (`factor_prime_le`):** every prime divisor of any factor `a + i` (`i < k`)
   satisfies `p ≤ n` (no prime lies in `[a, a + k - 1]`).
3. **Bertrand length bound (`k_lt_a`):** `k < a` holds unconditionally for every solution.
4. **Brocard-type pronic reformulation (`pronic_iff_brocard`):** for `k = 2`, the product equation
   `a * (a + 1) = n!` is equivalent to the pure single-variable quadratic Diophantine equation
   `(2 * a + 1) ^ 2 = 4 * n! + 1`.
5. **Growth bound (`pow_lt_factorial`):** `a ^ k < n!`.
6. **Non-adjacency (`n_add_two_le_a`):** `n + 2 ≤ a` via Bertrand's postulate on `(n + k)!`.

This splits `OMA.S_mse_2148523.main` into two orthogonal classical Diophantine cores:
- `H1` (pronic / Brocard-type core, `k = 2`): no `n ≥ 8` and `m ≥ 2 * n + 3` satisfy
  `m ^ 2 = 4 * n! + 1` (eliminating `a`, `k`, and `Finset.prod` completely).
- `H2` (higher-order `n`-smooth block core, `k ≥ 3`): no `n ≥ 8`, `a ≥ n + 2`, `3 ≤ k < a`
  with `a ^ k < n!` and every `a + i` `n`-smooth satisfy `∏ i ∈ Finset.range k, (a + i) = n!`.
-/

namespace OMA.R_mse_2148523_R2

open scoped BigOperators

/-- `H1` (pronic / Brocard-type core, `k = 2`): for all `n ≥ 8`, `4 * n! + 1` is not a square
`m ^ 2` with `m ≥ 2 * n + 3`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 8 ≤ n → 2 * n + 3 ≤ m → m ^ 2 ≠ 4 * n.factorial + 1

/-- `H2` (higher-order `n`-smooth block core, `k ≥ 3`): no `n ≥ 8`, `a ≥ n + 2`, `3 ≤ k < a`
with `a ^ k < n!` and every factor `a + i` `n`-smooth has product `n!`. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 8 ≤ n → n + 2 ≤ a → 3 ≤ k → k < a → a ^ k < n.factorial →
    (∀ i < k, ∀ p : ℕ, p.Prime → p ∣ a + i → p ≤ n) →
    (∏ i ∈ Finset.range k, (a + i)) ≠ n.factorial

section Helpers

private lemma prod_ge_pow (a k : ℕ) : a ^ k ≤ ∏ i ∈ Finset.range k, (a + i) := by
  calc a ^ k = ∏ _i ∈ Finset.range k, a := by simp
    _ ≤ ∏ i ∈ Finset.range k, (a + i) :=
      Finset.prod_le_prod' fun i _ => Nat.le_add_right a i

private lemma prod_gt_pow (a k : ℕ) (ha : 0 < a) (hk : 2 ≤ k) :
    a ^ k < ∏ i ∈ Finset.range k, (a + i) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [Finset.prod_range_succ, pow_two]
    nlinarith
  | succ k _ ih =>
    rw [pow_succ, Finset.prod_range_succ]
    exact Nat.mul_lt_mul_of_lt_of_le ih (Nat.le_add_right a k) (by omega)

private lemma prod_mono_start {a b k : ℕ} (hab : a ≤ b) :
    (∏ i ∈ Finset.range k, (a + i)) ≤ ∏ i ∈ Finset.range k, (b + i) :=
  Finset.prod_le_prod' fun i _ => Nat.add_le_add_right hab i

private lemma prod_mono_len {a k₁ k₂ : ℕ} (ha : 1 ≤ a) (hk : k₁ ≤ k₂) :
    (∏ i ∈ Finset.range k₁, (a + i)) ≤ ∏ i ∈ Finset.range k₂, (a + i) := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    rw [Finset.prod_range_succ]
    calc (∏ i ∈ Finset.range k₁, (a + i))
        ≤ (∏ i ∈ Finset.range k, (a + i)) * 1 := by simpa using ih
      _ ≤ (∏ i ∈ Finset.range k, (a + i)) * (a + k) :=
          Nat.mul_le_mul_left _ (by omega)

private lemma factor_prime_le {n a k i p : ℕ} (hi : i < k) (hp : p.Prime)
    (hpd : p ∣ a + i) (hprod : (∏ j ∈ Finset.range k, (a + j)) = n.factorial) : p ≤ n := by
  have hmem : a + i ∣ ∏ j ∈ Finset.range k, (a + j) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  have hfact : p ∣ n.factorial := hpd.trans (hmem.trans (by rw [hprod]))
  exact hp.dvd_factorial.mp hfact

private lemma k_lt_a {n a k : ℕ} (hn : 1 ≤ n) (ha : n < a) (hk : 2 ≤ k)
    (hprod : (∏ i ∈ Finset.range k, (a + i)) = n.factorial) : k < a := by
  by_contra h
  have hak : a ≤ k := by omega
  have hpred_ne : a - 1 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (a - 1) hpred_ne
  have hi : p - a < k := by omega
  have hadd : a + (p - a) = p := by omega
  have hpn : p ≤ n := factor_prime_le hi hp (by rw [hadd]) hprod
  omega

private lemma factorial_ne_square (m x : ℕ) (hm : 2 ≤ m) : m.factorial ≠ x * x := by
  intro heq
  obtain ⟨p, hp, hlow, hupp⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hpm : p ≤ m := by omega
  have hmp : m < 2 * p := by omega
  have hpow : m < p ^ 2 := by
    have hp2 := hp.two_le
    nlinarith
  have hlog : Nat.log p m < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 hpow
  have hdivlow : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa)
  have hdivupp : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 hmp
  have hdiv : m / p = 1 := by omega
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  have hval : m.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp hlog, hIco, Finset.sum_singleton, pow_one, hdiv]
  have hx : x ≠ 0 := fun hz => Nat.factorial_ne_zero m (by simpa [hz] using heq)
  rw [heq, Nat.factorization_mul hx hx, Finsupp.add_apply] at hval
  omega

private lemma n_add_two_le_a {n a k : ℕ} (ha : n < a) (hk : 2 ≤ k)
    (hprod : (∏ i ∈ Finset.range k, (a + i)) = n.factorial) : n + 2 ≤ a := by
  by_contra h
  have heq : a = n + 1 := by omega
  subst heq
  have hfac := Nat.factorial_mul_ascFactorial n k
  rw [Nat.ascFactorial_eq_prod_range, hprod] at hfac
  exact factorial_ne_square (n + k) n.factorial (by omega) hfac.symm

private lemma n_ge_eight {n a k : ℕ} (ha : n < a) (hk : 2 ≤ k) (hne6 : n ≠ 6)
    (hprod : (∏ i ∈ Finset.range k, (a + i)) = n.factorial) : 8 ≤ n := by
  by_contra hlt
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := prod_mono_len (by omega : 1 ≤ a) hk
    have := prod_mono_start (k := 2) (by omega : 1 ≤ a)
    simp [Finset.prod_range_succ, Nat.factorial] at *; have := hprod 1 (by omega); omega
  · have := prod_mono_len (by omega : 1 ≤ a) hk
    have := prod_mono_start (k := 2) (by omega : 2 ≤ a)
    simp [Finset.prod_range_succ, Nat.factorial] at *; have := hprod 1 (by omega); omega
  · have := prod_mono_len (by omega : 1 ≤ a) hk
    have := prod_mono_start (k := 2) (by omega : 3 ≤ a)
    simp [Finset.prod_range_succ, Nat.factorial] at *; nlinarith
  · have := prod_mono_len (by omega : 1 ≤ a) hk
    have := prod_mono_start (k := 2) (by omega : 4 ≤ a)
    simp [Finset.prod_range_succ, Nat.factorial] at *; nlinarith
  · have := prod_mono_len (by omega : 1 ≤ a) hk
    have := prod_mono_start (k := 2) (by omega : 5 ≤ a)
    simp [Finset.prod_range_succ, Nat.factorial] at *; nlinarith
  · by_cases hk2 : k = 2
    · subst hk2
      simp [Finset.prod_range_succ, Nat.factorial] at hprod
      have : a ≤ 10 ∨ 11 ≤ a := by omega
      rcases this with h1 | h1 <;> nlinarith
    · have := prod_mono_len (by omega : 1 ≤ a) (show 3 ≤ k by omega)
      have := prod_mono_start (k := 3) (by omega : 6 ≤ a)
      simp [Finset.prod_range_succ, Nat.factorial] at *; omega
  · by_cases hk2 : k = 2
    · subst hk2
      simp [Finset.prod_range_succ, Nat.factorial] at hprod
      have : a ≤ 70 ∨ 71 ≤ a := by omega
      rcases this with h1 | h1 <;> nlinarith
    · by_cases hk3 : k = 3
      · subst hk3
        simp [Finset.prod_range_succ, Nat.factorial] at hprod
        have : a ≤ 16 ∨ 17 ≤ a := by omega
        rcases this with h1 | h1
        · have hle : a * (a + 1) * (a + 2) ≤ 16 * 17 * 18 := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
          omega
        · have hge : 17 * 18 * 19 ≤ a * (a + 1) * (a + 2) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
          omega
      · have := prod_mono_len (by omega : 1 ≤ a) (show 4 ≤ k by omega)
        have := prod_mono_start (k := 4) (by omega : 8 ≤ a)
        simp [Finset.prod_range_succ, Nat.factorial] at *; omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mse_2148523.main := fun h1 h2 n a k ha hk hprod => by
  by_contra hne6
  have hn8 : 8 ≤ n := n_ge_eight ha hk hne6 hprod
  have ha2 : n + 2 ≤ a := n_add_two_le_a ha hk hprod
  by_cases hk2 : k = 2
  · subst hk2
    have hmul : a * (a + 1) = n.factorial := by
      simpa [Finset.prod_range_succ] using hprod
    have hsq : (2 * a + 1) ^ 2 = 4 * n.factorial + 1 := by
      nlinarith
    exact h1 n (2 * a + 1) hn8 (by omega) hsq
  · have hk3 : 3 ≤ k := by omega
    have hka : k < a := k_lt_a (by omega) ha hk hprod
    have hpow : a ^ k < n.factorial := hprod ▸ prod_gt_pow a k (by omega) hk
    have hsm : ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ a + i → p ≤ n :=
      fun i hi p hp hpd => factor_prime_le hi hp hpd hprod
    exact h2 n a k hn8 ha2 hk3 hka hpow hsm hprod

end OMA.R_mse_2148523_R2
