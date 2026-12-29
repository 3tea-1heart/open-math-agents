import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1
-- Credit: @aasper03

/-
Reduce the parameterized short-interval target
`∀ δ ∈ (21/40, 1], ∃ K, ∀ n ≥ K, ∃ p ∈ [n - n^δ / 12, n] prime`
to parameter-free prime-gap bounds with no `1/12` factor, using the bridge lemma
`short_interval_of_prime_gap`:

Given any `0 ≤ θ < δ` and a prime-gap bound `p_{m+1} - p_m ≤ p_m^θ` for all primes `p_m ≥ P₀`:
1. Take a prime `p₀ ≥ P₀` (by `Nat.exists_infinite_primes`) and `K = max p₀ (⌈12^(1/(δ-θ))⌉₊ + 1)`.
2. For `n ≥ K`, let `p` be the largest prime in `[p₀, n]`. The next prime `q > p` must exceed `n`,
   so `n - p < q - p ≤ p^θ ≤ n^θ`.
3. Since `n ≥ 12^(1/(δ-θ))`, we have `n^θ ≤ n^δ / 12`, giving `n - n^δ / 12 ≤ p ≤ n`.

We split `(21/40, 1]` at the classical Huxley exponent `7/12`:
- `H1`: prime-gap bound for the Baker–Harman–Pintz exponent `θ = 21/40` (handles `21/40 < δ ≤ 7/12`).
- `H2`: prime-gap bound for the Huxley exponent `θ = 7/12` (handles `7/12 < δ ≤ 1`).
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1

open Finset

private lemma rpow_le_rpow_div_twelve {θ δ : ℝ} (hθδ : θ < δ) {n : ℕ}
    (hn : ⌈(12 : ℝ) ^ (1 / (δ - θ))⌉₊ + 1 ≤ n) :
    (n : ℝ) ^ θ ≤ (n : ℝ) ^ δ / 12 := by
  have hε : 0 < δ - θ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h12_le : (12 : ℝ) ^ (1 / (δ - θ)) ≤ (n : ℝ) := by
    have hceil : (12 : ℝ) ^ (1 / (δ - θ)) ≤ (⌈(12 : ℝ) ^ (1 / (δ - θ))⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (⌈(12 : ℝ) ^ (1 / (δ - θ))⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈(12 : ℝ) ^ (1 / (δ - θ))⌉₊ ≤ n)
    linarith
  have hpow : (12 : ℝ) ≤ (n : ℝ) ^ (δ - θ) := by
    calc (12 : ℝ)
        = ((12 : ℝ) ^ (1 / (δ - θ))) ^ (δ - θ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12), one_div_mul_cancel hε.ne',
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ (δ - θ) :=
          Real.rpow_le_rpow (by positivity) h12_le hε.le
  have hmul : (n : ℝ) ^ θ * (n : ℝ) ^ (δ - θ) = (n : ℝ) ^ δ := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hθ_pos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn_pos θ
  nlinarith

private lemma short_interval_of_prime_gap (θ δ : ℝ) (hθ0 : 0 ≤ θ) (hθδ : θ < δ)
    (hgap : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ (p : ℝ) + (p : ℝ) ^ θ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 12 ≤ (p : ℝ) := by
  obtain ⟨P₀, hP₀⟩ := hgap
  obtain ⟨p₀, hp₀_ge, hp₀_pr⟩ := Nat.exists_infinite_primes P₀
  refine ⟨max p₀ (⌈(12 : ℝ) ^ (1 / (δ - θ))⌉₊ + 1), ?_⟩
  intro n hn
  have hnp₀ : p₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn12 : ⌈(12 : ℝ) ^ (1 / (δ - θ))⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  let S : Finset ℕ := (n + 1).primesBelow.filter (fun p => p₀ ≤ p)
  have hp₀_mem : p₀ ∈ S := by
    simp only [S, mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨by omega, hp₀_pr⟩, le_rfl⟩
  let p : ℕ := S.max' ⟨p₀, hp₀_mem⟩
  have hp_mem : p ∈ S := Finset.max'_mem S ⟨p₀, hp₀_mem⟩
  simp only [S, mem_filter, Nat.mem_primesBelow] at hp_mem
  have hp_le : p ≤ n := by omega
  have hp_pr : p.Prime := hp_mem.1.2
  have hp_P₀ : P₀ ≤ p := le_trans hp₀_ge hp_mem.2
  obtain ⟨q, hq_pr, hpq, hq_le⟩ := hP₀ p hp_pr hp_P₀
  have hnq : n < q := by
    by_contra h
    have hq_mem : q ∈ S := by
      simp only [S, mem_filter, Nat.mem_primesBelow]
      exact ⟨⟨by omega, hq_pr⟩, le_trans hp_mem.2 hpq.le⟩
    have hle : q ≤ p := Finset.le_max' S q hq_mem
    omega
  have hpr_le : (p : ℝ) ^ θ ≤ (n : ℝ) ^ θ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_le) hθ0
  have h12 : (n : ℝ) ^ θ ≤ (n : ℝ) ^ δ / 12 := rpow_le_rpow_div_twelve hθδ hn12
  have hnq_r : (n : ℝ) < (q : ℝ) := by exact_mod_cast hnq
  exact ⟨p, hp_pr, hp_le, by linarith⟩

/-- Baker–Harman–Pintz prime-gap bound with exponent `21/40`. -/
def H1 : Prop :=
  ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ (p : ℝ) + (p : ℝ) ^ ((21 : ℝ) / 40)

/-- Huxley prime-gap bound with exponent `7/12`. -/
def H2 : Prop :=
  ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ (p : ℝ) + (p : ℝ) ^ ((7 : ℝ) / 12)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 δ _ hlow _
  by_cases hmid : δ ≤ (7 : ℝ) / 12
  · exact short_interval_of_prime_gap ((21 : ℝ) / 40) δ (by norm_num) hlow h1
  · exact short_interval_of_prime_gap ((7 : ℝ) / 12) δ (by norm_num) (by linarith) h2

end OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1
