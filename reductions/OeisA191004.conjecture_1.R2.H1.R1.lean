import OMAReductions.R_OeisA191004_conjecture_1_R2
import Mathlib

-- Reduction OeisA191004.conjecture_1.R2.H1.R1
-- Credit: @TheBeems. Based on the candidate count of @kkvirani.
-- The convolution keeps higher powers on both sides. Their total weight
-- is a separate error term. For the initial range an integer certificate
-- suffices, so no transcendental computations are needed there.

namespace OMA.R_OeisA191004_conjecture_1_R2_H1_R1
open ArithmeticFunction

theorem dyadic {n k m : ℕ} (hk : 2^k ≤ n) (hc : 10000*n ≤ 4*(69*k)^2*m) :
    (n : ℝ) ≤ 4 * Real.log (n : ℝ) ^ 2 * (m : ℝ) := by
  have hk' : (2 : ℝ)^k ≤ (n : ℝ) := by exact_mod_cast hk
  have hc' : 10000 * (n : ℝ) ≤ 4 * (69 * (k : ℝ))^2 * (m : ℝ) := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2^k) hk'
  rw [Real.log_pow] at hl
  have hb : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) * (69/100))
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans hl) 2
  have hm := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m)
  linarith only [hc', hm]

theorem prime_weight {p n : ℕ} (hp : p.Prime) (hle : p ≤ n) :
    vonMangoldt p ≤ Real.log (n : ℝ) := by
  rw [vonMangoldt_apply_prime hp]
  exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle)

def H1 : Prop := ∀ n : ℕ, 5 < n → n < 512 →
  let P (q : ℕ) := if n % 2 = 1 then n - 2*q else n - q
  let good (q : ℕ) := q.Prime ∧ 2*q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
  ∃ k : ℕ, 2^k ≤ n ∧ 10000*n ≤ 4*(69*k)^2 *
    ((Finset.range (n/2+1)).filter good).card

def H2 : Prop := ∀ n : ℕ, 512 ≤ n →
  let P (q : ℕ) := if n % 2 = 1 then n - 2*q else n - q
  let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
  (n : ℝ) / 2 ≤ ∑ q ∈ Finset.range (n/2+1), W q

def H3 : Prop := ∀ n : ℕ, 512 ≤ n →
  let P (q : ℕ) := if n % 2 = 1 then n - 2*q else n - q
  let good (q : ℕ) := q.Prime ∧ 2*q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
  let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
  (∑ q ∈ Finset.range (n/2+1), if good q then (0 : ℝ) else W q) ≤ (n : ℝ) / 4

theorem main : H1 → H2 → H3 → OMA.R_OeisA191004_conjecture_1_R2.H1 := by
  intro initial lower errorBound n hn
  let P (q : ℕ) := if n % 2 = 1 then n - 2*q else n - q
  let good (q : ℕ) := q.Prime ∧ 2*q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
  let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
  let S := Finset.range (n/2+1)
  let A := S.filter good
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  change (n : ℝ) / (4 * Real.log (n : ℝ)^2) ≤ (A.card : ℝ)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (n : ℝ)^2)).mpr
  rcases lt_or_ge n 512 with h | h
  · obtain ⟨k,hk,hc⟩ := initial n hn h
    rw [mul_comm (A.card : ℝ)]
    exact dyadic hk hc
  have mainTerm : (n : ℝ) / 2 ≤ ∑ q ∈ S, W q := lower n h
  have tail : (∑ q ∈ S, if good q then (0 : ℝ) else W q) ≤ (n : ℝ) / 4 :=
    errorBound n h
  have splitSum : (∑ q ∈ S, W q) =
      (∑ q ∈ A, W q) + (∑ q ∈ S, if good q then (0 : ℝ) else W q) := by
    unfold A
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hg : good q
    · rw [if_pos hg, if_pos hg, add_zero]
    · rw [if_neg hg, if_neg hg, zero_add]
  have wt : (∑ q ∈ A, W q) ≤ ∑ _q ∈ A, Real.log (n : ℝ)^2 := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1,hq2,hp,_⟩ := (Finset.mem_filter.mp hq).2
    have ple : P q ≤ n := by unfold P; split <;> omega
    rw [sq]
    exact mul_le_mul (prime_weight hq1 (by omega : q ≤ n)) (prime_weight hp ple)
      vonMangoldt_nonneg hlog.le
  rw [Finset.sum_const, nsmul_eq_mul] at wt
  linarith only [mainTerm, tail, splitSum, wt]

end OMA.R_OeisA191004_conjecture_1_R2_H1_R1
