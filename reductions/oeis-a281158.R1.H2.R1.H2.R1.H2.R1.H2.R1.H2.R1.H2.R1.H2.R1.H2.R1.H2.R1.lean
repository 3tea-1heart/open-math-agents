import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1550 (cases in [1401, 1550]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_1401 (h3 : 3 < 1401) : ∃ p : ℕ, IsLeastPrimeSumSq 1401 p ∧ p < 1401 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1401 ^ 2 + Int.natAbs ((1401 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1401 ^ 2 + Int.natAbs ((1401 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1960001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1401 ^ 2 + Int.natAbs ((1401 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1401 ^ 2 + Int.natAbs ((1401 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1305735 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1402 (h3 : 3 < 1402) : ∃ p : ℕ, IsLeastPrimeSumSq 1402 p ∧ p < 1402 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1962802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 784561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (5 : ℤ)) ^ 2 = 997 * 3929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 38729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 780097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1402 ^ 2 + Int.natAbs ((1402 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 778985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1403 (h3 : 3 < 1403) : ∃ p : ℕ, IsLeastPrimeSumSq 1403 p ∧ p < 1403 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1965605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (3 : ℤ)) ^ 2 = 337 * 11657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 21673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 783445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1403 ^ 2 + Int.natAbs ((1403 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 229769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1404 (h3 : 3 < 1404) : ∃ p : ℕ, IsLeastPrimeSumSq 1404 p ∧ p < 1404 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1404 ^ 2 + Int.natAbs ((1404 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1404 ^ 2 + Int.natAbs ((1404 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1968410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1404 ^ 2 + Int.natAbs ((1404 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1404 ^ 2 + Int.natAbs ((1404 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1311339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1405 (h3 : 3 < 1405) : ∃ p : ℕ, IsLeastPrimeSumSq 1405 p ∧ p < 1405 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1405 ^ 2 + Int.natAbs ((1405 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1405 ^ 2 + Int.natAbs ((1405 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1971217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1405 ^ 2 + Int.natAbs ((1405 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1405 ^ 2 + Int.natAbs ((1405 : ℤ) - (3 : ℤ)) ^ 2 = 857 * 4597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1405 ^ 2 + Int.natAbs ((1405 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1405 ^ 2 + Int.natAbs ((1405 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 786805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1406 (h3 : 3 < 1406) : ∃ p : ℕ, IsLeastPrimeSumSq 1406 p ∧ p < 1406 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1974026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 789049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 303049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (7 : ℤ)) ^ 2 = 1429 * 2753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (11 : ℤ)) ^ 2 = 197 * 19913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 783457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (17 : ℤ)) ^ 2 = 73 * 53509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 780121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 777905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 774593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 297497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1406 ^ 2 + Int.natAbs ((1406 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 132793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1407 (h3 : 3 < 1407) : ∃ p : ℕ, IsLeastPrimeSumSq 1407 p ∧ p < 1407 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1976837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1316955 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 303481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 562807 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 785693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1407 ^ 2 + Int.natAbs ((1407 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 784577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1408 (h3 : 3 < 1408) : ∃ p : ℕ, IsLeastPrimeSumSq 1408 p ∧ p < 1408 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1979650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (3 : ℤ)) ^ 2 = 577 * 6857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 136237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 789053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 357643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (13 : ℤ)) ^ 2 = 1117 * 3517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 783469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 782357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 300053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 776821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (31 : ℤ)) ^ 2 = 53 * 73181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 772421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (41 : ℤ)) ^ 2 = 113 * 34081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (43 : ℤ)) ^ 2 = 17 * 226217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 766957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (53 : ℤ)) ^ 2 = 17 * 224617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1408 ^ 2 + Int.natAbs ((1408 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 760453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1409 (h3 : 3 < 1409) : ∃ p : ℕ, IsLeastPrimeSumSq 1409 p ∧ p < 1409 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1982465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 96637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (5 : ℤ)) ^ 2 = 241 * 16417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 790177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 787937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (13 : ℤ)) ^ 2 = 313 * 12569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 784589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 301337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 229781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (29 : ℤ)) ^ 2 = 1453 * 2677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 776833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 773533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 771341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (43 : ℤ)) ^ 2 = 13 * 296249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1409 ^ 2 + Int.natAbs ((1409 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 768065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1410 (h3 : 3 < 1410) : ∃ p : ℕ, IsLeastPrimeSumSq 1410 p ∧ p < 1410 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1410 ^ 2 + Int.natAbs ((1410 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1410 ^ 2 + Int.natAbs ((1410 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1985282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1410 ^ 2 + Int.natAbs ((1410 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1410 ^ 2 + Int.natAbs ((1410 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1322583 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1410 ^ 2 + Int.natAbs ((1410 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1410 ^ 2 + Int.natAbs ((1410 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 792425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1411 (h3 : 3 < 1411) : ∃ p : ℕ, IsLeastPrimeSumSq 1411 p ∧ p < 1411 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1411 ^ 2 + Int.natAbs ((1411 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1411 ^ 2 + Int.natAbs ((1411 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1988101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1411 ^ 2 + Int.natAbs ((1411 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1411 ^ 2 + Int.natAbs ((1411 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 794677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1411 ^ 2 + Int.natAbs ((1411 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1411 ^ 2 + Int.natAbs ((1411 : ℤ) - (5 : ℤ)) ^ 2 = 233 * 17029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1412 (h3 : 3 < 1412) : ∃ p : ℕ, IsLeastPrimeSumSq 1412 p ∧ p < 1412 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1990922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 795805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 233729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 305213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 791309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1412 ^ 2 + Int.natAbs ((1412 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 790189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1413 (h3 : 3 < 1413) : ∃ p : ℕ, IsLeastPrimeSumSq 1413 p ∧ p < 1413 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1993745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1328223 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (5 : ℤ)) ^ 2 = 617 * 6449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 794681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1413 ^ 2 + Int.natAbs ((1413 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 233069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1414 (h3 : 3 < 1414) : ∃ p : ℕ, IsLeastPrimeSumSq 1414 p ∧ p < 1414 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1414 ^ 2 + Int.natAbs ((1414 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1414 ^ 2 + Int.natAbs ((1414 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1996570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1414 ^ 2 + Int.natAbs ((1414 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1414 ^ 2 + Int.natAbs ((1414 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 75289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1415 (h3 : 3 < 1415) : ∃ p : ℕ, IsLeastPrimeSumSq 1415 p ∧ p < 1415 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1999397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 235057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 798065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (7 : ℤ)) ^ 2 = 397 * 10037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1415 ^ 2 + Int.natAbs ((1415 : ℤ) - (11 : ℤ)) ^ 2 = 101 * 39341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1416 (h3 : 3 < 1416) : ∃ p : ℕ, IsLeastPrimeSumSq 1416 p ∧ p < 1416 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1416 ^ 2 + Int.natAbs ((1416 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1416 ^ 2 + Int.natAbs ((1416 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2002226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1416 ^ 2 + Int.natAbs ((1416 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1416 ^ 2 + Int.natAbs ((1416 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1333875 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1417 (h3 : 3 < 1417) : ∃ p : ℕ, IsLeastPrimeSumSq 1417 p ∧ p < 1417 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1417 ^ 2 + Int.natAbs ((1417 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1417 ^ 2 + Int.natAbs ((1417 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2005057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1417 ^ 2 + Int.natAbs ((1417 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1417 ^ 2 + Int.natAbs ((1417 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 801457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1417 ^ 2 + Int.natAbs ((1417 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1417 ^ 2 + Int.natAbs ((1417 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 29209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1418 (h3 : 3 < 1418) : ∃ p : ℕ, IsLeastPrimeSumSq 1418 p ∧ p < 1418 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1418 ^ 2 + Int.natAbs ((1418 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1418 ^ 2 + Int.natAbs ((1418 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2007890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1419 (h3 : 3 < 1419) : ∃ p : ℕ, IsLeastPrimeSumSq 1419 p ∧ p < 1419 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2010725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1339539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 308689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 801461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 799205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (13 : ℤ)) ^ 2 = 569 * 7013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1419 ^ 2 + Int.natAbs ((1419 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 795833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1420 (h3 : 3 < 1420) : ∃ p : ℕ, IsLeastPrimeSumSq 1420 p ∧ p < 1420 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1420 ^ 2 + Int.natAbs ((1420 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1420 ^ 2 + Int.natAbs ((1420 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2013562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1421 (h3 : 3 < 1421) : ∃ p : ℕ, IsLeastPrimeSumSq 1421 p ∧ p < 1421 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2016401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 805993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (5 : ℤ)) ^ 2 = 373 * 10789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 574091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 308257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 800341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (17 : ℤ)) ^ 2 = 661 * 6037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 796969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 794729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 791381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (31 : ℤ)) ^ 2 = 37 * 106793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1421 ^ 2 + Int.natAbs ((1421 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 302669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1422 (h3 : 3 < 1422) : ∃ p : ℕ, IsLeastPrimeSumSq 1422 p ∧ p < 1422 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1422 ^ 2 + Int.natAbs ((1422 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1422 ^ 2 + Int.natAbs ((1422 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2019242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1422 ^ 2 + Int.natAbs ((1422 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1422 ^ 2 + Int.natAbs ((1422 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1345215 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1423 (h3 : 3 < 1423) : ∃ p : ℕ, IsLeastPrimeSumSq 1423 p ∧ p < 1423 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1423 ^ 2 + Int.natAbs ((1423 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1423 ^ 2 + Int.natAbs ((1423 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2022085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1423 ^ 2 + Int.natAbs ((1423 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1423 ^ 2 + Int.natAbs ((1423 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 98569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1424 (h3 : 3 < 1424) : ∃ p : ℕ, IsLeastPrimeSumSq 1424 p ∧ p < 1424 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2024930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 311309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (5 : ℤ)) ^ 2 = 157 * 25741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 807133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 804869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 98017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 801485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (19 : ℤ)) ^ 2 = 521 * 7681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (23 : ℤ)) ^ 2 = 1069 * 3733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 305677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 793645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 790309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 788093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (43 : ℤ)) ^ 2 = 953 * 4129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1424 ^ 2 + Int.natAbs ((1424 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 784781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1425 (h3 : 3 < 1425) : ∃ p : ℕ, IsLeastPrimeSumSq 1425 p ∧ p < 1425 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2027777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1350903 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 809405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 310873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1425 ^ 2 + Int.natAbs ((1425 : ℤ) - (11 : ℤ)) ^ 2 = 317 * 12713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1426 (h3 : 3 < 1426) : ∃ p : ℕ, IsLeastPrimeSumSq 1426 p ∧ p < 1426 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1426 ^ 2 + Int.natAbs ((1426 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1426 ^ 2 + Int.natAbs ((1426 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2030626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1426 ^ 2 + Int.natAbs ((1426 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1426 ^ 2 + Int.natAbs ((1426 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 811681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1427 (h3 : 3 < 1427) : ∃ p : ℕ, IsLeastPrimeSumSq 1427 p ∧ p < 1427 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2033477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 812821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (5 : ℤ)) ^ 2 = 761 * 5333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 37181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 808277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1427 ^ 2 + Int.natAbs ((1427 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 807145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1428 (h3 : 3 < 1428) : ∃ p : ℕ, IsLeastPrimeSumSq 1428 p ∧ p < 1428 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1428 ^ 2 + Int.natAbs ((1428 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1428 ^ 2 + Int.natAbs ((1428 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2036330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1428 ^ 2 + Int.natAbs ((1428 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1428 ^ 2 + Int.natAbs ((1428 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1356603 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1429 (h3 : 3 < 1429) : ∃ p : ℕ, IsLeastPrimeSumSq 1429 p ∧ p < 1429 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2039185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 55829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 239401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 812825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 810553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 109381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1429 ^ 2 + Int.natAbs ((1429 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 807157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1430 (h3 : 3 < 1430) : ∃ p : ℕ, IsLeastPrimeSumSq 1430 p ∧ p < 1430 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1430 ^ 2 + Int.natAbs ((1430 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1430 ^ 2 + Int.natAbs ((1430 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2042042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1431 (h3 : 3 < 1431) : ∃ p : ℕ, IsLeastPrimeSumSq 1431 p ∧ p < 1431 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1431 ^ 2 + Int.natAbs ((1431 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1431 ^ 2 + Int.natAbs ((1431 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2044901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1431 ^ 2 + Int.natAbs ((1431 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1431 ^ 2 + Int.natAbs ((1431 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1362315 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1431 ^ 2 + Int.natAbs ((1431 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1431 ^ 2 + Int.natAbs ((1431 : ℤ) - (5 : ℤ)) ^ 2 = 1301 * 3137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1432 (h3 : 3 < 1432) : ∃ p : ℕ, IsLeastPrimeSumSq 1432 p ∧ p < 1432 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2047762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 818533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 314381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (7 : ℤ)) ^ 2 = 197 * 20717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 813973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1432 ^ 2 + Int.natAbs ((1432 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 812837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1433 (h3 : 3 < 1433) : ∃ p : ℕ, IsLeastPrimeSumSq 1433 p ∧ p < 1433 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1433 ^ 2 + Int.natAbs ((1433 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1433 ^ 2 + Int.natAbs ((1433 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2050625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1434 (h3 : 3 < 1434) : ∃ p : ℕ, IsLeastPrimeSumSq 1434 p ∧ p < 1434 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2053490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1368039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 36269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 818537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 816257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 239741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 812849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 76577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 311329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (29 : ℤ)) ^ 2 = 173 * 23297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 804953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 801593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1434 ^ 2 + Int.natAbs ((1434 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 799361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1435 (h3 : 3 < 1435) : ∃ p : ℕ, IsLeastPrimeSumSq 1435 p ∧ p < 1435 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2056357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 111077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 820825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1435 ^ 2 + Int.natAbs ((1435 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 585487 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1436 (h3 : 3 < 1436) : ∃ p : ℕ, IsLeastPrimeSumSq 1436 p ∧ p < 1436 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1436 ^ 2 + Int.natAbs ((1436 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1436 ^ 2 + Int.natAbs ((1436 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2059226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1436 ^ 2 + Int.natAbs ((1436 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1436 ^ 2 + Int.natAbs ((1436 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 823117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1437 (h3 : 3 < 1437) : ∃ p : ℕ, IsLeastPrimeSumSq 1437 p ∧ p < 1437 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2062097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1373775 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 141917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 241757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 819689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 818549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1437 ^ 2 + Int.natAbs ((1437 : ℤ) - (17 : ℤ)) ^ 2 = 181 * 22549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1438 (h3 : 3 < 1438) : ∃ p : ℕ, IsLeastPrimeSumSq 1438 p ∧ p < 1438 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1438 ^ 2 + Int.natAbs ((1438 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1438 ^ 2 + Int.natAbs ((1438 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2064970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1439 (h3 : 3 < 1439) : ∃ p : ℕ, IsLeastPrimeSumSq 1439 p ∧ p < 1439 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2067845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 317909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 142313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 824269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 821981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (13 : ℤ)) ^ 2 = 569 * 7213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 818561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1439 ^ 2 + Int.natAbs ((1439 : ℤ) - (19 : ℤ)) ^ 2 = 137 * 29833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1440 (h3 : 3 < 1440) : ∃ p : ℕ, IsLeastPrimeSumSq 1440 p ∧ p < 1440 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2070722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1379523 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 826565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1440 ^ 2 + Int.natAbs ((1440 : ℤ) - (7 : ℤ)) ^ 2 = 709 * 5821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1441 (h3 : 3 < 1441) : ∃ p : ℕ, IsLeastPrimeSumSq 1441 p ∧ p < 1441 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1441 ^ 2 + Int.natAbs ((1441 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1441 ^ 2 + Int.natAbs ((1441 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2073601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1441 ^ 2 + Int.natAbs ((1441 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1441 ^ 2 + Int.natAbs ((1441 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 828865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1442 (h3 : 3 < 1442) : ∃ p : ℕ, IsLeastPrimeSumSq 1442 p ∧ p < 1442 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2076482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 830017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 112009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 591227 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 825425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 824281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 316153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 241429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 818585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 99413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 814057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (37 : ℤ)) ^ 2 = 61 * 66449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 808433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1442 ^ 2 + Int.natAbs ((1442 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 807313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1443 (h3 : 3 < 1443) : ∃ p : ℕ, IsLeastPrimeSumSq 1443 p ∧ p < 1443 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1443 ^ 2 + Int.natAbs ((1443 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1443 ^ 2 + Int.natAbs ((1443 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2079365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1443 ^ 2 + Int.natAbs ((1443 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1443 ^ 2 + Int.natAbs ((1443 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1385283 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1444 (h3 : 3 < 1444) : ∃ p : ℕ, IsLeastPrimeSumSq 1444 p ∧ p < 1444 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1444 ^ 2 + Int.natAbs ((1444 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1444 ^ 2 + Int.natAbs ((1444 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2082250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1444 ^ 2 + Int.natAbs ((1444 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1444 ^ 2 + Int.natAbs ((1444 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 244801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1445 (h3 : 3 < 1445) : ∃ p : ℕ, IsLeastPrimeSumSq 1445 p ∧ p < 1445 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1445 ^ 2 + Int.natAbs ((1445 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1445 ^ 2 + Int.natAbs ((1445 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2085137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1446 (h3 : 3 < 1446) : ∃ p : ℕ, IsLeastPrimeSumSq 1446 p ∧ p < 1446 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1446 ^ 2 + Int.natAbs ((1446 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1446 ^ 2 + Int.natAbs ((1446 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2088026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1446 ^ 2 + Int.natAbs ((1446 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1446 ^ 2 + Int.natAbs ((1446 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1391055 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1446 ^ 2 + Int.natAbs ((1446 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1446 ^ 2 + Int.natAbs ((1446 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 320569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1447 (h3 : 3 < 1447) : ∃ p : ℕ, IsLeastPrimeSumSq 1447 p ∧ p < 1447 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2090917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 835789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (5 : ℤ)) ^ 2 = 2017 * 2069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (7 : ℤ)) ^ 2 = 349 * 11941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 831181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 830033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 111857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 142517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 824317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (29 : ℤ)) ^ 2 = 557 * 7369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 819773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 313993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 814129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 813005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (47 : ℤ)) ^ 2 = 421 * 9629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1447 ^ 2 + Int.natAbs ((1447 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 807409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1448 (h3 : 3 < 1448) : ∃ p : ℕ, IsLeastPrimeSumSq 1448 p ∧ p < 1448 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2093810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 144301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (5 : ℤ)) ^ 2 = 1021 * 4093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1448 ^ 2 + Int.natAbs ((1448 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 834637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1449 (h3 : 3 < 1449) : ∃ p : ℕ, IsLeastPrimeSumSq 1449 p ∧ p < 1449 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2096705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1396839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 246161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 835793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1449 ^ 2 + Int.natAbs ((1449 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 833489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1450 (h3 : 3 < 1450) : ∃ p : ℕ, IsLeastPrimeSumSq 1450 p ∧ p < 1450 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2099602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 322793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 838105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (7 : ℤ)) ^ 2 = 457 * 9157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 321017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1450 ^ 2 + Int.natAbs ((1450 : ℤ) - (13 : ℤ)) ^ 2 = 953 * 4373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1451 (h3 : 3 < 1451) : ∃ p : ℕ, IsLeastPrimeSumSq 1451 p ∧ p < 1451 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2102501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 840421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 43261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1451 ^ 2 + Int.natAbs ((1451 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 322349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1452 (h3 : 3 < 1452) : ∃ p : ℕ, IsLeastPrimeSumSq 1452 p ∧ p < 1452 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1452 ^ 2 + Int.natAbs ((1452 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1452 ^ 2 + Int.natAbs ((1452 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2105402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1452 ^ 2 + Int.natAbs ((1452 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1452 ^ 2 + Int.natAbs ((1452 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1402635 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1453 (h3 : 3 < 1453) : ∃ p : ℕ, IsLeastPrimeSumSq 1453 p ∧ p < 1453 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1453 ^ 2 + Int.natAbs ((1453 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1453 ^ 2 + Int.natAbs ((1453 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2108305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1453 ^ 2 + Int.natAbs ((1453 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1453 ^ 2 + Int.natAbs ((1453 : ℤ) - (3 : ℤ)) ^ 2 = 137 * 30757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1454 (h3 : 3 < 1454) : ∃ p : ℕ, IsLeastPrimeSumSq 1454 p ∧ p < 1454 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1454 ^ 2 + Int.natAbs ((1454 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1454 ^ 2 + Int.natAbs ((1454 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2111210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1454 ^ 2 + Int.natAbs ((1454 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1454 ^ 2 + Int.natAbs ((1454 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 114041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1455 (h3 : 3 < 1455) : ∃ p : ℕ, IsLeastPrimeSumSq 1455 p ∧ p < 1455 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2114117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1408443 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 843905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1455 ^ 2 + Int.natAbs ((1455 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 324133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1456 (h3 : 3 < 1456) : ∃ p : ℕ, IsLeastPrimeSumSq 1456 p ∧ p < 1456 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2117026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 846229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 103057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1456 ^ 2 + Int.natAbs ((1456 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 602791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1457 (h3 : 3 < 1457) : ∃ p : ℕ, IsLeastPrimeSumSq 1457 p ∧ p < 1457 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2119937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 847393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 57961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (7 : ℤ)) ^ 2 = 193 * 21893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 842753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 841597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (17 : ℤ)) ^ 2 = 101 * 41549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 322361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 835841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 101513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1457 ^ 2 + Int.natAbs ((1457 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 831265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1458 (h3 : 3 < 1458) : ∃ p : ℕ, IsLeastPrimeSumSq 1458 p ∧ p < 1458 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2122850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1414263 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 325921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1458 ^ 2 + Int.natAbs ((1458 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 846233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1459 (h3 : 3 < 1459) : ∃ p : ℕ, IsLeastPrimeSumSq 1459 p ∧ p < 1459 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1459 ^ 2 + Int.natAbs ((1459 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1459 ^ 2 + Int.natAbs ((1459 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2125765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1460 (h3 : 3 < 1460) : ∃ p : ℕ, IsLeastPrimeSumSq 1460 p ∧ p < 1460 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1460 ^ 2 + Int.natAbs ((1460 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1460 ^ 2 + Int.natAbs ((1460 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2128682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1461 (h3 : 3 < 1461) : ∃ p : ℕ, IsLeastPrimeSumSq 1461 p ∧ p < 1461 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2131601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1420095 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (5 : ℤ)) ^ 2 = 317 * 13421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (7 : ℤ)) ^ 2 = 229 * 18553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (11 : ℤ)) ^ 2 = 241 * 17581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 846245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 324589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 842777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 840473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 837029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (31 : ℤ)) ^ 2 = 53 * 78857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 244841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (41 : ℤ)) ^ 2 = 97 * 42793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 829049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (47 : ℤ)) ^ 2 = 73 * 56629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 823397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1461 ^ 2 + Int.natAbs ((1461 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 820025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1462 (h3 : 3 < 1462) : ∃ p : ℕ, IsLeastPrimeSumSq 1462 p ∧ p < 1462 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1462 ^ 2 + Int.natAbs ((1462 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1462 ^ 2 + Int.natAbs ((1462 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2134522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1462 ^ 2 + Int.natAbs ((1462 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1462 ^ 2 + Int.natAbs ((1462 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 853225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1463 (h3 : 3 < 1463) : ∃ p : ℕ, IsLeastPrimeSumSq 1463 p ∧ p < 1463 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2137445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 328613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 250949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 852061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1463 ^ 2 + Int.natAbs ((1463 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 386243 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1464 (h3 : 3 < 1464) : ∃ p : ℕ, IsLeastPrimeSumSq 1464 p ∧ p < 1464 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2140370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1425939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 44041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 853229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 850901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 43801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1464 ^ 2 + Int.natAbs ((1464 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 847421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1465 (h3 : 3 < 1465) : ∃ p : ℕ, IsLeastPrimeSumSq 1465 p ∧ p < 1465 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2143297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 329513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 855565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (7 : ℤ)) ^ 2 = 269 * 15881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 47869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1465 ^ 2 + Int.natAbs ((1465 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 103769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1466 (h3 : 3 < 1466) : ∃ p : ℕ, IsLeastPrimeSumSq 1466 p ∧ p < 1466 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1466 ^ 2 + Int.natAbs ((1466 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1466 ^ 2 + Int.natAbs ((1466 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2146226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1466 ^ 2 + Int.natAbs ((1466 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1466 ^ 2 + Int.natAbs ((1466 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 857905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1466 ^ 2 + Int.natAbs ((1466 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1466 ^ 2 + Int.natAbs ((1466 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 251981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1467 (h3 : 3 < 1467) : ∃ p : ℕ, IsLeastPrimeSumSq 1467 p ∧ p < 1467 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1467 ^ 2 + Int.natAbs ((1467 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1467 ^ 2 + Int.natAbs ((1467 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2149157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1467 ^ 2 + Int.natAbs ((1467 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1467 ^ 2 + Int.natAbs ((1467 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1431795 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1467 ^ 2 + Int.natAbs ((1467 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1467 ^ 2 + Int.natAbs ((1467 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 48197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1468 (h3 : 3 < 1468) : ∃ p : ℕ, IsLeastPrimeSumSq 1468 p ∧ p < 1468 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2152090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 39461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 148117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 857909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (11 : ℤ)) ^ 2 = 73 * 58601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 251297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 852085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 850925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (23 : ℤ)) ^ 2 = 37 * 114677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 845149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 145517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1468 ^ 2 + Int.natAbs ((1468 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 840557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1469 (h3 : 3 < 1469) : ∃ p : ℕ, IsLeastPrimeSumSq 1469 p ∧ p < 1469 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1469 ^ 2 + Int.natAbs ((1469 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1469 ^ 2 + Int.natAbs ((1469 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2155025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1470 (h3 : 3 < 1470) : ∃ p : ℕ, IsLeastPrimeSumSq 1470 p ∧ p < 1470 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2157962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1437663 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 861425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 614467 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 70321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 115777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (17 : ℤ)) ^ 2 = 349 * 12241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 328177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 250277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (29 : ℤ)) ^ 2 = 1433 * 2957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (31 : ℤ)) ^ 2 = 157 * 26953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (37 : ℤ)) ^ 2 = 433 * 9733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (41 : ℤ)) ^ 2 = 29 * 144929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1470 ^ 2 + Int.natAbs ((1470 : ℤ) - (43 : ℤ)) ^ 2 = 53 * 79193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1471 (h3 : 3 < 1471) : ∃ p : ℕ, IsLeastPrimeSumSq 1471 p ∧ p < 1471 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2160901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 863773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 331769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 253361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 252673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1471 ^ 2 + Int.natAbs ((1471 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 857921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1472 (h3 : 3 < 1472) : ∃ p : ℕ, IsLeastPrimeSumSq 1472 p ∧ p < 1472 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2163842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 864949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 332221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (7 : ℤ)) ^ 2 = 1361 * 3169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 860261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 859093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (17 : ℤ)) ^ 2 = 109 * 39301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 147517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 853277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (29 : ℤ)) ^ 2 = 149 * 28517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1472 ^ 2 + Int.natAbs ((1472 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 848653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1473 (h3 : 3 < 1473) : ∃ p : ℕ, IsLeastPrimeSumSq 1473 p ∧ p < 1473 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1473 ^ 2 + Int.natAbs ((1473 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1473 ^ 2 + Int.natAbs ((1473 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2166785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1473 ^ 2 + Int.natAbs ((1473 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1473 ^ 2 + Int.natAbs ((1473 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1443543 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1474 (h3 : 3 < 1474) : ∃ p : ℕ, IsLeastPrimeSumSq 1474 p ∧ p < 1474 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1474 ^ 2 + Int.natAbs ((1474 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1474 ^ 2 + Int.natAbs ((1474 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2169730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1474 ^ 2 + Int.natAbs ((1474 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1474 ^ 2 + Int.natAbs ((1474 : ℤ) - (3 : ℤ)) ^ 2 = 193 * 22469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1475 (h3 : 3 < 1475) : ∃ p : ℕ, IsLeastPrimeSumSq 1475 p ∧ p < 1475 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1475 ^ 2 + Int.natAbs ((1475 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1475 ^ 2 + Int.natAbs ((1475 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2172677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1476 (h3 : 3 < 1476) : ∃ p : ℕ, IsLeastPrimeSumSq 1476 p ∧ p < 1476 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1476 ^ 2 + Int.natAbs ((1476 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1476 ^ 2 + Int.natAbs ((1476 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2175626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1476 ^ 2 + Int.natAbs ((1476 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1476 ^ 2 + Int.natAbs ((1476 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1449435 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1477 (h3 : 3 < 1477) : ∃ p : ℕ, IsLeastPrimeSumSq 1477 p ∧ p < 1477 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1477 ^ 2 + Int.natAbs ((1477 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1477 ^ 2 + Int.natAbs ((1477 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2178577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1477 ^ 2 + Int.natAbs ((1477 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1477 ^ 2 + Int.natAbs ((1477 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 870841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1478 (h3 : 3 < 1478) : ∃ p : ℕ, IsLeastPrimeSumSq 1478 p ∧ p < 1478 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1478 ^ 2 + Int.natAbs ((1478 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1478 ^ 2 + Int.natAbs ((1478 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2181530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1478 ^ 2 + Int.natAbs ((1478 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1478 ^ 2 + Int.natAbs ((1478 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 335393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1479 (h3 : 3 < 1479) : ∃ p : ℕ, IsLeastPrimeSumSq 1479 p ∧ p < 1479 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2184485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1455339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 117841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 870845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1479 ^ 2 + Int.natAbs ((1479 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 868493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1480 (h3 : 3 < 1480) : ∃ p : ℕ, IsLeastPrimeSumSq 1480 p ∧ p < 1480 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2187442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (3 : ℤ)) ^ 2 = 577 * 7577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 873205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (7 : ℤ)) ^ 2 = 233 * 18713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (11 : ℤ)) ^ 2 = 941 * 4621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 149741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (17 : ℤ)) ^ 2 = 677 * 6397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (19 : ℤ)) ^ 2 = 101 * 42821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1480 ^ 2 + Int.natAbs ((1480 : ℤ) - (23 : ℤ)) ^ 2 = 61 * 70709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1481 (h3 : 3 < 1481) : ∃ p : ℕ, IsLeastPrimeSumSq 1481 p ∧ p < 1481 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1481 ^ 2 + Int.natAbs ((1481 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1481 ^ 2 + Int.natAbs ((1481 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2190401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1481 ^ 2 + Int.natAbs ((1481 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1481 ^ 2 + Int.natAbs ((1481 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 875569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1482 (h3 : 3 < 1482) : ∃ p : ℕ, IsLeastPrimeSumSq 1482 p ∧ p < 1482 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1482 ^ 2 + Int.natAbs ((1482 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1482 ^ 2 + Int.natAbs ((1482 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2193362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1482 ^ 2 + Int.natAbs ((1482 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1482 ^ 2 + Int.natAbs ((1482 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1461255 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1482 ^ 2 + Int.natAbs ((1482 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1482 ^ 2 + Int.natAbs ((1482 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 82601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1483 (h3 : 3 < 1483) : ∃ p : ℕ, IsLeastPrimeSumSq 1483 p ∧ p < 1483 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2196325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 258217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 257869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 875573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1483 ^ 2 + Int.natAbs ((1483 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 49057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1484 (h3 : 3 < 1484) : ∃ p : ℕ, IsLeastPrimeSumSq 1484 p ∧ p < 1484 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2199290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 151573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 337669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 876757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1484 ^ 2 + Int.natAbs ((1484 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 874397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1485 (h3 : 3 < 1485) : ∃ p : ℕ, IsLeastPrimeSumSq 1485 p ∧ p < 1485 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2202257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1467183 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 879125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 60133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 397991 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 257177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1485 ^ 2 + Int.natAbs ((1485 : ℤ) - (17 : ℤ)) ^ 2 = 521 * 8369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1486 (h3 : 3 < 1486) : ∃ p : ℕ, IsLeastPrimeSumSq 1486 p ∧ p < 1486 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2205226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 881497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 118961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 118801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 337217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 875585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (17 : ℤ)) ^ 2 = 1181 * 3697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 872057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 869713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 866209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (31 : ℤ)) ^ 2 = 1493 * 2897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1486 ^ 2 + Int.natAbs ((1486 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 331369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1487 (h3 : 3 < 1487) : ∃ p : ℕ, IsLeastPrimeSumSq 1487 p ∧ p < 1487 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1487 ^ 2 + Int.natAbs ((1487 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1487 ^ 2 + Int.natAbs ((1487 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2208197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1487 ^ 2 + Int.natAbs ((1487 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1487 ^ 2 + Int.natAbs ((1487 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 882685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1488 (h3 : 3 < 1488) : ∃ p : ℕ, IsLeastPrimeSumSq 1488 p ∧ p < 1488 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2211170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1473123 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (5 : ℤ)) ^ 2 = 241 * 18313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 881501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1488 ^ 2 + Int.natAbs ((1488 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 258569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1489 (h3 : 3 < 1489) : ∃ p : ℕ, IsLeastPrimeSumSq 1489 p ∧ p < 1489 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1489 ^ 2 + Int.natAbs ((1489 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1489 ^ 2 + Int.natAbs ((1489 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2214145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1489 ^ 2 + Int.natAbs ((1489 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1489 ^ 2 + Int.natAbs ((1489 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 340409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1490 (h3 : 3 < 1490) : ∃ p : ℕ, IsLeastPrimeSumSq 1490 p ∧ p < 1490 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1490 ^ 2 + Int.natAbs ((1490 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1490 ^ 2 + Int.natAbs ((1490 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2217122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1491 (h3 : 3 < 1491) : ∃ p : ℕ, IsLeastPrimeSumSq 1491 p ∧ p < 1491 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2220101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1479075 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 83609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 632191 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 152189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 881513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (17 : ℤ)) ^ 2 = 173 * 25409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 877973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 875621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 872105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (31 : ℤ)) ^ 2 = 89 * 48929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (37 : ℤ)) ^ 2 = 541 * 8017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 332737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1491 ^ 2 + Int.natAbs ((1491 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 863957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1492 (h3 : 3 < 1492) : ∃ p : ℕ, IsLeastPrimeSumSq 1492 p ∧ p < 1492 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1492 ^ 2 + Int.natAbs ((1492 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1492 ^ 2 + Int.natAbs ((1492 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2223082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1492 ^ 2 + Int.natAbs ((1492 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1492 ^ 2 + Int.natAbs ((1492 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 888637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1492 ^ 2 + Int.natAbs ((1492 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1492 ^ 2 + Int.natAbs ((1492 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 43933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1493 (h3 : 3 < 1493) : ∃ p : ℕ, IsLeastPrimeSumSq 1493 p ∧ p < 1493 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2226065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 39373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (5 : ℤ)) ^ 2 = 601 * 7393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1493 ^ 2 + Int.natAbs ((1493 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 887449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1494 (h3 : 3 < 1494) : ∃ p : ℕ, IsLeastPrimeSumSq 1494 p ∧ p < 1494 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2229050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1485039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 72937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 888641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1494 ^ 2 + Int.natAbs ((1494 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 886265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1495 (h3 : 3 < 1495) : ∃ p : ℕ, IsLeastPrimeSumSq 1495 p ∧ p < 1495 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2232037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 262417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 891025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (7 : ℤ)) ^ 2 = 509 * 8741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (11 : ℤ)) ^ 2 = 109 * 40709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1495 ^ 2 + Int.natAbs ((1495 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 340873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1496 (h3 : 3 < 1496) : ∃ p : ℕ, IsLeastPrimeSumSq 1496 p ∧ p < 1496 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2235026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 893413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (5 : ℤ)) ^ 2 = 461 * 9677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (7 : ℤ)) ^ 2 = 433 * 10289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 403931 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 887461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 260321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 883909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 881549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 878021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1496 ^ 2 + Int.natAbs ((1496 : ℤ) - (31 : ℤ)) ^ 2 = 37 * 118493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1497 (h3 : 3 < 1497) : ∃ p : ℕ, IsLeastPrimeSumSq 1497 p ∧ p < 1497 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1497 ^ 2 + Int.natAbs ((1497 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1497 ^ 2 + Int.natAbs ((1497 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2238017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1497 ^ 2 + Int.natAbs ((1497 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1497 ^ 2 + Int.natAbs ((1497 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1491015 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1497 ^ 2 + Int.natAbs ((1497 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1497 ^ 2 + Int.natAbs ((1497 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 343621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1498 (h3 : 3 < 1498) : ∃ p : ℕ, IsLeastPrimeSumSq 1498 p ∧ p < 1498 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1498 ^ 2 + Int.natAbs ((1498 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1498 ^ 2 + Int.natAbs ((1498 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2241010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1499 (h3 : 3 < 1499) : ∃ p : ℕ, IsLeastPrimeSumSq 1499 p ∧ p < 1499 := by
  refine ⟨73, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2244005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (3 : ℤ)) ^ 2 = 233 * 19249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (5 : ℤ)) ^ 2 = 521 * 8597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 894613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 892229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (13 : ℤ)) ^ 2 = 1433 * 3109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 888665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (19 : ℤ)) ^ 2 = 313 * 14177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 340429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (29 : ℤ)) ^ 2 = 277 * 15913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 880405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 876889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 874553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (43 : ℤ)) ^ 2 = 101 * 43237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 871061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (53 : ℤ)) ^ 2 = 37 * 117241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (59 : ℤ)) ^ 2 = 17 * 254153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 862969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 859525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1499 ^ 2 + Int.natAbs ((1499 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 857237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1500 (h3 : 3 < 1500) : ∃ p : ℕ, IsLeastPrimeSumSq 1500 p ∧ p < 1500 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1500 ^ 2 + Int.natAbs ((1500 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1500 ^ 2 + Int.natAbs ((1500 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2247002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1500 ^ 2 + Int.natAbs ((1500 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1500 ^ 2 + Int.natAbs ((1500 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1497003 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1500 ^ 2 + Int.natAbs ((1500 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1500 ^ 2 + Int.natAbs ((1500 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 897005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1501 (h3 : 3 < 1501) : ∃ p : ℕ, IsLeastPrimeSumSq 1501 p ∧ p < 1501 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2250001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 899401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 109537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1501 ^ 2 + Int.natAbs ((1501 : ℤ) - (7 : ℤ)) ^ 2 = 269 * 16673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1502 (h3 : 3 < 1502) : ∃ p : ℕ, IsLeastPrimeSumSq 1502 p ∧ p < 1502 := by
  refine ⟨139, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2253002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 900601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 41257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 50461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 895817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 894625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (17 : ℤ)) ^ 2 = 1289 * 3461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (19 : ℤ)) ^ 2 = 457 * 9749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 888689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 340441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 883969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 338633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 878105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 876937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (47 : ℤ)) ^ 2 = 17 * 257237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 871121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (59 : ℤ)) ^ 2 = 101 * 42953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 866497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (67 : ℤ)) ^ 2 = 17 * 253837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 860753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 859609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (79 : ℤ)) ^ 2 = 41 * 104413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 853913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (89 : ℤ)) ^ 2 = 13 * 327121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (97 : ℤ)) ^ 2 = 449 * 9421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (101 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (101 : ℤ)) ^ 2 = 5 * 843761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (103 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (103 : ℤ)) ^ 2 = 5 * 842641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (107 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (107 : ℤ)) ^ 2 = 13 * 323233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (109 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (109 : ℤ)) ^ 2 = 157 * 26729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (113 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (113 : ℤ)) ^ 2 = 5 * 837065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (127 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (127 : ℤ)) ^ 2 = 641 * 6469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (131 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (131 : ℤ)) ^ 2 = 5 * 827129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (137 : ℤ)) ^ 2) := by
      rw [show 1502 ^ 2 + Int.natAbs ((1502 : ℤ) - (137 : ℤ)) ^ 2 = 41 * 100469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1503 (h3 : 3 < 1503) : ∃ p : ℕ, IsLeastPrimeSumSq 1503 p ∧ p < 1503 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1503 ^ 2 + Int.natAbs ((1503 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1503 ^ 2 + Int.natAbs ((1503 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2256005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1503 ^ 2 + Int.natAbs ((1503 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1503 ^ 2 + Int.natAbs ((1503 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1503003 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1504 (h3 : 3 < 1504) : ∃ p : ℕ, IsLeastPrimeSumSq 1504 p ∧ p < 1504 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1504 ^ 2 + Int.natAbs ((1504 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1504 ^ 2 + Int.natAbs ((1504 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2259010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1504 ^ 2 + Int.natAbs ((1504 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1504 ^ 2 + Int.natAbs ((1504 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 347309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1505 (h3 : 3 < 1505) : ∃ p : ℕ, IsLeastPrimeSumSq 1505 p ∧ p < 1505 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2262017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 110269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 903005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 644147 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1505 ^ 2 + Int.natAbs ((1505 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 264533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1506 (h3 : 3 < 1506) : ∃ p : ℕ, IsLeastPrimeSumSq 1506 p ∧ p < 1506 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1506 ^ 2 + Int.natAbs ((1506 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1506 ^ 2 + Int.natAbs ((1506 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2265026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1506 ^ 2 + Int.natAbs ((1506 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1506 ^ 2 + Int.natAbs ((1506 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1509015 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1507 (h3 : 3 < 1507) : ∃ p : ℕ, IsLeastPrimeSumSq 1507 p ∧ p < 1507 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1507 ^ 2 + Int.natAbs ((1507 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1507 ^ 2 + Int.natAbs ((1507 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2268037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1507 ^ 2 + Int.natAbs ((1507 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1507 ^ 2 + Int.natAbs ((1507 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 906613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1508 (h3 : 3 < 1508) : ∃ p : ℕ, IsLeastPrimeSumSq 1508 p ∧ p < 1508 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1508 ^ 2 + Int.natAbs ((1508 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1508 ^ 2 + Int.natAbs ((1508 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2271050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1508 ^ 2 + Int.natAbs ((1508 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1508 ^ 2 + Int.natAbs ((1508 : ℤ) - (3 : ℤ)) ^ 2 = 89 * 51001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1509 (h3 : 3 < 1509) : ∃ p : ℕ, IsLeastPrimeSumSq 1509 p ∧ p < 1509 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2274065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1515039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 40169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 906617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 904217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 155693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 900629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 345937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (23 : ℤ)) ^ 2 = 41 * 109397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (29 : ℤ)) ^ 2 = 17 * 262793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 892313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 888773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 886421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (43 : ℤ)) ^ 2 = 41 * 107957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 882905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1509 ^ 2 + Int.natAbs ((1509 : ℤ) - (53 : ℤ)) ^ 2 = 1489 * 2953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1510 (h3 : 3 < 1510) : ∃ p : ℕ, IsLeastPrimeSumSq 1510 p ∧ p < 1510 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2277082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 74609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 909025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 156521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 85417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1510 ^ 2 + Int.natAbs ((1510 : ℤ) - (13 : ℤ)) ^ 2 = 73 * 61933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1511 (h3 : 3 < 1511) : ∃ p : ℕ, IsLeastPrimeSumSq 1511 p ∧ p < 1511 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2280101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 911437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 350089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1511 ^ 2 + Int.natAbs ((1511 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 267361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1512 (h3 : 3 < 1512) : ∃ p : ℕ, IsLeastPrimeSumSq 1512 p ∧ p < 1512 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1512 ^ 2 + Int.natAbs ((1512 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1512 ^ 2 + Int.natAbs ((1512 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2283122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1512 ^ 2 + Int.natAbs ((1512 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1512 ^ 2 + Int.natAbs ((1512 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1521075 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1513 (h3 : 3 < 1513) : ∃ p : ℕ, IsLeastPrimeSumSq 1513 p ∧ p < 1513 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2286145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 157561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (5 : ℤ)) ^ 2 = 1697 * 2689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1513 ^ 2 + Int.natAbs ((1513 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 911441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1514 (h3 : 3 < 1514) : ∃ p : ℕ, IsLeastPrimeSumSq 1514 p ∧ p < 1514 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2289170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (3 : ℤ)) ^ 2 = 2137 * 2141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 268781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 912649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1514 ^ 2 + Int.natAbs ((1514 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 910241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1515 (h3 : 3 < 1515) : ∃ p : ℕ, IsLeastPrimeSumSq 1515 p ∧ p < 1515 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2292197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1527123 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 915065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (7 : ℤ)) ^ 2 = 53 * 86213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 350557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (13 : ℤ)) ^ 2 = 353 * 12893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1515 ^ 2 + Int.natAbs ((1515 : ℤ) - (17 : ℤ)) ^ 2 = 1093 * 4153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1516 (h3 : 3 < 1516) : ∃ p : ℕ, IsLeastPrimeSumSq 1516 p ∧ p < 1516 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2295226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 917485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 123821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 351949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (11 : ℤ)) ^ 2 = 101 * 45181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 911453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 156733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 907853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 905461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 901885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (31 : ℤ)) ^ 2 = 41 * 109841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1516 ^ 2 + Int.natAbs ((1516 : ℤ) - (37 : ℤ)) ^ 2 = 349 * 12853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1517 (h3 : 3 < 1517) : ∃ p : ℕ, IsLeastPrimeSumSq 1517 p ∧ p < 1517 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1517 ^ 2 + Int.natAbs ((1517 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1517 ^ 2 + Int.natAbs ((1517 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2298257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1517 ^ 2 + Int.natAbs ((1517 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1517 ^ 2 + Int.natAbs ((1517 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 918697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1517 ^ 2 + Int.natAbs ((1517 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1517 ^ 2 + Int.natAbs ((1517 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 269849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1518 (h3 : 3 < 1518) : ∃ p : ℕ, IsLeastPrimeSumSq 1518 p ∧ p < 1518 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2301290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1533183 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (5 : ℤ)) ^ 2 = 1069 * 4297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 917489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 415943 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 51341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 911465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 910265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (23 : ℤ)) ^ 2 = 23 * 197363 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1518 ^ 2 + Int.natAbs ((1518 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 904289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1519 (h3 : 3 < 1519) : ∃ p : ℕ, IsLeastPrimeSumSq 1519 p ∧ p < 1519 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1519 ^ 2 + Int.natAbs ((1519 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1519 ^ 2 + Int.natAbs ((1519 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2304325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1520 (h3 : 3 < 1520) : ∃ p : ℕ, IsLeastPrimeSumSq 1520 p ∧ p < 1520 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2307362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 87013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 921125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 353813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 158189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 269497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 351493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (19 : ℤ)) ^ 2 = 19 * 240179 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (23 : ℤ)) ^ 2 = 1013 * 4493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1520 ^ 2 + Int.natAbs ((1520 : ℤ) - (29 : ℤ)) ^ 2 = 233 * 19457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1521 (h3 : 3 < 1521) : ∃ p : ℕ, IsLeastPrimeSumSq 1521 p ∧ p < 1521 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1521 ^ 2 + Int.natAbs ((1521 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1521 ^ 2 + Int.natAbs ((1521 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2310401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1521 ^ 2 + Int.natAbs ((1521 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1521 ^ 2 + Int.natAbs ((1521 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1539255 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1522 (h3 : 3 < 1522) : ∃ p : ℕ, IsLeastPrimeSumSq 1522 p ∧ p < 1522 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1522 ^ 2 + Int.natAbs ((1522 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1522 ^ 2 + Int.natAbs ((1522 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2313442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1522 ^ 2 + Int.natAbs ((1522 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1522 ^ 2 + Int.natAbs ((1522 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 924769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1523 (h3 : 3 < 1523) : ∃ p : ℕ, IsLeastPrimeSumSq 1523 p ∧ p < 1523 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1523 ^ 2 + Int.natAbs ((1523 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1523 ^ 2 + Int.natAbs ((1523 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2316485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1524 (h3 : 3 < 1524) : ∃ p : ℕ, IsLeastPrimeSumSq 1524 p ∧ p < 1524 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2319530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1545339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 356149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 924773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 922349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (13 : ℤ)) ^ 2 = 257 * 17921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 918725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (19 : ℤ)) ^ 2 = 1753 * 2617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (23 : ℤ)) ^ 2 = 797 * 5741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 111161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 910325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 906749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1524 ^ 2 + Int.natAbs ((1524 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 904373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1525 (h3 : 3 < 1525) : ∃ p : ℕ, IsLeastPrimeSumSq 1525 p ∧ p < 1525 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2322577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (3 : ℤ)) ^ 2 = 173 * 26833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 927205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (7 : ℤ)) ^ 2 = 113 * 40973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 355217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (13 : ℤ)) ^ 2 = 233 * 19793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (17 : ℤ)) ^ 2 = 281 * 16369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 124153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1525 ^ 2 + Int.natAbs ((1525 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 352433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1526 (h3 : 3 < 1526) : ∃ p : ℕ, IsLeastPrimeSumSq 1526 p ∧ p < 1526 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2325626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 929641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 160073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 662291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (11 : ℤ)) ^ 2 = 349 * 13249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 923569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 354289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 919945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 917537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 913937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 268453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (37 : ℤ)) ^ 2 = 137 * 33181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (41 : ℤ)) ^ 2 = 1097 * 4133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1526 ^ 2 + Int.natAbs ((1526 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 905593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1527 (h3 : 3 < 1527) : ∃ p : ℕ, IsLeastPrimeSumSq 1527 p ∧ p < 1527 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1527 ^ 2 + Int.natAbs ((1527 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1527 ^ 2 + Int.natAbs ((1527 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2328677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1527 ^ 2 + Int.natAbs ((1527 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1527 ^ 2 + Int.natAbs ((1527 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1551435 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1528 (h3 : 3 < 1528) : ∃ p : ℕ, IsLeastPrimeSumSq 1528 p ∧ p < 1528 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2331730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 358493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 31237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 929645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1528 ^ 2 + Int.natAbs ((1528 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 356621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1529 (h3 : 3 < 1529) : ∃ p : ℕ, IsLeastPrimeSumSq 1529 p ∧ p < 1529 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2334785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 274501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (5 : ℤ)) ^ 2 = 773 * 6029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 930865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 928433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (13 : ℤ)) ^ 2 = 109 * 42533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1529 ^ 2 + Int.natAbs ((1529 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 924797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1530 (h3 : 3 < 1530) : ∃ p : ℕ, IsLeastPrimeSumSq 1530 p ∧ p < 1530 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2337842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1557543 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 933305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 113669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 76201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (13 : ℤ)) ^ 2 = 677 * 6857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 272357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 159449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (23 : ℤ)) ^ 2 = 397 * 11617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1530 ^ 2 + Int.natAbs ((1530 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 353377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1531 (h3 : 3 < 1531) : ∃ p : ℕ, IsLeastPrimeSumSq 1531 p ∧ p < 1531 := by
  refine ⟨97, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2340901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 935749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 274861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 52433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (11 : ℤ)) ^ 2 = 41 * 113521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 929657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 113077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 926021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 923605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 919993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 270233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 157793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (41 : ℤ)) ^ 2 = 37 * 123353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 911621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (47 : ℤ)) ^ 2 = 13 * 349709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 905689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 902149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (61 : ℤ)) ^ 2 = 37 * 121753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (67 : ℤ)) ^ 2 = 29 * 154733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (71 : ℤ)) ^ 2 = 401 * 11161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 893945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 890453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 888133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 1531 ^ 2 + Int.natAbs ((1531 : ℤ) - (89 : ℤ)) ^ 2 = 5 * 884665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1532 (h3 : 3 < 1532) : ∃ p : ℕ, IsLeastPrimeSumSq 1532 p ∧ p < 1532 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1532 ^ 2 + Int.natAbs ((1532 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1532 ^ 2 + Int.natAbs ((1532 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2343962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1532 ^ 2 + Int.natAbs ((1532 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1532 ^ 2 + Int.natAbs ((1532 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 936973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1533 (h3 : 3 < 1533) : ∃ p : ℕ, IsLeastPrimeSumSq 1533 p ∧ p < 1533 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1533 ^ 2 + Int.natAbs ((1533 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1533 ^ 2 + Int.natAbs ((1533 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2347025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1533 ^ 2 + Int.natAbs ((1533 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1533 ^ 2 + Int.natAbs ((1533 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1563663 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1534 (h3 : 3 < 1534) : ∃ p : ℕ, IsLeastPrimeSumSq 1534 p ∧ p < 1534 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2350090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 276301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 275941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 936977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 934537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 358969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 930889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 160289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1534 ^ 2 + Int.natAbs ((1534 : ℤ) - (23 : ℤ)) ^ 2 = 89 * 52093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1535 (h3 : 3 < 1535) : ∃ p : ℕ, IsLeastPrimeSumSq 1535 p ∧ p < 1535 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1535 ^ 2 + Int.natAbs ((1535 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1535 ^ 2 + Int.natAbs ((1535 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2353157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1535 ^ 2 + Int.natAbs ((1535 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1535 ^ 2 + Int.natAbs ((1535 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 162181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1535 ^ 2 + Int.natAbs ((1535 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1535 ^ 2 + Int.natAbs ((1535 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 939425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1536 (h3 : 3 < 1536) : ∃ p : ℕ, IsLeastPrimeSumSq 1536 p ∧ p < 1536 := by
  refine ⟨97, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2356226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1569795 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 361789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 43093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 161549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 935765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (17 : ℤ)) ^ 2 = 881 * 5297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 932117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 929693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 926069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 355717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (37 : ℤ)) ^ 2 = 353 * 13049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (41 : ℤ)) ^ 2 = 337 * 13633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 917669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (47 : ℤ)) ^ 2 = 17 * 269201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 911717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 908165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (61 : ℤ)) ^ 2 = 193 * 23497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (67 : ℤ)) ^ 2 = 17 * 265721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (71 : ℤ)) ^ 2 = 61 * 73861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 899933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 896429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 894101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 1536 ^ 2 + Int.natAbs ((1536 : ℤ) - (89 : ℤ)) ^ 2 = 5 * 890621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1537 (h3 : 3 < 1537) : ∃ p : ℕ, IsLeastPrimeSumSq 1537 p ∧ p < 1537 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2359297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 943105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 362261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (7 : ℤ)) ^ 2 = 1109 * 4241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 938209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1537 ^ 2 + Int.natAbs ((1537 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 936989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1538 (h3 : 3 < 1538) : ∃ p : ℕ, IsLeastPrimeSumSq 1538 p ∧ p < 1538 := by
  refine ⟨83, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2362370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (3 : ℤ)) ^ 2 = 97 * 48677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 115013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 941881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 361321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 161761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 935777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 934561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 358513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 928505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (31 : ℤ)) ^ 2 = 53 * 87481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 923689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (41 : ℤ)) ^ 2 = 337 * 13669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (43 : ℤ)) ^ 2 = 37 * 124337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 917705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (53 : ℤ)) ^ 2 = 61 * 74929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 910577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (61 : ℤ)) ^ 2 = 17 * 267469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 905857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (71 : ℤ)) ^ 2 = 29 * 155777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (73 : ℤ)) ^ 2 = 37 * 121937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1538 ^ 2 + Int.natAbs ((1538 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 898825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1539 (h3 : 3 < 1539) : ∃ p : ℕ, IsLeastPrimeSumSq 1539 p ∧ p < 1539 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1539 ^ 2 + Int.natAbs ((1539 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1539 ^ 2 + Int.natAbs ((1539 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2365445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1539 ^ 2 + Int.natAbs ((1539 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1539 ^ 2 + Int.natAbs ((1539 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1575939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1540 (h3 : 3 < 1540) : ∃ p : ℕ, IsLeastPrimeSumSq 1540 p ∧ p < 1540 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1540 ^ 2 + Int.natAbs ((1540 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1540 ^ 2 + Int.natAbs ((1540 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2368522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1541 (h3 : 3 < 1541) : ∃ p : ℕ, IsLeastPrimeSumSq 1541 p ∧ p < 1541 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1541 ^ 2 + Int.natAbs ((1541 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1541 ^ 2 + Int.natAbs ((1541 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2371601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1541 ^ 2 + Int.natAbs ((1541 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1541 ^ 2 + Int.natAbs ((1541 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 948025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1541 ^ 2 + Int.natAbs ((1541 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1541 ^ 2 + Int.natAbs ((1541 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 64849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1542 (h3 : 3 < 1542) : ∃ p : ℕ, IsLeastPrimeSumSq 1542 p ∧ p < 1542 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2374682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1582095 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 115613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 364153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 944345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1542 ^ 2 + Int.natAbs ((1542 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 943121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1543 (h3 : 3 < 1543) : ∃ p : ℕ, IsLeastPrimeSumSq 1543 p ∧ p < 1543 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2377765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 365573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 46993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 948029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1543 ^ 2 + Int.natAbs ((1543 : ℤ) - (11 : ℤ)) ^ 2 = 397 * 11909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1544 (h3 : 3 < 1544) : ∃ p : ℕ, IsLeastPrimeSumSq 1544 p ∧ p < 1544 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1544 ^ 2 + Int.natAbs ((1544 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1544 ^ 2 + Int.natAbs ((1544 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2380850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1545 (h3 : 3 < 1545) : ∃ p : ℕ, IsLeastPrimeSumSq 1545 p ∧ p < 1545 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2383937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1588263 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 951725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 279557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 128113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (13 : ℤ)) ^ 2 = 1657 * 2857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 162821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (19 : ℤ)) ^ 2 = 149 * 31649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 276677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1545 ^ 2 + Int.natAbs ((1545 : ℤ) - (29 : ℤ)) ^ 2 = 241 * 19441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1546 (h3 : 3 < 1546) : ∃ p : ℕ, IsLeastPrimeSumSq 1546 p ∧ p < 1546 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2387026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 954193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (5 : ℤ)) ^ 2 = 269 * 17713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1546 ^ 2 + Int.natAbs ((1546 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 366049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1547 (h3 : 3 < 1547) : ∃ p : ℕ, IsLeastPrimeSumSq 1547 p ∧ p < 1547 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2390117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 955429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 42221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 680687 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 950501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 949273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1547 ^ 2 + Int.natAbs ((1547 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 278477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1548 (h3 : 3 < 1548) : ∃ p : ℕ, IsLeastPrimeSumSq 1548 p ∧ p < 1548 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2393210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1594443 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 281009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1548 ^ 2 + Int.natAbs ((1548 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 954197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1549 (h3 : 3 < 1549) : ∃ p : ℕ, IsLeastPrimeSumSq 1549 p ∧ p < 1549 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1549 ^ 2 + Int.natAbs ((1549 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1549 ^ 2 + Int.natAbs ((1549 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2396305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1550 (h3 : 3 < 1550) : ∃ p : ℕ, IsLeastPrimeSumSq 1550 p ∧ p < 1550 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1550 ^ 2 + Int.natAbs ((1550 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1550 ^ 2 + Int.natAbs ((1550 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2399402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs

private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
  · exact exists_1434 h0
  · exact exists_1435 h0
  · exact exists_1436 h0
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
  · exact exists_1459 h0
  · exact exists_1460 h0
  · exact exists_1461 h0
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0
  · exact exists_1535 h0
  · exact exists_1536 h0
  · exact exists_1537 h0
  · exact exists_1538 h0
  · exact exists_1539 h0
  · exact exists_1540 h0
  · exact exists_1541 h0
  · exact exists_1542 h0
  · exact exists_1543 h0
  · exact exists_1544 h0
  · exact exists_1545 h0
  · exact exists_1546 h0
  · exact exists_1547 h0
  · exact exists_1548 h0
  · exact exists_1549 h0
  · exact exists_1550 h0

private theorem of_range (n : ℕ) (hlo : 1401 ≤ n) (hN : n ≤ 1550) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n hlo (Nat.lt_succ_iff.mp h1426) h0
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451) h0
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) h0
  exact block_1526_1550 n h1526 hN h0

def H1 : Prop := ∀ n : ℕ, 1400 < n → n ≤ 1550 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 1550 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1401 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1550
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
