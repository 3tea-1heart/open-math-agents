import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1700 (cases in [1551, 1700]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_1551 (h3 : 3 < 1551) : ∃ p : ℕ, IsLeastPrimeSumSq 1551 p ∧ p < 1551 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2402501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1600635 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 282101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 78517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 434291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1551 ^ 2 + Int.natAbs ((1551 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 954209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1552 (h3 : 3 < 1552) : ∃ p : ℕ, IsLeastPrimeSumSq 1552 p ∧ p < 1552 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2405602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 961621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (5 : ℤ)) ^ 2 = 337 * 14249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 116969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 956677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 955445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 366533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 366061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1552 ^ 2 + Int.natAbs ((1552 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 949309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1553 (h3 : 3 < 1553) : ∃ p : ℕ, IsLeastPrimeSumSq 1553 p ∧ p < 1553 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2408705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (3 : ℤ)) ^ 2 = 569 * 8461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 165797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1553 ^ 2 + Int.natAbs ((1553 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 960385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1554 (h3 : 3 < 1554) : ∃ p : ℕ, IsLeastPrimeSumSq 1554 p ∧ p < 1554 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2411810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1606839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 35141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 961625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 959153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 281741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 955457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (19 : ℤ)) ^ 2 = 233 * 20477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (23 : ℤ)) ^ 2 = 1193 * 3989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 364657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 946889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 943241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 940817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (43 : ℤ)) ^ 2 = 61 * 77017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 937193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1554 ^ 2 + Int.natAbs ((1554 : ℤ) - (53 : ℤ)) ^ 2 = 101 * 46217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1555 (h3 : 3 < 1555) : ∃ p : ℕ, IsLeastPrimeSumSq 1555 p ∧ p < 1555 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1555 ^ 2 + Int.natAbs ((1555 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1555 ^ 2 + Int.natAbs ((1555 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2414917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1556 (h3 : 3 < 1556) : ∃ p : ℕ, IsLeastPrimeSumSq 1556 p ∧ p < 1556 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2418026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 966589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 54233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 283561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 282833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 960397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (17 : ℤ)) ^ 2 = 137 * 34961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 956701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 954245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 950573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1556 ^ 2 + Int.natAbs ((1556 : ℤ) - (31 : ℤ)) ^ 2 = 2081 * 2281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1557 (h3 : 3 < 1557) : ∃ p : ℕ, IsLeastPrimeSumSq 1557 p ∧ p < 1557 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1557 ^ 2 + Int.natAbs ((1557 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1557 ^ 2 + Int.natAbs ((1557 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2421137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1557 ^ 2 + Int.natAbs ((1557 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1557 ^ 2 + Int.natAbs ((1557 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1613055 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1558 (h3 : 3 < 1558) : ∃ p : ℕ, IsLeastPrimeSumSq 1558 p ∧ p < 1558 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1558 ^ 2 + Int.natAbs ((1558 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1558 ^ 2 + Int.natAbs ((1558 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2424250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1559 (h3 : 3 < 1559) : ∃ p : ℕ, IsLeastPrimeSumSq 1559 p ∧ p < 1559 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1559 ^ 2 + Int.natAbs ((1559 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1559 ^ 2 + Int.natAbs ((1559 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2427365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1560 (h3 : 3 < 1560) : ∃ p : ℕ, IsLeastPrimeSumSq 1560 p ∧ p < 1560 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2430482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1619283 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 970325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 130957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (11 : ℤ)) ^ 2 = 197 * 24533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1560 ^ 2 + Int.natAbs ((1560 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 371293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1561 (h3 : 3 < 1561) : ∃ p : ℕ, IsLeastPrimeSumSq 1561 p ∧ p < 1561 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2433601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 972817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 79637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 693091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (11 : ℤ)) ^ 2 = 1061 * 4561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 966605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 117577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 962897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 960433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1561 ^ 2 + Int.natAbs ((1561 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 956749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1562 (h3 : 3 < 1562) : ∃ p : ℕ, IsLeastPrimeSumSq 1562 p ∧ p < 1562 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2436722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 974065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 374161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 285757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 969089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 967849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (17 : ℤ)) ^ 2 = 53 * 91073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 130289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 961673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (29 : ℤ)) ^ 2 = 701 * 6833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1562 ^ 2 + Int.natAbs ((1562 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 956761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1563 (h3 : 3 < 1563) : ∃ p : ℕ, IsLeastPrimeSumSq 1563 p ∧ p < 1563 := by
  refine ⟨101, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2439845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1625523 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 374641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 972821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 91541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (13 : ℤ)) ^ 2 = 769 * 6301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 966617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 965381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (23 : ℤ)) ^ 2 = 73 * 65953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 959225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 368461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 954329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (41 : ℤ)) ^ 2 = 53 * 89801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (43 : ℤ)) ^ 2 = 1601 * 2969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 948245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (53 : ℤ)) ^ 2 = 13 * 363313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 940997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (61 : ℤ)) ^ 2 = 461 * 10193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 936197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (71 : ℤ)) ^ 2 = 17 * 274649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (73 : ℤ)) ^ 2 = 101 * 46169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 929045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (83 : ℤ)) ^ 2 = 13 * 356413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (89 : ℤ)) ^ 2 = 5 * 923129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 1563 ^ 2 + Int.natAbs ((1563 : ℤ) - (97 : ℤ)) ^ 2 = 5 * 918425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1564 (h3 : 3 < 1564) : ∃ p : ℕ, IsLeastPrimeSumSq 1564 p ∧ p < 1564 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2442970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 168373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 54793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 974069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1564 ^ 2 + Int.natAbs ((1564 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 971581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1565 (h3 : 3 < 1565) : ∃ p : ℕ, IsLeastPrimeSumSq 1565 p ∧ p < 1565 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2446097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 132137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 976565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (7 : ℤ)) ^ 2 = 449 * 10861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 167729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (13 : ℤ)) ^ 2 = 2141 * 2269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 372733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 372257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (23 : ℤ)) ^ 2 = 241 * 20029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 117281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1565 ^ 2 + Int.natAbs ((1565 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 282493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1566 (h3 : 3 < 1566) : ∃ p : ℕ, IsLeastPrimeSumSq 1566 p ∧ p < 1566 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1566 ^ 2 + Int.natAbs ((1566 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1566 ^ 2 + Int.natAbs ((1566 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2449226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1566 ^ 2 + Int.natAbs ((1566 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1566 ^ 2 + Int.natAbs ((1566 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1631775 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1567 (h3 : 3 < 1567) : ∃ p : ℕ, IsLeastPrimeSumSq 1567 p ∧ p < 1567 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2452357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 980317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (5 : ℤ)) ^ 2 = 229 * 21377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 80149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 975325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 974081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1567 ^ 2 + Int.natAbs ((1567 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 131297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1568 (h3 : 3 < 1568) : ∃ p : ℕ, IsLeastPrimeSumSq 1568 p ∧ p < 1568 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2455490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 288697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 288329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 979069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (11 : ℤ)) ^ 2 = 109 * 44797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (13 : ℤ)) ^ 2 = 733 * 6653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 972845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 971605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (23 : ℤ)) ^ 2 = 1901 * 2549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 965429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (31 : ℤ)) ^ 2 = 73 * 66041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 960517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (41 : ℤ)) ^ 2 = 37 * 129469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (43 : ℤ)) ^ 2 = 41 * 116689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1568 ^ 2 + Int.natAbs ((1568 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 954413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1569 (h3 : 3 < 1569) : ∃ p : ℕ, IsLeastPrimeSumSq 1569 p ∧ p < 1569 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1569 ^ 2 + Int.natAbs ((1569 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1569 ^ 2 + Int.natAbs ((1569 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2458625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1569 ^ 2 + Int.natAbs ((1569 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1569 ^ 2 + Int.natAbs ((1569 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1638039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1570 (h3 : 3 < 1570) : ∃ p : ℕ, IsLeastPrimeSumSq 1570 p ∧ p < 1570 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1570 ^ 2 + Int.natAbs ((1570 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1570 ^ 2 + Int.natAbs ((1570 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2461762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1571 (h3 : 3 < 1571) : ∃ p : ℕ, IsLeastPrimeSumSq 1571 p ∧ p < 1571 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1571 ^ 2 + Int.natAbs ((1571 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1571 ^ 2 + Int.natAbs ((1571 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2464901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1571 ^ 2 + Int.natAbs ((1571 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1571 ^ 2 + Int.natAbs ((1571 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 985333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1572 (h3 : 3 < 1572) : ∃ p : ℕ, IsLeastPrimeSumSq 1572 p ∧ p < 1572 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1572 ^ 2 + Int.natAbs ((1572 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1572 ^ 2 + Int.natAbs ((1572 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2468042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1572 ^ 2 + Int.natAbs ((1572 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1572 ^ 2 + Int.natAbs ((1572 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1644315 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1573 (h3 : 3 < 1573) : ∃ p : ℕ, IsLeastPrimeSumSq 1573 p ∧ p < 1573 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1573 ^ 2 + Int.natAbs ((1573 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1573 ^ 2 + Int.natAbs ((1573 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2471185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1573 ^ 2 + Int.natAbs ((1573 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1573 ^ 2 + Int.natAbs ((1573 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 120469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1574 (h3 : 3 < 1574) : ∃ p : ℕ, IsLeastPrimeSumSq 1574 p ∧ p < 1574 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1574 ^ 2 + Int.natAbs ((1574 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1574 ^ 2 + Int.natAbs ((1574 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2474330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1574 ^ 2 + Int.natAbs ((1574 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1574 ^ 2 + Int.natAbs ((1574 : ℤ) - (3 : ℤ)) ^ 2 = 317 * 15601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1575 (h3 : 3 < 1575) : ∃ p : ℕ, IsLeastPrimeSumSq 1575 p ∧ p < 1575 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2477477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1650603 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 989105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 705607 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 92957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (13 : ℤ)) ^ 2 = 197 * 24977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 169241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (19 : ℤ)) ^ 2 = 257 * 19073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (23 : ℤ)) ^ 2 = 1097 * 4457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (29 : ℤ)) ^ 2 = 193 * 25237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1575 ^ 2 + Int.natAbs ((1575 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 374197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1576 (h3 : 3 < 1576) : ∃ p : ℕ, IsLeastPrimeSumSq 1576 p ∧ p < 1576 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1576 ^ 2 + Int.natAbs ((1576 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1576 ^ 2 + Int.natAbs ((1576 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2480626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1576 ^ 2 + Int.natAbs ((1576 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1576 ^ 2 + Int.natAbs ((1576 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 991621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1576 ^ 2 + Int.natAbs ((1576 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1576 ^ 2 + Int.natAbs ((1576 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 380909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1577 (h3 : 3 < 1577) : ∃ p : ℕ, IsLeastPrimeSumSq 1577 p ∧ p < 1577 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1577 ^ 2 + Int.natAbs ((1577 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1577 ^ 2 + Int.natAbs ((1577 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2483777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1577 ^ 2 + Int.natAbs ((1577 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1577 ^ 2 + Int.natAbs ((1577 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 992881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1577 ^ 2 + Int.natAbs ((1577 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1577 ^ 2 + Int.natAbs ((1577 : ℤ) - (5 : ℤ)) ^ 2 = 1733 * 2861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1578 (h3 : 3 < 1578) : ∃ p : ℕ, IsLeastPrimeSumSq 1578 p ∧ p < 1578 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1578 ^ 2 + Int.natAbs ((1578 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1578 ^ 2 + Int.natAbs ((1578 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2486930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1578 ^ 2 + Int.natAbs ((1578 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1578 ^ 2 + Int.natAbs ((1578 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1656903 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1579 (h3 : 3 < 1579) : ∃ p : ℕ, IsLeastPrimeSumSq 1579 p ∧ p < 1579 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1579 ^ 2 + Int.natAbs ((1579 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1579 ^ 2 + Int.natAbs ((1579 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2490085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1580 (h3 : 3 < 1580) : ∃ p : ℕ, IsLeastPrimeSumSq 1580 p ∧ p < 1580 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1580 ^ 2 + Int.natAbs ((1580 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1580 ^ 2 + Int.natAbs ((1580 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2493242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1580 ^ 2 + Int.natAbs ((1580 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1580 ^ 2 + Int.natAbs ((1580 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 383333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1580 ^ 2 + Int.natAbs ((1580 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1580 ^ 2 + Int.natAbs ((1580 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 995405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1581 (h3 : 3 < 1581) : ∃ p : ℕ, IsLeastPrimeSumSq 1581 p ∧ p < 1581 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2496401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1663215 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (5 : ℤ)) ^ 2 = 157 * 31741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1581 ^ 2 + Int.natAbs ((1581 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 382849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1582 (h3 : 3 < 1582) : ∃ p : ℕ, IsLeastPrimeSumSq 1582 p ∧ p < 1582 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2499562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 999193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 293509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 711907 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 994153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 992897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1582 ^ 2 + Int.natAbs ((1582 : ℤ) - (17 : ℤ)) ^ 2 = 53 * 93433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1583 (h3 : 3 < 1583) : ∃ p : ℕ, IsLeastPrimeSumSq 1583 p ∧ p < 1583 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2502725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 135197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 121853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 997933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 292769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (13 : ℤ)) ^ 2 = 73 * 68093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 991649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 990397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (23 : ℤ)) ^ 2 = 569 * 8681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 984161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (31 : ℤ)) ^ 2 = 521 * 9433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 979201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1583 ^ 2 + Int.natAbs ((1583 : ℤ) - (41 : ℤ)) ^ 2 = 101 * 48353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1584 (h3 : 3 < 1584) : ∃ p : ℕ, IsLeastPrimeSumSq 1584 p ∧ p < 1584 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2505890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1669539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 172493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 999197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1584 ^ 2 + Int.natAbs ((1584 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 996677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1585 (h3 : 3 < 1585) : ∃ p : ℕ, IsLeastPrimeSumSq 1585 p ∧ p < 1585 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2509057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 294997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1001725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1585 ^ 2 + Int.natAbs ((1585 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 384793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1586 (h3 : 3 < 1586) : ∃ p : ℕ, IsLeastPrimeSumSq 1586 p ∧ p < 1586 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1586 ^ 2 + Int.natAbs ((1586 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1586 ^ 2 + Int.natAbs ((1586 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2512226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1586 ^ 2 + Int.natAbs ((1586 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1586 ^ 2 + Int.natAbs ((1586 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1004257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1587 (h3 : 3 < 1587) : ∃ p : ℕ, IsLeastPrimeSumSq 1587 p ∧ p < 1587 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2515397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1675875 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (5 : ℤ)) ^ 2 = 409 * 12277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (7 : ℤ)) ^ 2 = 241 * 20809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1000469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1587 ^ 2 + Int.natAbs ((1587 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 999209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1588 (h3 : 3 < 1588) : ∃ p : ℕ, IsLeastPrimeSumSq 1588 p ∧ p < 1588 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1588 ^ 2 + Int.natAbs ((1588 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1588 ^ 2 + Int.natAbs ((1588 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2518570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1589 (h3 : 3 < 1589) : ∃ p : ℕ, IsLeastPrimeSumSq 1589 p ∧ p < 1589 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1589 ^ 2 + Int.natAbs ((1589 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1589 ^ 2 + Int.natAbs ((1589 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2521745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1590 (h3 : 3 < 1590) : ∃ p : ℕ, IsLeastPrimeSumSq 1590 p ∧ p < 1590 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2524922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1682223 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1008065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 296117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 386257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (13 : ℤ)) ^ 2 = 197 * 25457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1590 ^ 2 + Int.natAbs ((1590 : ℤ) - (17 : ℤ)) ^ 2 = 101 * 49529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1591 (h3 : 3 < 1591) : ∃ p : ℕ, IsLeastPrimeSumSq 1591 p ∧ p < 1591 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2528101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1010605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (5 : ℤ)) ^ 2 = 1709 * 2953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 56633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 82421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1004273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 385289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1000493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 997981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 994225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (31 : ℤ)) ^ 2 = 53 * 93677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (37 : ℤ)) ^ 2 = 37 * 133681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (41 : ℤ)) ^ 2 = 137 * 36013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1591 ^ 2 + Int.natAbs ((1591 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 985517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1592 (h3 : 3 < 1592) : ∃ p : ℕ, IsLeastPrimeSumSq 1592 p ∧ p < 1592 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2531282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1011877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (5 : ℤ)) ^ 2 = 1049 * 4817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 136397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1006805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1592 ^ 2 + Int.natAbs ((1592 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1005541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1593 (h3 : 3 < 1593) : ∃ p : ℕ, IsLeastPrimeSumSq 1593 p ∧ p < 1593 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2534465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1688583 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 50093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1010609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 387721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (13 : ℤ)) ^ 2 = 389 * 12941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1004285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1003025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (23 : ℤ)) ^ 2 = 61 * 82009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1593 ^ 2 + Int.natAbs ((1593 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 996749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1594 (h3 : 3 < 1594) : ∃ p : ℕ, IsLeastPrimeSumSq 1594 p ∧ p < 1594 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1594 ^ 2 + Int.natAbs ((1594 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1594 ^ 2 + Int.natAbs ((1594 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2537650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1595 (h3 : 3 < 1595) : ∃ p : ℕ, IsLeastPrimeSumSq 1595 p ∧ p < 1595 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1595 ^ 2 + Int.natAbs ((1595 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1595 ^ 2 + Int.natAbs ((1595 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2540837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1595 ^ 2 + Int.natAbs ((1595 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1595 ^ 2 + Int.natAbs ((1595 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 390653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1595 ^ 2 + Int.natAbs ((1595 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1595 ^ 2 + Int.natAbs ((1595 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1014425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1596 (h3 : 3 < 1596) : ∃ p : ℕ, IsLeastPrimeSumSq 1596 p ∧ p < 1596 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2544026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1694955 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (5 : ℤ)) ^ 2 = 1741 * 2917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 724591 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (11 : ℤ)) ^ 2 = 41 * 123401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1010621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (17 : ℤ)) ^ 2 = 1453 * 3469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1006829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1004309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1596 ^ 2 + Int.natAbs ((1596 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1000541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1597 (h3 : 3 < 1597) : ∃ p : ℕ, IsLeastPrimeSumSq 1597 p ∧ p < 1597 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2547217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1018249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 137429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 175121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1013161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1011893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1597 ^ 2 + Int.natAbs ((1597 : ℤ) - (17 : ℤ)) ^ 2 = 109 * 46301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1598 (h3 : 3 < 1598) : ∃ p : ℕ, IsLeastPrimeSumSq 1598 p ∧ p < 1598 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1598 ^ 2 + Int.natAbs ((1598 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1598 ^ 2 + Int.natAbs ((1598 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2550410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1599 (h3 : 3 < 1599) : ∃ p : ℕ, IsLeastPrimeSumSq 1599 p ∧ p < 1599 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2553605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1701339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 299861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1018253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1015709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 390169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1011905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 136573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1599 ^ 2 + Int.natAbs ((1599 : ℤ) - (23 : ℤ)) ^ 2 = 29 * 173813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1600 (h3 : 3 < 1600) : ∃ p : ℕ, IsLeastPrimeSumSq 1600 p ∧ p < 1600 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2556802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 176221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1020805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 175781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 299113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1600 ^ 2 + Int.natAbs ((1600 : ℤ) - (13 : ℤ)) ^ 2 = 293 * 17333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1601 (h3 : 3 < 1601) : ∃ p : ℕ, IsLeastPrimeSumSq 1601 p ∧ p < 1601 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2560001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1023361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 393109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1601 ^ 2 + Int.natAbs ((1601 : ℤ) - (7 : ℤ)) ^ 2 = 1229 * 4153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1602 (h3 : 3 < 1602) : ∃ p : ℕ, IsLeastPrimeSumSq 1602 p ∧ p < 1602 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2563202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1707735 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 393601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (7 : ℤ)) ^ 2 = 929 * 5501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1019537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1018265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 123869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 137089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1011929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (29 : ℤ)) ^ 2 = 773 * 6521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 1006889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 295037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 1000625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1602 ^ 2 + Int.natAbs ((1602 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 999377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1603 (h3 : 3 < 1603) : ∃ p : ℕ, IsLeastPrimeSumSq 1603 p ∧ p < 1603 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2566405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (3 : ℤ)) ^ 2 = 1361 * 3769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 70181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1023365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 392621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 83569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1017001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1015733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 389693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1603 ^ 2 + Int.natAbs ((1603 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1009417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1604 (h3 : 3 < 1604) : ∃ p : ℕ, IsLeastPrimeSumSq 1604 p ∧ p < 1604 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1604 ^ 2 + Int.natAbs ((1604 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1604 ^ 2 + Int.natAbs ((1604 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2569610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1604 ^ 2 + Int.natAbs ((1604 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1604 ^ 2 + Int.natAbs ((1604 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 84197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1605 (h3 : 3 < 1605) : ∃ p : ℕ, IsLeastPrimeSumSq 1605 p ∧ p < 1605 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2572817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1714143 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1027205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1605 ^ 2 + Int.natAbs ((1605 : ℤ) - (7 : ℤ)) ^ 2 = 677 * 7577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1606 (h3 : 3 < 1606) : ∃ p : ℕ, IsLeastPrimeSumSq 1606 p ∧ p < 1606 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1606 ^ 2 + Int.natAbs ((1606 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1606 ^ 2 + Int.natAbs ((1606 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2576026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1606 ^ 2 + Int.natAbs ((1606 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1606 ^ 2 + Int.natAbs ((1606 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1029769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1606 ^ 2 + Int.natAbs ((1606 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1606 ^ 2 + Int.natAbs ((1606 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 34513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1607 (h3 : 3 < 1607) : ∃ p : ℕ, IsLeastPrimeSumSq 1607 p ∧ p < 1607 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1607 ^ 2 + Int.natAbs ((1607 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1607 ^ 2 + Int.natAbs ((1607 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2579237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1607 ^ 2 + Int.natAbs ((1607 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1607 ^ 2 + Int.natAbs ((1607 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1031053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1608 (h3 : 3 < 1608) : ∃ p : ℕ, IsLeastPrimeSumSq 1608 p ∧ p < 1608 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2582450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1720563 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (5 : ℤ)) ^ 2 = 1381 * 3733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1608 ^ 2 + Int.natAbs ((1608 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1029773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1609 (h3 : 3 < 1609) : ∃ p : ℕ, IsLeastPrimeSumSq 1609 p ∧ p < 1609 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1609 ^ 2 + Int.natAbs ((1609 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1609 ^ 2 + Int.natAbs ((1609 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2585665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1610 (h3 : 3 < 1610) : ∃ p : ℕ, IsLeastPrimeSumSq 1610 p ∧ p < 1610 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2588882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 97633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1033625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 737387 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (11 : ℤ)) ^ 2 = 409 * 12589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1610 ^ 2 + Int.natAbs ((1610 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 57781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1611 (h3 : 3 < 1611) : ∃ p : ℕ, IsLeastPrimeSumSq 1611 p ∧ p < 1611 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2592101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1726995 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 178433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 397549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 139333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1029785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 395089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1025957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1023413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1019609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1611 ^ 2 + Int.natAbs ((1611 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 299513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1612 (h3 : 3 < 1612) : ∃ p : ℕ, IsLeastPrimeSumSq 1612 p ∧ p < 1612 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1612 ^ 2 + Int.natAbs ((1612 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1612 ^ 2 + Int.natAbs ((1612 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2595322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1612 ^ 2 + Int.natAbs ((1612 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1612 ^ 2 + Int.natAbs ((1612 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1037485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1613 (h3 : 3 < 1613) : ∃ p : ℕ, IsLeastPrimeSumSq 1613 p ∧ p < 1613 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1613 ^ 2 + Int.natAbs ((1613 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1613 ^ 2 + Int.natAbs ((1613 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2598545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1614 (h3 : 3 < 1614) : ∃ p : ℕ, IsLeastPrimeSumSq 1614 p ∧ p < 1614 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2601770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1733439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 399529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1037489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1034921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 139681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1614 ^ 2 + Int.natAbs ((1614 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1031081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1615 (h3 : 3 < 1615) : ∃ p : ℕ, IsLeastPrimeSumSq 1615 p ∧ p < 1615 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1615 ^ 2 + Int.natAbs ((1615 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1615 ^ 2 + Int.natAbs ((1615 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2604997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1615 ^ 2 + Int.natAbs ((1615 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1615 ^ 2 + Int.natAbs ((1615 : ℤ) - (3 : ℤ)) ^ 2 = 277 * 18797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1615 ^ 2 + Int.natAbs ((1615 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1615 ^ 2 + Int.natAbs ((1615 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1040065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1616 (h3 : 3 < 1616) : ∃ p : ℕ, IsLeastPrimeSumSq 1616 p ∧ p < 1616 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1616 ^ 2 + Int.natAbs ((1616 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1616 ^ 2 + Int.natAbs ((1616 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2608226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1616 ^ 2 + Int.natAbs ((1616 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1616 ^ 2 + Int.natAbs ((1616 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1042645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1616 ^ 2 + Int.natAbs ((1616 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1616 ^ 2 + Int.natAbs ((1616 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 306281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1617 (h3 : 3 < 1617) : ∃ p : ℕ, IsLeastPrimeSumSq 1617 p ∧ p < 1617 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1617 ^ 2 + Int.natAbs ((1617 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1617 ^ 2 + Int.natAbs ((1617 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2611457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1617 ^ 2 + Int.natAbs ((1617 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1617 ^ 2 + Int.natAbs ((1617 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1739895 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1618 (h3 : 3 < 1618) : ∃ p : ℕ, IsLeastPrimeSumSq 1618 p ∧ p < 1618 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2614690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (3 : ℤ)) ^ 2 = 1997 * 2617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (5 : ℤ)) ^ 2 = 733 * 7121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1042649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (11 : ℤ)) ^ 2 = 113 * 46021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 140377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1036225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1034945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 397073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1618 ^ 2 + Int.natAbs ((1618 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1028569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1619 (h3 : 3 < 1619) : ∃ p : ℕ, IsLeastPrimeSumSq 1619 p ∧ p < 1619 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2617925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 402509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 307421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1043941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1619 ^ 2 + Int.natAbs ((1619 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1041365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1620 (h3 : 3 < 1620) : ∃ p : ℕ, IsLeastPrimeSumSq 1620 p ∧ p < 1620 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2621162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1746363 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1046525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 402013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1620 ^ 2 + Int.natAbs ((1620 : ℤ) - (11 : ℤ)) ^ 2 = 1373 * 3797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1621 (h3 : 3 < 1621) : ∃ p : ℕ, IsLeastPrimeSumSq 1621 p ∧ p < 1621 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1621 ^ 2 + Int.natAbs ((1621 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1621 ^ 2 + Int.natAbs ((1621 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2624401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1621 ^ 2 + Int.natAbs ((1621 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1621 ^ 2 + Int.natAbs ((1621 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1049113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1622 (h3 : 3 < 1622) : ∃ p : ℕ, IsLeastPrimeSumSq 1622 p ∧ p < 1622 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2627642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1050409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 85993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (7 : ℤ)) ^ 2 = 1801 * 2909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1045241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1043953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1622 ^ 2 + Int.natAbs ((1622 : ℤ) - (17 : ℤ)) ^ 2 = 937 * 5557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1623 (h3 : 3 < 1623) : ∃ p : ℕ, IsLeastPrimeSumSq 1623 p ∧ p < 1623 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2630885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1752843 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (5 : ℤ)) ^ 2 = 233 * 22541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1049117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 180437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 127469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1042673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1041389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 305537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1034993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (31 : ℤ)) ^ 2 = 1213 * 4261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1623 ^ 2 + Int.natAbs ((1623 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1029905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1624 (h3 : 3 < 1624) : ∃ p : ℕ, IsLeastPrimeSumSq 1624 p ∧ p < 1624 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2634130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (3 : ℤ)) ^ 2 = 2129 * 2473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 128257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1050413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1624 ^ 2 + Int.natAbs ((1624 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1047829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1625 (h3 : 3 < 1625) : ∃ p : ℕ, IsLeastPrimeSumSq 1625 p ∧ p < 1625 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1625 ^ 2 + Int.natAbs ((1625 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1625 ^ 2 + Int.natAbs ((1625 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2637377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1626 (h3 : 3 < 1626) : ∃ p : ℕ, IsLeastPrimeSumSq 1626 p ∧ p < 1626 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1626 ^ 2 + Int.natAbs ((1626 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1626 ^ 2 + Int.natAbs ((1626 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2640626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1626 ^ 2 + Int.natAbs ((1626 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1626 ^ 2 + Int.natAbs ((1626 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1759335 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1627 (h3 : 3 < 1627) : ∃ p : ℕ, IsLeastPrimeSumSq 1627 p ∧ p < 1627 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1627 ^ 2 + Int.natAbs ((1627 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1627 ^ 2 + Int.natAbs ((1627 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2643877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1627 ^ 2 + Int.natAbs ((1627 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1627 ^ 2 + Int.natAbs ((1627 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1056901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1627 ^ 2 + Int.natAbs ((1627 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1627 ^ 2 + Int.natAbs ((1627 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 406001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1628 (h3 : 3 < 1628) : ∃ p : ℕ, IsLeastPrimeSumSq 1628 p ∧ p < 1628 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2647130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 129049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 406501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1055605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 478643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (13 : ℤ)) ^ 2 = 653 * 8053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1049141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1047853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (23 : ℤ)) ^ 2 = 29 * 180221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1041437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 400061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1628 ^ 2 + Int.natAbs ((1628 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1036333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1629 (h3 : 3 < 1629) : ∃ p : ℕ, IsLeastPrimeSumSq 1629 p ∧ p < 1629 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1629 ^ 2 + Int.natAbs ((1629 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1629 ^ 2 + Int.natAbs ((1629 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2650385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1629 ^ 2 + Int.natAbs ((1629 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1629 ^ 2 + Int.natAbs ((1629 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1765839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1630 (h3 : 3 < 1630) : ∃ p : ℕ, IsLeastPrimeSumSq 1630 p ∧ p < 1630 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2653642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (3 : ℤ)) ^ 2 = 709 * 7481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1059505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 311237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (11 : ℤ)) ^ 2 = 97 * 54413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (13 : ℤ)) ^ 2 = 157 * 33577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 404513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 404017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1630 ^ 2 + Int.natAbs ((1630 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 308197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1631 (h3 : 3 < 1631) : ∃ p : ℕ, IsLeastPrimeSumSq 1631 p ∧ p < 1631 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2656901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1062109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (5 : ℤ)) ^ 2 = 449 * 11813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 756791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (11 : ℤ)) ^ 2 = 1453 * 3637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1055617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (17 : ℤ)) ^ 2 = 997 * 5281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1051741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1049165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1045313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (31 : ℤ)) ^ 2 = 41 * 127321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 305941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 399097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 1036381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (47 : ℤ)) ^ 2 = 229 * 22573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 1030049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1631 ^ 2 + Int.natAbs ((1631 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 1026269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1632 (h3 : 3 < 1632) : ∃ p : ℕ, IsLeastPrimeSumSq 1632 p ∧ p < 1632 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2660162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1772355 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (5 : ℤ)) ^ 2 = 521 * 10193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 48661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1058213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1056917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1632 ^ 2 + Int.natAbs ((1632 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 310097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1633 (h3 : 3 < 1633) : ∃ p : ℕ, IsLeastPrimeSumSq 1633 p ∧ p < 1633 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2663425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (3 : ℤ)) ^ 2 = 337 * 15797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 312769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1062113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (11 : ℤ)) ^ 2 = 1061 * 4993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (13 : ℤ)) ^ 2 = 1889 * 2801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1055629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1054337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (23 : ℤ)) ^ 2 = 23 * 228643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1047901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 307829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1042781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1633 ^ 2 + Int.natAbs ((1633 : ℤ) - (41 : ℤ)) ^ 2 = 109 * 47717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1634 (h3 : 3 < 1634) : ∃ p : ℕ, IsLeastPrimeSumSq 1634 p ∧ p < 1634 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2666690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 410009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 143881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1063417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1634 ^ 2 + Int.natAbs ((1634 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1060817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1635 (h3 : 3 < 1635) : ∃ p : ℕ, IsLeastPrimeSumSq 1635 p ∧ p < 1635 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2669957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1778883 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1066025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 52709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1635 ^ 2 + Int.natAbs ((1635 : ℤ) - (11 : ℤ)) ^ 2 = 1493 * 3557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1636 (h3 : 3 < 1636) : ∃ p : ℕ, IsLeastPrimeSumSq 1636 p ∧ p < 1636 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1636 ^ 2 + Int.natAbs ((1636 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1636 ^ 2 + Int.natAbs ((1636 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2673226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1636 ^ 2 + Int.natAbs ((1636 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1636 ^ 2 + Int.natAbs ((1636 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1068637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1636 ^ 2 + Int.natAbs ((1636 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1636 ^ 2 + Int.natAbs ((1636 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 313921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1637 (h3 : 3 < 1637) : ∃ p : ℕ, IsLeastPrimeSumSq 1637 p ∧ p < 1637 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1637 ^ 2 + Int.natAbs ((1637 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1637 ^ 2 + Int.natAbs ((1637 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2676497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1637 ^ 2 + Int.natAbs ((1637 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1637 ^ 2 + Int.natAbs ((1637 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1069945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1638 (h3 : 3 < 1638) : ∃ p : ℕ, IsLeastPrimeSumSq 1638 p ∧ p < 1638 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1638 ^ 2 + Int.natAbs ((1638 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1638 ^ 2 + Int.natAbs ((1638 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2679770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1638 ^ 2 + Int.natAbs ((1638 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1638 ^ 2 + Int.natAbs ((1638 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1785423 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1639 (h3 : 3 < 1639) : ∃ p : ℕ, IsLeastPrimeSumSq 1639 p ∧ p < 1639 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2683045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 144941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (5 : ℤ)) ^ 2 = 2053 * 2609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1069949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1067341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 313541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1063441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 408517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1639 ^ 2 + Int.natAbs ((1639 : ℤ) - (23 : ℤ)) ^ 2 = 409 * 12953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1640 (h3 : 3 < 1640) : ∃ p : ℕ, IsLeastPrimeSumSq 1640 p ∧ p < 1640 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2686322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 73553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1072565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1640 ^ 2 + Int.natAbs ((1640 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 39097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1641 (h3 : 3 < 1641) : ∃ p : ℕ, IsLeastPrimeSumSq 1641 p ∧ p < 1641 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2689601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1791975 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 413029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 315461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 314693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1068653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 144061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1064753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1062161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1058285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1641 ^ 2 + Int.natAbs ((1641 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 406537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1642 (h3 : 3 < 1642) : ∃ p : ℕ, IsLeastPrimeSumSq 1642 p ∧ p < 1642 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2692882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1076497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 185377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (7 : ℤ)) ^ 2 = 797 * 6737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1071265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1642 ^ 2 + Int.natAbs ((1642 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1069961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1643 (h3 : 3 < 1643) : ∃ p : ℕ, IsLeastPrimeSumSq 1643 p ∧ p < 1643 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1643 ^ 2 + Int.natAbs ((1643 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1643 ^ 2 + Int.natAbs ((1643 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2696165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1644 (h3 : 3 < 1644) : ∃ p : ℕ, IsLeastPrimeSumSq 1644 p ∧ p < 1644 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2699450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1798539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 53357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1076501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1644 ^ 2 + Int.natAbs ((1644 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1073885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1645 (h3 : 3 < 1645) : ∃ p : ℕ, IsLeastPrimeSumSq 1645 p ∧ p < 1645 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2702737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 415553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1079125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 769867 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 413537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1645 ^ 2 + Int.natAbs ((1645 : ℤ) - (13 : ℤ)) ^ 2 = 109 * 49261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1646 (h3 : 3 < 1646) : ∃ p : ℕ, IsLeastPrimeSumSq 1646 p ∧ p < 1646 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2706026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1081753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (5 : ℤ)) ^ 2 = 457 * 11821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1646 ^ 2 + Int.natAbs ((1646 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 415049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1647 (h3 : 3 < 1647) : ∃ p : ℕ, IsLeastPrimeSumSq 1647 p ∧ p < 1647 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1647 ^ 2 + Int.natAbs ((1647 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1647 ^ 2 + Int.natAbs ((1647 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2709317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1647 ^ 2 + Int.natAbs ((1647 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1647 ^ 2 + Int.natAbs ((1647 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1805115 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1648 (h3 : 3 < 1648) : ∃ p : ℕ, IsLeastPrimeSumSq 1648 p ∧ p < 1648 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1648 ^ 2 + Int.natAbs ((1648 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1648 ^ 2 + Int.natAbs ((1648 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2712610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1648 ^ 2 + Int.natAbs ((1648 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1648 ^ 2 + Int.natAbs ((1648 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 318937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1649 (h3 : 3 < 1649) : ∃ p : ℕ, IsLeastPrimeSumSq 1649 p ∧ p < 1649 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2715905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (3 : ℤ)) ^ 2 = 149 * 36433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (5 : ℤ)) ^ 2 = 2281 * 2377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1083073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1080449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (13 : ℤ)) ^ 2 = 173 * 31189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1649 ^ 2 + Int.natAbs ((1649 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1076525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1650 (h3 : 3 < 1650) : ∃ p : ℕ, IsLeastPrimeSumSq 1650 p ∧ p < 1650 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2719202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1811703 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1085705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 417073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 491711 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (13 : ℤ)) ^ 2 = 653 * 8273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 414553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 185609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (23 : ℤ)) ^ 2 = 97 * 55357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (29 : ℤ)) ^ 2 = 269 * 19889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 314333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1650 ^ 2 + Int.natAbs ((1650 : ℤ) - (37 : ℤ)) ^ 2 = 257 * 20717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1651 (h3 : 3 < 1651) : ∃ p : ℕ, IsLeastPrimeSumSq 1651 p ∧ p < 1651 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1651 ^ 2 + Int.natAbs ((1651 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1651 ^ 2 + Int.natAbs ((1651 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2722501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1651 ^ 2 + Int.natAbs ((1651 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1651 ^ 2 + Int.natAbs ((1651 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1088341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1652 (h3 : 3 < 1652) : ∃ p : ℕ, IsLeastPrimeSumSq 1652 p ∧ p < 1652 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1652 ^ 2 + Int.natAbs ((1652 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1652 ^ 2 + Int.natAbs ((1652 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2725802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1652 ^ 2 + Int.natAbs ((1652 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1652 ^ 2 + Int.natAbs ((1652 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1089661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1653 (h3 : 3 < 1653) : ∃ p : ℕ, IsLeastPrimeSumSq 1653 p ∧ p < 1653 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2729105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1818303 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 419101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1088345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 88993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 55897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1081781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1080473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (23 : ℤ)) ^ 2 = 37 * 145657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1073957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 412561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1653 ^ 2 + Int.natAbs ((1653 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1068773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1654 (h3 : 3 < 1654) : ∃ p : ℕ, IsLeastPrimeSumSq 1654 p ∧ p < 1654 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2732410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (3 : ℤ)) ^ 2 = 1741 * 3137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 419609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1089665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1087033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 187193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1083097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 318173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1654 ^ 2 + Int.natAbs ((1654 : ℤ) - (23 : ℤ)) ^ 2 = 53 * 101809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1655 (h3 : 3 < 1655) : ∃ p : ℕ, IsLeastPrimeSumSq 1655 p ∧ p < 1655 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2735717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 133369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1092305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 188101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 418597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 319717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1655 ^ 2 + Int.natAbs ((1655 : ℤ) - (17 : ℤ)) ^ 2 = 577 * 9397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1656 (h3 : 3 < 1656) : ∃ p : ℕ, IsLeastPrimeSumSq 1656 p ∧ p < 1656 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1656 ^ 2 + Int.natAbs ((1656 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1656 ^ 2 + Int.natAbs ((1656 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2739026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1656 ^ 2 + Int.natAbs ((1656 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1656 ^ 2 + Int.natAbs ((1656 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1824915 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1657 (h3 : 3 < 1657) : ∃ p : ℕ, IsLeastPrimeSumSq 1657 p ∧ p < 1657 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1657 ^ 2 + Int.natAbs ((1657 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1657 ^ 2 + Int.natAbs ((1657 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2742337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1657 ^ 2 + Int.natAbs ((1657 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1657 ^ 2 + Int.natAbs ((1657 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1096273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1657 ^ 2 + Int.natAbs ((1657 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1657 ^ 2 + Int.natAbs ((1657 : ℤ) - (5 : ℤ)) ^ 2 = 557 * 9829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1658 (h3 : 3 < 1658) : ∃ p : ℕ, IsLeastPrimeSumSq 1658 p ∧ p < 1658 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2745650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 422153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 56509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1094953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 420121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 56237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1088369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1658 ^ 2 + Int.natAbs ((1658 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1087057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1659 (h3 : 3 < 1659) : ∃ p : ℕ, IsLeastPrimeSumSq 1659 p ∧ p < 1659 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2748965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1831539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (5 : ℤ)) ^ 2 = 2153 * 2549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1096277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1093637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 103049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1089689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1659 ^ 2 + Int.natAbs ((1659 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 102677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1660 (h3 : 3 < 1660) : ∃ p : ℕ, IsLeastPrimeSumSq 1660 p ∧ p < 1660 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2752282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 423173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1098925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (7 : ℤ)) ^ 2 = 937 * 5857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1660 ^ 2 + Int.natAbs ((1660 : ℤ) - (11 : ℤ)) ^ 2 = 233 * 23497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1661 (h3 : 3 < 1661) : ∃ p : ℕ, IsLeastPrimeSumSq 1661 p ∧ p < 1661 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2755601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1101577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 134177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 75269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 498311 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1094965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 188333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1091017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1088393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1084469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (31 : ℤ)) ^ 2 = 1709 * 3169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1661 ^ 2 + Int.natAbs ((1661 : ℤ) - (37 : ℤ)) ^ 2 = 41 * 131617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1662 (h3 : 3 < 1662) : ∃ p : ℕ, IsLeastPrimeSumSq 1662 p ∧ p < 1662 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1662 ^ 2 + Int.natAbs ((1662 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1662 ^ 2 + Int.natAbs ((1662 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2758922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1662 ^ 2 + Int.natAbs ((1662 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1662 ^ 2 + Int.natAbs ((1662 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1838175 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1663 (h3 : 3 < 1663) : ∃ p : ℕ, IsLeastPrimeSumSq 1663 p ∧ p < 1663 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1663 ^ 2 + Int.natAbs ((1663 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1663 ^ 2 + Int.natAbs ((1663 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2762245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1663 ^ 2 + Int.natAbs ((1663 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1663 ^ 2 + Int.natAbs ((1663 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 104173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1664 (h3 : 3 < 1664) : ∃ p : ℕ, IsLeastPrimeSumSq 1664 p ∧ p < 1664 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2765570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (3 : ℤ)) ^ 2 = 241 * 22937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 149221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1102909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1100261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 422669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1664 ^ 2 + Int.natAbs ((1664 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1096301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1665 (h3 : 3 < 1665) : ∃ p : ℕ, IsLeastPrimeSumSq 1665 p ∧ p < 1665 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2768897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1844823 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1105565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (7 : ℤ)) ^ 2 = 317 * 17417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 189929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 189701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (17 : ℤ)) ^ 2 = 701 * 7829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1665 ^ 2 + Int.natAbs ((1665 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 421657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1666 (h3 : 3 < 1666) : ∃ p : ℕ, IsLeastPrimeSumSq 1666 p ∧ p < 1666 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2772226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1108225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 425729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1666 ^ 2 + Int.natAbs ((1666 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 789691 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1667 (h3 : 3 < 1667) : ∃ p : ℕ, IsLeastPrimeSumSq 1667 p ∧ p < 1667 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1667 ^ 2 + Int.natAbs ((1667 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1667 ^ 2 + Int.natAbs ((1667 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2775557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1667 ^ 2 + Int.natAbs ((1667 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1667 ^ 2 + Int.natAbs ((1667 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1109557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1667 ^ 2 + Int.natAbs ((1667 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1667 ^ 2 + Int.natAbs ((1667 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 426241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1668 (h3 : 3 < 1668) : ∃ p : ℕ, IsLeastPrimeSumSq 1668 p ∧ p < 1668 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2778890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1851483 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (5 : ℤ)) ^ 2 = 1637 * 3389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1108229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1668 ^ 2 + Int.natAbs ((1668 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 425221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1669 (h3 : 3 < 1669) : ∃ p : ℕ, IsLeastPrimeSumSq 1669 p ∧ p < 1669 := by
  refine ⟨79, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2782225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 135637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 191533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1109561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1106905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (13 : ℤ)) ^ 2 = 809 * 6833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1102933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 423697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (23 : ℤ)) ^ 2 = 397 * 13841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (29 : ℤ)) ^ 2 = 229 * 23909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 1093721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1089797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 1087189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (43 : ℤ)) ^ 2 = 13 * 417649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 1083289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (53 : ℤ)) ^ 2 = 353 * 15289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (59 : ℤ)) ^ 2 = 17 * 316333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 1074245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 1070393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 1067833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1669 ^ 2 + Int.natAbs ((1669 : ℤ) - (73 : ℤ)) ^ 2 = 1777 * 3001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1670 (h3 : 3 < 1670) : ∃ p : ℕ, IsLeastPrimeSumSq 1670 p ∧ p < 1670 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1670 ^ 2 + Int.natAbs ((1670 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1670 ^ 2 + Int.natAbs ((1670 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2785562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1670 ^ 2 + Int.natAbs ((1670 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1670 ^ 2 + Int.natAbs ((1670 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 327517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1670 ^ 2 + Int.natAbs ((1670 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1670 ^ 2 + Int.natAbs ((1670 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1112225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1671 (h3 : 3 < 1671) : ∃ p : ℕ, IsLeastPrimeSumSq 1671 p ∧ p < 1671 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2788901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1858155 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 191993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 150301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 426757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1671 ^ 2 + Int.natAbs ((1671 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1108241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1672 (h3 : 3 < 1672) : ∃ p : ℕ, IsLeastPrimeSumSq 1672 p ∧ p < 1672 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1672 ^ 2 + Int.natAbs ((1672 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1672 ^ 2 + Int.natAbs ((1672 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2792242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1672 ^ 2 + Int.natAbs ((1672 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1672 ^ 2 + Int.natAbs ((1672 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1116229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1673 (h3 : 3 < 1673) : ∃ p : ℕ, IsLeastPrimeSumSq 1673 p ∧ p < 1673 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2795585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 429833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 32261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1114897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (11 : ℤ)) ^ 2 = 409 * 13597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 326737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1108253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1106929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (23 : ℤ)) ^ 2 = 41 * 134669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1100333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (31 : ℤ)) ^ 2 = 53 * 103681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1095085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 420181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (43 : ℤ)) ^ 2 = 41 * 133069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1673 ^ 2 + Int.natAbs ((1673 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 1088561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1674 (h3 : 3 < 1674) : ∃ p : ℕ, IsLeastPrimeSumSq 1674 p ∧ p < 1674 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1674 ^ 2 + Int.natAbs ((1674 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1674 ^ 2 + Int.natAbs ((1674 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2798930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1674 ^ 2 + Int.natAbs ((1674 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1674 ^ 2 + Int.natAbs ((1674 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1864839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1675 (h3 : 3 < 1675) : ∃ p : ℕ, IsLeastPrimeSumSq 1675 p ∧ p < 1675 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2802277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (3 : ℤ)) ^ 2 = 2017 * 2777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1118905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 328697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 327913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (13 : ℤ)) ^ 2 = 353 * 15773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (17 : ℤ)) ^ 2 = 461 * 12049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1675 ^ 2 + Int.natAbs ((1675 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 191309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1676 (h3 : 3 < 1676) : ∃ p : ℕ, IsLeastPrimeSumSq 1676 p ∧ p < 1676 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2805626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1121581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 76729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1676 ^ 2 + Int.natAbs ((1676 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 430349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1677 (h3 : 3 < 1677) : ∃ p : ℕ, IsLeastPrimeSumSq 1677 p ∧ p < 1677 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1677 ^ 2 + Int.natAbs ((1677 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1677 ^ 2 + Int.natAbs ((1677 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2808977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1677 ^ 2 + Int.natAbs ((1677 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1677 ^ 2 + Int.natAbs ((1677 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1871535 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1677 ^ 2 + Int.natAbs ((1677 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1677 ^ 2 + Int.natAbs ((1677 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 91933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1678 (h3 : 3 < 1678) : ∃ p : ℕ, IsLeastPrimeSumSq 1678 p ∧ p < 1678 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1678 ^ 2 + Int.natAbs ((1678 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1678 ^ 2 + Int.natAbs ((1678 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2812330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1679 (h3 : 3 < 1679) : ∃ p : ℕ, IsLeastPrimeSumSq 1679 p ∧ p < 1679 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2815685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 106189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 432409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1122925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1679 ^ 2 + Int.natAbs ((1679 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1120253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1680 (h3 : 3 < 1680) : ∃ p : ℕ, IsLeastPrimeSumSq 1680 p ∧ p < 1680 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2819042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1878243 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1125605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1680 ^ 2 + Int.natAbs ((1680 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 803047 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1681 (h3 : 3 < 1681) : ∃ p : ℕ, IsLeastPrimeSumSq 1681 p ∧ p < 1681 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2822401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1128289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (5 : ℤ)) ^ 2 = 653 * 8629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 331061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 431897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1681 ^ 2 + Int.natAbs ((1681 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1121597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1682 (h3 : 3 < 1682) : ∃ p : ℕ, IsLeastPrimeSumSq 1682 p ∧ p < 1682 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1682 ^ 2 + Int.natAbs ((1682 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1682 ^ 2 + Int.natAbs ((1682 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2825762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1682 ^ 2 + Int.natAbs ((1682 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1682 ^ 2 + Int.natAbs ((1682 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1129633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1683 (h3 : 3 < 1683) : ∃ p : ℕ, IsLeastPrimeSumSq 1683 p ∧ p < 1683 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2829125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1884963 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 92593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1128293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 511643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 193841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1121609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1120277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 429853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1683 ^ 2 + Int.natAbs ((1683 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1113641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1684 (h3 : 3 < 1684) : ∃ p : ℕ, IsLeastPrimeSumSq 1684 p ∧ p < 1684 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2832490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 435509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 332641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1129637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1126957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (13 : ℤ)) ^ 2 = 137 * 41081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1122949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1684 ^ 2 + Int.natAbs ((1684 : ℤ) - (19 : ℤ)) ^ 2 = 349 * 16069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1685 (h3 : 3 < 1685) : ∃ p : ℕ, IsLeastPrimeSumSq 1685 p ∧ p < 1685 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2835857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (3 : ℤ)) ^ 2 = 1213 * 4673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1132325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 434993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1685 ^ 2 + Int.natAbs ((1685 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 331853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1686 (h3 : 3 < 1686) : ∃ p : ℕ, IsLeastPrimeSumSq 1686 p ∧ p < 1686 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1686 ^ 2 + Int.natAbs ((1686 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1686 ^ 2 + Int.natAbs ((1686 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2839226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1686 ^ 2 + Int.natAbs ((1686 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1686 ^ 2 + Int.natAbs ((1686 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1891695 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1687 (h3 : 3 < 1687) : ∃ p : ℕ, IsLeastPrimeSumSq 1687 p ∧ p < 1687 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2842597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1136365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 333829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 809767 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1130989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1687 ^ 2 + Int.natAbs ((1687 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1129649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1688 (h3 : 3 < 1688) : ∃ p : ℕ, IsLeastPrimeSumSq 1688 p ∧ p < 1688 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1688 ^ 2 + Int.natAbs ((1688 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1688 ^ 2 + Int.natAbs ((1688 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2845970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1689 (h3 : 3 < 1689) : ∃ p : ℕ, IsLeastPrimeSumSq 1689 p ∧ p < 1689 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1689 ^ 2 + Int.natAbs ((1689 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1689 ^ 2 + Int.natAbs ((1689 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2849345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1689 ^ 2 + Int.natAbs ((1689 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1689 ^ 2 + Int.natAbs ((1689 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1898439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1690 (h3 : 3 < 1690) : ∃ p : ℕ, IsLeastPrimeSumSq 1690 p ∧ p < 1690 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2852722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (3 : ℤ)) ^ 2 = 1373 * 4153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1139065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1690 ^ 2 + Int.natAbs ((1690 : ℤ) - (7 : ℤ)) ^ 2 = 229 * 24841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1691 (h3 : 3 < 1691) : ∃ p : ℕ, IsLeastPrimeSumSq 1691 p ∧ p < 1691 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2856101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1141765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 41621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (7 : ℤ)) ^ 2 = 373 * 15269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (11 : ℤ)) ^ 2 = 457 * 12433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1135033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 195233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1131013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 1128341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1691 ^ 2 + Int.natAbs ((1691 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1124345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1692 (h3 : 3 < 1692) : ∃ p : ℕ, IsLeastPrimeSumSq 1692 p ∧ p < 1692 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2859482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1905195 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 439141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 335417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1137725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1692 ^ 2 + Int.natAbs ((1692 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 1136381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1693 (h3 : 3 < 1693) : ∃ p : ℕ, IsLeastPrimeSumSq 1693 p ∧ p < 1693 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2862865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 93809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 439661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1141769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 153929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 107333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1135045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 1133705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (23 : ℤ)) ^ 2 = 89 * 63541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 1127029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 432961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 1121717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1693 ^ 2 + Int.natAbs ((1693 : ℤ) - (41 : ℤ)) ^ 2 = 857 * 6529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1694 (h3 : 3 < 1694) : ∃ p : ℕ, IsLeastPrimeSumSq 1694 p ∧ p < 1694 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2866250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 154841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 107969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1143121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 1140425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 196393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 1136393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 138421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1694 ^ 2 + Int.natAbs ((1694 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 435529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1695 (h3 : 3 < 1695) : ∃ p : ℕ, IsLeastPrimeSumSq 1695 p ∧ p < 1695 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1695 ^ 2 + Int.natAbs ((1695 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1695 ^ 2 + Int.natAbs ((1695 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2869637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1695 ^ 2 + Int.natAbs ((1695 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1695 ^ 2 + Int.natAbs ((1695 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1911963 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1695 ^ 2 + Int.natAbs ((1695 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1695 ^ 2 + Int.natAbs ((1695 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 1145825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1696 (h3 : 3 < 1696) : ∃ p : ℕ, IsLeastPrimeSumSq 1696 p ∧ p < 1696 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1696 ^ 2 + Int.natAbs ((1696 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1696 ^ 2 + Int.natAbs ((1696 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2873026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1696 ^ 2 + Int.natAbs ((1696 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1696 ^ 2 + Int.natAbs ((1696 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1148533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1696 ^ 2 + Int.natAbs ((1696 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1696 ^ 2 + Int.natAbs ((1696 : ℤ) - (5 : ℤ)) ^ 2 = 353 * 16249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1697 (h3 : 3 < 1697) : ∃ p : ℕ, IsLeastPrimeSumSq 1697 p ∧ p < 1697 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1697 ^ 2 + Int.natAbs ((1697 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1697 ^ 2 + Int.natAbs ((1697 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2876417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1697 ^ 2 + Int.natAbs ((1697 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1697 ^ 2 + Int.natAbs ((1697 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 1149889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1698 (h3 : 3 < 1698) : ∃ p : ℕ, IsLeastPrimeSumSq 1698 p ∧ p < 1698 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2879810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1918743 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 198257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1698 ^ 2 + Int.natAbs ((1698 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 1148537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1699 (h3 : 3 < 1699) : ∃ p : ℕ, IsLeastPrimeSumSq 1699 p ∧ p < 1699 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1699 ^ 2 + Int.natAbs ((1699 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1699 ^ 2 + Int.natAbs ((1699 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2883205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1699 ^ 2 + Int.natAbs ((1699 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1699 ^ 2 + Int.natAbs ((1699 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 443309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1700 (h3 : 3 < 1700) : ∃ p : ℕ, IsLeastPrimeSumSq 1700 p ∧ p < 1700 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1700 ^ 2 + Int.natAbs ((1700 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1700 ^ 2 + Int.natAbs ((1700 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 2886602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs

private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
  · exact exists_1556 h0
  · exact exists_1557 h0
  · exact exists_1558 h0
  · exact exists_1559 h0
  · exact exists_1560 h0
  · exact exists_1561 h0
  · exact exists_1562 h0
  · exact exists_1563 h0
  · exact exists_1564 h0
  · exact exists_1565 h0
  · exact exists_1566 h0
  · exact exists_1567 h0
  · exact exists_1568 h0
  · exact exists_1569 h0
  · exact exists_1570 h0
  · exact exists_1571 h0
  · exact exists_1572 h0
  · exact exists_1573 h0
  · exact exists_1574 h0
  · exact exists_1575 h0
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1576 h0
  · exact exists_1577 h0
  · exact exists_1578 h0
  · exact exists_1579 h0
  · exact exists_1580 h0
  · exact exists_1581 h0
  · exact exists_1582 h0
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
  · exact exists_1587 h0
  · exact exists_1588 h0
  · exact exists_1589 h0
  · exact exists_1590 h0
  · exact exists_1591 h0
  · exact exists_1592 h0
  · exact exists_1593 h0
  · exact exists_1594 h0
  · exact exists_1595 h0
  · exact exists_1596 h0
  · exact exists_1597 h0
  · exact exists_1598 h0
  · exact exists_1599 h0
  · exact exists_1600 h0
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
  · exact exists_1606 h0
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
  · exact exists_1612 h0
  · exact exists_1613 h0
  · exact exists_1614 h0
  · exact exists_1615 h0
  · exact exists_1616 h0
  · exact exists_1617 h0
  · exact exists_1618 h0
  · exact exists_1619 h0
  · exact exists_1620 h0
  · exact exists_1621 h0
  · exact exists_1622 h0
  · exact exists_1623 h0
  · exact exists_1624 h0
  · exact exists_1625 h0
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
  · exact exists_1631 h0
  · exact exists_1632 h0
  · exact exists_1633 h0
  · exact exists_1634 h0
  · exact exists_1635 h0
  · exact exists_1636 h0
  · exact exists_1637 h0
  · exact exists_1638 h0
  · exact exists_1639 h0
  · exact exists_1640 h0
  · exact exists_1641 h0
  · exact exists_1642 h0
  · exact exists_1643 h0
  · exact exists_1644 h0
  · exact exists_1645 h0
  · exact exists_1646 h0
  · exact exists_1647 h0
  · exact exists_1648 h0
  · exact exists_1649 h0
  · exact exists_1650 h0
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
  · exact exists_1656 h0
  · exact exists_1657 h0
  · exact exists_1658 h0
  · exact exists_1659 h0
  · exact exists_1660 h0
  · exact exists_1661 h0
  · exact exists_1662 h0
  · exact exists_1663 h0
  · exact exists_1664 h0
  · exact exists_1665 h0
  · exact exists_1666 h0
  · exact exists_1667 h0
  · exact exists_1668 h0
  · exact exists_1669 h0
  · exact exists_1670 h0
  · exact exists_1671 h0
  · exact exists_1672 h0
  · exact exists_1673 h0
  · exact exists_1674 h0
  · exact exists_1675 h0
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
  · exact exists_1681 h0
  · exact exists_1682 h0
  · exact exists_1683 h0
  · exact exists_1684 h0
  · exact exists_1685 h0
  · exact exists_1686 h0
  · exact exists_1687 h0
  · exact exists_1688 h0
  · exact exists_1689 h0
  · exact exists_1690 h0
  · exact exists_1691 h0
  · exact exists_1692 h0
  · exact exists_1693 h0
  · exact exists_1694 h0
  · exact exists_1695 h0
  · exact exists_1696 h0
  · exact exists_1697 h0
  · exact exists_1698 h0
  · exact exists_1699 h0
  · exact exists_1700 h0

private theorem of_range (n : ℕ) (hlo : 1551 ≤ n) (hN : n ≤ 1700) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n hlo (Nat.lt_succ_iff.mp h1576) h0
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact block_1576_1600 n h1576 (Nat.lt_succ_iff.mp h1601) h0
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n h1601 (Nat.lt_succ_iff.mp h1626) h0
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651) h0
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676) h0
  exact block_1676_1700 n h1676 hN h0

def H1 : Prop := ∀ n : ℕ, 1550 < n → n ≤ 1700 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 1700 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1551 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1700
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
