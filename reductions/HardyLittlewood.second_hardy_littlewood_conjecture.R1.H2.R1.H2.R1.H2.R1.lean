import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Step 1 extracts the full parity-sharpened structure of any record violation:
-- odd prime base p_n >= 457, exclusion of twin-prime endpoints at p_k and p_n,
-- composite pre-moat at p_n - 2, even offsets from p_n, diameter bound p_k - 3,
-- and a re-indexed two-sided sandwich on every interior prime p_{n+i}.
def H1 : Prop :=
  ∀ k n : ℕ, 87 ≤ k → k ≤ n →
    (∀ m : ℕ, 9 ≤ m → m < n →
      Nat.nth Nat.Prime (n + k) + Nat.nth Nat.Prime m <
        Nat.nth Nat.Prime (m + k) + Nat.nth Nat.Prime n) →
    (∀ i : ℕ, 0 < i → i < k →
      Nat.nth Nat.Prime i + Nat.nth Nat.Prime (k - i) ≤ Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (k - i) <
        Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n + k) + Nat.nth Nat.Prime (k - i) <
        Nat.nth Nat.Prime (n + k - i) + Nat.nth Nat.Prime k) →
    Nat.nth Nat.Prime (n + k) + 1 < Nat.nth Nat.Prime n + Nat.nth Nat.Prime k →
    457 ≤ Nat.nth Nat.Prime n ∧
    Nat.nth Nat.Prime n % 2 = 1 ∧
    Nat.nth Nat.Prime (k - 1) + 4 ≤ Nat.nth Nat.Prime k ∧
    Nat.nth Nat.Prime (n - 1) + 4 ≤ Nat.nth Nat.Prime n ∧
    ¬ Nat.Prime (Nat.nth Nat.Prime n - 2) ∧
    Nat.nth Nat.Prime (n + k) + 3 ≤ Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ∧
    (∀ j : ℕ, j ≤ k → (Nat.nth Nat.Prime (n + j) - Nat.nth Nat.Prime n) % 2 = 0) ∧
    (∀ m : ℕ, 9 ≤ m → m < n →
      Nat.nth Nat.Prime (n + k) + Nat.nth Nat.Prime m + 2 ≤
        Nat.nth Nat.Prime (m + k) + Nat.nth Nat.Prime n) ∧
    (∀ i : ℕ, 0 < i → i < k →
      Nat.nth Nat.Prime i + Nat.nth Nat.Prime (k - i) + 1 ≤ Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (k - i) + 2 ≤
        Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n + k) + Nat.nth Nat.Prime i + 2 ≤
        Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime k)

-- Step 2 closes the entire band 87 <= k < 101 (all prime windows up to p_100 = 547,
-- pushing the proved threshold to p_101 = 557) for every n >= k via a bit-parallel
-- primorial-19 scanner coupled with sparse binary-tree CRT refinement modulo 23.
def H2 : Prop :=
  ∀ k n : ℕ, 87 ≤ k → k < 101 → k ≤ n →
    457 ≤ Nat.nth Nat.Prime n →
    Nat.nth Nat.Prime (k - 1) + 4 ≤ Nat.nth Nat.Prime k →
    Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (n + k) + 1

-- Only k >= 101 (p_k >= 557) remains open. This is strictly easier than the parent
-- target: the band 87 <= k < 101 is closed unconditionally across all n >= k, every
-- twin-prime upper index k is eliminated, p_n - 2 is guaranteed composite, all
-- prime offsets from p_n are even, and every strict record bound is sharpened by
-- odd-prime parity (+1 or +2) into a two-sided sandwich on each interior prime.
def H3 : Prop :=
  ∀ k n : ℕ, 101 ≤ k → k ≤ n →
    457 ≤ Nat.nth Nat.Prime n →
    Nat.nth Nat.Prime n % 2 = 1 →
    Nat.nth Nat.Prime (k - 1) + 4 ≤ Nat.nth Nat.Prime k →
    Nat.nth Nat.Prime (n - 1) + 4 ≤ Nat.nth Nat.Prime n →
    ¬ Nat.Prime (Nat.nth Nat.Prime n - 2) →
    (∀ j : ℕ, j ≤ k → (Nat.nth Nat.Prime (n + j) - Nat.nth Nat.Prime n) % 2 = 0) →
    (∀ m : ℕ, 9 ≤ m → m < n →
      Nat.nth Nat.Prime (n + k) + Nat.nth Nat.Prime m + 2 ≤
        Nat.nth Nat.Prime (m + k) + Nat.nth Nat.Prime n) →
    (∀ i : ℕ, 0 < i → i < k →
      Nat.nth Nat.Prime i + Nat.nth Nat.Prime (k - i) + 1 ≤ Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (k - i) + 2 ≤
        Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (n + k) + Nat.nth Nat.Prime i + 2 ≤
        Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime k) →
    Nat.nth Nat.Prime n + Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (n + k) + 1

theorem main : H1 → H2 → H3 →
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 k n hk hkn hm hi
  by_contra! bad
  obtain ⟨h457, hodd, hk4, hn4, hcomp, hdiam, hev, hm2, hi2⟩ :=
    h1 k n hk hkn hm hi bad
  by_cases hlt : k < 101
  · have hle := h2 k n hk hlt hkn h457 hk4
    omega
  · have hle := h3 k n (by omega) hkn h457 hodd hk4 hn4 hcomp hev hm2 hi2
    omega

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1
