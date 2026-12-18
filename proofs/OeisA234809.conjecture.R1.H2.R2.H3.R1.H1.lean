import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨158, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨230, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨228, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨158, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨270, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨224, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨228, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨354, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, Or.inl ⟨1, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, Or.inl ⟨3, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨228, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨224, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H1

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H1 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro n h1 h2 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  exact C7501 n (by omega) h2 x0
