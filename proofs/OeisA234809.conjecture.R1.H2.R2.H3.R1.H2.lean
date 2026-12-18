import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Odd n → 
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
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨284, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Odd n → 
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
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨600, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → Odd n → 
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
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → Odd n → 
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
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨158, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → Odd n → 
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
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → Odd n → 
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
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨468, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11001 : ∀ n : ℕ, 11001 ≤ n → n ≤ 11500 → Odd n → 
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
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨270, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11501 : ∀ n : ℕ, 11501 ≤ n → n ≤ 12000 → Odd n → 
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
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨230, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨270, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H2

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H2 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H2 := by
  intro n h1 h2 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501 x0
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001 x0
  by_cases c10501 : n ≤ 11000
  · exact C10501 n (by omega) c10501 x0
  by_cases c11001 : n ≤ 11500
  · exact C11001 n (by omega) c11001 x0
  exact C11501 n (by omega) h2 x0
