import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12500 → Odd n → 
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
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨270, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ n : ℕ, 12501 ≤ n → n ≤ 13000 → Odd n → 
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
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨354, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨224, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13500 → Odd n → 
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
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨158, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨228, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ n : ℕ, 13501 ≤ n → n ≤ 14000 → Odd n → 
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
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨224, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14500 → Odd n → 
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
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨270, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ n : ℕ, 14501 ≤ n → n ≤ 15000 → Odd n → 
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
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨228, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨158, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15500 → Odd n → 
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
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨194, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨128, ?_, ?_, ?_, Or.inl ⟨7, ?_⟩⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ n : ℕ, 15501 ≤ n → n ≤ 16000 → Odd n → 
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
    | (refine ⟨44, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨510, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨98, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨200, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num; done)
    | (refine ⟨174, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H3

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H3 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H3 := by
  intro n h1 h2 x0
  by_cases c12001 : n ≤ 12500
  · exact C12001 n (by omega) c12001 x0
  by_cases c12501 : n ≤ 13000
  · exact C12501 n (by omega) c12501 x0
  by_cases c13001 : n ≤ 13500
  · exact C13001 n (by omega) c13001 x0
  by_cases c13501 : n ≤ 14000
  · exact C13501 n (by omega) c13501 x0
  by_cases c14001 : n ≤ 14500
  · exact C14001 n (by omega) c14001 x0
  by_cases c14501 : n ≤ 15000
  · exact C14501 n (by omega) c14501 x0
  by_cases c15001 : n ≤ 15500
  · exact C15001 n (by omega) c15001 x0
  exact C15501 n (by omega) h2 x0
