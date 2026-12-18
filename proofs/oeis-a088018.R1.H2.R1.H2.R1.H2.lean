import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨4421, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4337, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4217, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4481, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4091, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4127, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4049, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4157, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4517, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4019, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4259, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4229, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4241, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4271, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4001, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨4931, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4637, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4721, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4787, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4967, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5009, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4547, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4517, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4649, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4799, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨5417, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5231, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5099, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5279, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5477, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5441, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5501, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5021, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5009, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨6089, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5639, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5849, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5741, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5519, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5867, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5651, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5879, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5657, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5501, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨6449, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6089, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6269, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6197, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6359, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6551, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6131, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6299, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨6659, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6947, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6761, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6551, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6869, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7127, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6827, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6689, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6569, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6779, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6701, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6791, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6959, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H2 := by
  intro n h1 h2 
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 
  exact C6501 n (by omega) h2 
