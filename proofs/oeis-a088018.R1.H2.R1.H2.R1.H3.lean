import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨7127, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7457, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7307, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7211, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7487, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7331, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7349, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7547, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨7757, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7877, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7949, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8009, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7547, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7589, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7559, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨8219, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8387, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8087, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8537, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8291, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8429, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8231, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8009, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨8819, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8969, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8597, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8537, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8627, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8999, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8861, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8837, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9011, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨9239, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9419, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9341, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9281, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9629, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9041, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9461, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9431, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9011, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9437, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨9629, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9857, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9929, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10007, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9677, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9767, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9719, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501 
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 
  exact C9501 n (by omega) h2 
