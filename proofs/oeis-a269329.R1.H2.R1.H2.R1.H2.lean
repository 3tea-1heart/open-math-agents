import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨139, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨59, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨59, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001 x0
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  exact C5501 n (by omega) h2 x0
