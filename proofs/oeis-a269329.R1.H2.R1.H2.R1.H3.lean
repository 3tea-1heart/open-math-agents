import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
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
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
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
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨109, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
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
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Odd n → 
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
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Odd n → 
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
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  exact C8501 n (by omega) h2 x0
