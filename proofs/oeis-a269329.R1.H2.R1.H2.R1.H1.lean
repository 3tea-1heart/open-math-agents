import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C813 : ∀ n : ℕ, 813 ≤ n → n ≤ 1312 → Odd n → 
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
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1313 : ∀ n : ℕ, 1313 ≤ n → n ≤ 1812 → Odd n → 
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
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1813 : ∀ n : ℕ, 1813 ≤ n → n ≤ 2312 → Odd n → 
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
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2313 : ∀ n : ℕ, 2313 ≤ n → n ≤ 2812 → Odd n → 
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
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2813 : ∀ n : ℕ, 2813 ≤ n → n ≤ 3000 → Odd n → 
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
    | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a269329_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c813 : n ≤ 1312
  · exact C813 n (by omega) c813 x0
  by_cases c1313 : n ≤ 1812
  · exact C1313 n (by omega) c1313 x0
  by_cases c1813 : n ≤ 2312
  · exact C1813 n (by omega) c1813 x0
  by_cases c2313 : n ≤ 2812
  · exact C2313 n (by omega) c2313 x0
  exact C2813 n (by omega) h2 x0
