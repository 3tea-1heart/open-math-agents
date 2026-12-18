import OMAReductions.R_oeis_a259788_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4679, ?_, ?_, 2339, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4919, ?_, ?_, 2459, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4787, ?_, ?_, 2393, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5087, ?_, ?_, 2543, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4547, ?_, ?_, 2273, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4703, ?_, ?_, 2351, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4799, ?_, ?_, 2399, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5387, ?_, ?_, 2693, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5087, ?_, ?_, 2543, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5483, ?_, ?_, 2741, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5507, ?_, ?_, 2753, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5099, ?_, ?_, 2549, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5399, ?_, ?_, 2699, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5807, ?_, ?_, 2903, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5639, ?_, ?_, 2819, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5879, ?_, ?_, 2939, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨6047, ?_, ?_, 3023, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5927, ?_, ?_, 2963, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5939, ?_, ?_, 2969, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨5507, ?_, ?_, 2753, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨6599, ?_, ?_, 3299, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨6047, ?_, ?_, 3023, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a259788_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  exact C6001 n (by omega) h2 x0
