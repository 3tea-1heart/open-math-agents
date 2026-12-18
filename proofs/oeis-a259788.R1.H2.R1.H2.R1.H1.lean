import OMAReductions.R_oeis_a259788_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C451 : ∀ n : ℕ, 451 ≤ n → n ≤ 950 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨719, ?_, ?_, 359, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨839, ?_, ?_, 419, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨983, ?_, ?_, 491, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨563, ?_, ?_, 281, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨503, ?_, ?_, 251, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨587, ?_, ?_, 293, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨863, ?_, ?_, 431, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨887, ?_, ?_, 443, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨467, ?_, ?_, 233, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨479, ?_, ?_, 239, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C951 : ∀ n : ℕ, 951 ≤ n → n ≤ 1450 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1187, ?_, ?_, 593, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1283, ?_, ?_, 641, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1439, ?_, ?_, 719, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1367, ?_, ?_, 683, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1019, ?_, ?_, 509, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨983, ?_, ?_, 491, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1307, ?_, ?_, 653, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1319, ?_, ?_, 659, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1487, ?_, ?_, 743, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1451 : ∀ n : ℕ, 1451 ≤ n → n ≤ 1950 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1823, ?_, ?_, 911, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1619, ?_, ?_, 809, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1907, ?_, ?_, 953, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2027, ?_, ?_, 1013, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1487, ?_, ?_, 743, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨1523, ?_, ?_, 761, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1951 : ∀ n : ℕ, 1951 ≤ n → n ≤ 2450 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2447, ?_, ?_, 1223, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2207, ?_, ?_, 1103, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2027, ?_, ?_, 1013, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2099, ?_, ?_, 1049, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2063, ?_, ?_, 1031, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2039, ?_, ?_, 1019, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2459, ?_, ?_, 1229, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2451 : ∀ n : ℕ, 2451 ≤ n → n ≤ 2500 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2579, ?_, ?_, 1289, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2459, ?_, ?_, 1229, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a259788_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c451 : n ≤ 950
  · exact C451 n (by omega) c451 x0
  by_cases c951 : n ≤ 1450
  · exact C951 n (by omega) c951 x0
  by_cases c1451 : n ≤ 1950
  · exact C1451 n (by omega) c1451 x0
  by_cases c1951 : n ≤ 2450
  · exact C1951 n (by omega) c1951 x0
  exact C2451 n (by omega) h2 x0
