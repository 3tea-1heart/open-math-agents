import OMAReductions.R_oeis_a259788_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ n : ℕ, 2501 ≤ n → n ≤ 3000 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2819, ?_, ?_, 1409, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2579, ?_, ?_, 1289, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2879, ?_, ?_, 1439, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2963, ?_, ?_, 1481, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2999, ?_, ?_, 1499, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨2903, ?_, ?_, 1451, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3023, ?_, ?_, 1511, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3467, ?_, ?_, 1733, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3119, ?_, ?_, 1559, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3167, ?_, ?_, 1583, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3203, ?_, ?_, 1601, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3623, ?_, ?_, 1811, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3023, ?_, ?_, 1511, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3779, ?_, ?_, 1889, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3623, ?_, ?_, 1811, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3947, ?_, ?_, 1973, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3863, ?_, ?_, 1931, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4007, ?_, ?_, 2003, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨3803, ?_, ?_, 1901, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → 24 ≤ n → 
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4547, ?_, ?_, 2273, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4259, ?_, ?_, 2129, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4079, ?_, ?_, 2039, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4127, ?_, ?_, 2063, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4283, ?_, ?_, 2141, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4139, ?_, ?_, 2069, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a259788.IsSafePrime; refine ⟨4007, ?_, ?_, 2003, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a259788_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a259788_R1_H2_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c2501 : n ≤ 3000
  · exact C2501 n (by omega) c2501 x0
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001 x0
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501 x0
  exact C4001 n (by omega) h2 x0
