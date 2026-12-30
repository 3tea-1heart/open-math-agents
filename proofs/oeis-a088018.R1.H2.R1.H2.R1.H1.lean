import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1151 : ∀ n : ℕ, 1151 ≤ n → n ≤ 1650 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨1607, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1427, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1229, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1277, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1667, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1481, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1451, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1319, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1289, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1301, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1619, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1487, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1151, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1651 : ∀ n : ℕ, 1651 ≤ n → n ≤ 2150 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨1871, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1787, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1931, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2081, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1997, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1697, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2027, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1721, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2111, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1949, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2129, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1667, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2141, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2237, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨1877, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2087, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2151 : ∀ n : ℕ, 2151 ≤ n → n ≤ 2650 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨2549, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2237, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2657, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2309, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2381, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2591, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2267, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2339, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2651 : ∀ n : ℕ, 2651 ≤ n → n ≤ 3150 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨2969, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3119, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2789, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3167, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2687, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2999, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2711, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2729, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2801, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2657, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3151 : ∀ n : ℕ, 3151 ≤ n → n ≤ 3650 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨3251, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3461, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3671, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3527, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3299, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3329, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3359, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3581, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3389, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3557, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3167, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3371, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3539, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3257, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3467, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3651 : ∀ n : ℕ, 3651 ≤ n → n ≤ 4000 → 
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n h1 h2 
  interval_cases n <;> first
    | (refine ⟨3767, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4001, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3917, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3821, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3851, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3671, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3929, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a088018_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 
  by_cases c1151 : n ≤ 1650
  · exact C1151 n (by omega) c1151 
  by_cases c1651 : n ≤ 2150
  · exact C1651 n (by omega) c1651 
  by_cases c2151 : n ≤ 2650
  · exact C2151 n (by omega) c2151 
  by_cases c2651 : n ≤ 3150
  · exact C2651 n (by omega) c2651 
  by_cases c3151 : n ≤ 3650
  · exact C3151 n (by omega) c3151 
  exact C3651 n (by omega) h2 
