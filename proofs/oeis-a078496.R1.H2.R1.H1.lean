import OMAReductions.R_oeis_a078496_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a078496_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9796 : ∀ n : ℕ, 9796 ≤ n → n ≤ 10295 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨10009, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10039, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10067, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10247, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9791, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9859, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9851, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9949, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9941, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10169, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9767, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9739, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9733, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9787, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9743, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9623, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9817, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9871, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9883, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9839, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9769, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9803, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9931, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9661, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9907, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9923, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10007, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10079, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10103, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10139, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10141, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10133, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10091, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10111, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10163, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10193, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10223, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10177, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10253, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10243, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10296 : ∀ n : ℕ, 10296 ≤ n → n ≤ 10795 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨10273, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10601, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10639, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10289, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10391, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10399, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10427, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10529, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10559, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10651, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10271, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10267, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10331, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10259, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9883, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10141, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10253, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10369, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10337, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10429, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10321, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10453, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10343, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10459, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10499, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10477, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10487, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10567, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10589, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10597, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10627, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10663, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10657, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10687, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10667, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10631, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10753, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10709, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10711, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10796 : ∀ n : ℕ, 10796 ≤ n → n ≤ 11295 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨11057, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10739, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10771, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10847, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10781, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10831, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10867, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10889, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10979, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11047, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11059, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11069, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10987, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11149, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10691, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10799, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10789, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10861, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10891, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10903, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10939, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10937, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10837, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11027, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11113, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11093, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11083, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11161, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11213, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11173, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11197, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11243, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11177, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11159, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11257, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11296 : ∀ n : ℕ, 11296 ≤ n → n ≤ 11795 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨11399, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11383, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11239, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11251, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11329, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11423, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11443, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11503, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11497, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11411, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11527, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11657, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11777, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11287, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11273, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11161, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11279, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11159, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11087, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11351, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11447, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11491, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11489, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11519, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11369, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11549, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11633, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11579, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11677, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11681, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11617, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11719, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11731, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11796 : ∀ n : ℕ, 11796 ≤ n → n ≤ 12000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨11821, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11831, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11833, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11867, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11927, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11789, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11801, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11717, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11779, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11681, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11827, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11719, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11839, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11897, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11887, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11909, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11923, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11863, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11813, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11933, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a078496_R1_H2_R1_H1

open OMA.Sol_oeis_a078496_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c9796 : n ≤ 10295
  · exact C9796 n (by omega) c9796 x0
  by_cases c10296 : n ≤ 10795
  · exact C10296 n (by omega) c10296 x0
  by_cases c10796 : n ≤ 11295
  · exact C10796 n (by omega) c10796 x0
  by_cases c11296 : n ≤ 11795
  · exact C11296 n (by omega) c11296 x0
  exact C11796 n (by omega) h2 x0
