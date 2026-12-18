import OMAReductions.R_oeis_a078496_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a078496_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨15193, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15241, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15307, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15053, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15061, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15083, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15101, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15137, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15149, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15173, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15299, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15427, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14887, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14957, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14923, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14969, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15031, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14947, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15017, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14983, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15091, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15187, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15139, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15077, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15227, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15161, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15271, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15269, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15313, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15349, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15319, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15287, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15331, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15359, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15383, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15361, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15413, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15391, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15461, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15377, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15467, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ n : ℕ, 15501 ≤ n → n ≤ 16000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨15619, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15901, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15439, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15473, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15559, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15527, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15667, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15737, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15749, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15791, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15817, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15803, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15511, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15497, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15413, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15583, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15427, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15551, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15643, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15607, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15581, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15629, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15671, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15727, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15683, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15661, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15761, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15773, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15797, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15733, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15787, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15877, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15889, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15907, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15887, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15881, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15913, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15919, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16001 : ∀ n : ℕ, 16001 ≤ n → n ≤ 16500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨16067, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16033, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16217, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16091, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16073, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16189, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16087, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16381, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16421, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16433, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15809, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15923, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15877, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15973, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15803, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16057, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16061, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15907, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16007, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16063, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15959, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16111, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16139, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16231, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16187, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16183, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16253, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16249, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16267, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16301, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16273, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16369, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16361, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16319, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16417, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16339, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16481, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16501 : ∀ n : ℕ, 16501 ≤ n → n ≤ 17000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨16879, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16573, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16477, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16451, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16487, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16607, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16619, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16657, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16651, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16763, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16787, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16759, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16519, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16561, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16453, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16553, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16603, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16649, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16319, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16699, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16703, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16691, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16811, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16831, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16829, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16661, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16871, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16843, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16883, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16931, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16937, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16921, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16981, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17001 : ∀ n : ℕ, 17001 ≤ n → n ≤ 17500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨17027, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17077, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17443, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16943, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17029, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17041, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17137, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17231, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17257, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17291, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17377, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17351, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17419, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16993, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17021, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17011, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17047, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16871, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16829, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17107, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17159, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17167, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17183, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16979, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17209, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17293, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17321, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17189, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17299, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17341, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17207, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17383, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17389, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17431, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17333, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17471, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17477, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17501 : ∀ n : ℕ, 17501 ≤ n → n ≤ 18000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨17539, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17657, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17929, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17489, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17659, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17669, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17783, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17749, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17837, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17921, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17467, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17291, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17509, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17443, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17519, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17387, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17597, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17477, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17581, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17579, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17623, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17599, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17713, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17737, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17683, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17729, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17791, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17827, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17839, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17851, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17471, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17747, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17863, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17903, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17881, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17911, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a078496_R1_H2_R1_H3

open OMA.Sol_oeis_a078496_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c15001 : n ≤ 15500
  · exact C15001 n (by omega) c15001 x0
  by_cases c15501 : n ≤ 16000
  · exact C15501 n (by omega) c15501 x0
  by_cases c16001 : n ≤ 16500
  · exact C16001 n (by omega) c16001 x0
  by_cases c16501 : n ≤ 17000
  · exact C16501 n (by omega) c16501 x0
  by_cases c17001 : n ≤ 17500
  · exact C17001 n (by omega) c17001 x0
  exact C17501 n (by omega) h2 x0
