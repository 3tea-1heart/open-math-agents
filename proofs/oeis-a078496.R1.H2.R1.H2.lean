import OMAReductions.R_oeis_a078496_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a078496_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨12041, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12281, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12037, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12049, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12101, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12073, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12143, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12203, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12239, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12277, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12301, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12373, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12347, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12409, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11971, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11981, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11863, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12011, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11941, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12007, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12107, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11939, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12119, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12227, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12109, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12163, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12161, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12253, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12211, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12269, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12289, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12329, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12401, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12391, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12377, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12457, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12479, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12491, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ n : ℕ, 12501 ≤ n → n ≤ 13000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨12577, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12569, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12799, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12527, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12589, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12647, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12703, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12757, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12743, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12829, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12841, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12923, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12479, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12433, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12487, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12413, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12437, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12379, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12541, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12517, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12553, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12601, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12611, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12641, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12653, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12637, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12583, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12721, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12547, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12763, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12689, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12659, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12739, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12791, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12899, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12911, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12893, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12917, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12967, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12959, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨13043, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13171, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13451, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12911, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13003, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13001, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13147, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13217, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13151, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13291, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13297, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13337, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13381, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12959, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12973, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12919, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12953, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13037, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13033, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13009, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12979, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13103, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13109, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13159, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13121, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13187, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13093, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13183, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13267, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13259, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13177, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13241, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13249, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13229, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13457, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13441, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13421, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ n : ℕ, 13501 ≤ n → n ≤ 14000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨13567, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13597, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13487, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13619, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13627, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13669, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13697, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13751, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13729, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13799, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13841, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13859, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13901, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13399, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13469, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13477, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13537, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13463, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13513, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13577, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13649, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13681, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13613, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13693, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13691, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13687, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13721, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13763, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13757, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13711, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13789, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13759, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13873, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13879, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13829, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13903, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13913, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14500 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨14327, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13879, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14009, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13997, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14149, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14159, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14221, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14197, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14293, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14341, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14303, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14407, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13967, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13807, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13859, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14033, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13999, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13873, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14071, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13963, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14057, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14051, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14173, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14087, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14177, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14153, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14243, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14347, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14281, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14401, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14437, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14419, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14387, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ n : ℕ, 14501 ≤ n → n ≤ 15000 → n.Prime → 
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨14621, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14653, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14747, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14843, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14449, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14489, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14537, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14737, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14767, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14783, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14851, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14827, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14771, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14503, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14447, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14551, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14533, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14561, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14557, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14543, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14479, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14627, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14593, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14591, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14639, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14657, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14629, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14699, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14683, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14723, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14741, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14759, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14753, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14713, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14779, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14867, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14821, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14897, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14831, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a078496_R1_H2_R1_H2

open OMA.Sol_oeis_a078496_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c12001 : n ≤ 12500
  · exact C12001 n (by omega) c12001 x0
  by_cases c12501 : n ≤ 13000
  · exact C12501 n (by omega) c12501 x0
  by_cases c13001 : n ≤ 13500
  · exact C13001 n (by omega) c13001 x0
  by_cases c13501 : n ≤ 14000
  · exact C13501 n (by omega) c13501 x0
  by_cases c14001 : n ≤ 14500
  · exact C14001 n (by omega) c14001 x0
  exact C14501 n (by omega) h2 x0
