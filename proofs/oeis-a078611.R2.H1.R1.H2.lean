import OMAReductions.R_oeis_a078611_R2_H1_R1

namespace OMA.Sol_oeis_a078611_R2_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | (absurd x0; decide)
    | (absurd x1; norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | (absurd x0; decide)
    | (absurd x1; norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | (absurd x0; decide)
    | (absurd x1; norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨204, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨192, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | (absurd x0; decide)
    | (absurd x1; norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨168, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ p : ℕ, 5001 ≤ p → p ≤ 5500 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | (absurd x0; decide)
    | (absurd x1; norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨144, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨198, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨162, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ p : ℕ, 5501 ≤ p → p ≤ 6000 → p % 4 = 1 → p.Prime → 3 < p → 
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | (absurd x0; decide)
    | (absurd x1; norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a078611_R2_H1_R1_H2

open OMA.Sol_oeis_a078611_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H2 := by
  intro p h1 h2 x0 x1 x2
  by_cases c3001 : p ≤ 3500
  · exact C3001 p (by omega) c3001 x0 x1 x2
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0 x1 x2
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0 x1 x2
  by_cases c4501 : p ≤ 5000
  · exact C4501 p (by omega) c4501 x0 x1 x2
  by_cases c5001 : p ≤ 5500
  · exact C5001 p (by omega) c5001 x0 x1 x2
  exact C5501 p (by omega) h2 x0 x1 x2
