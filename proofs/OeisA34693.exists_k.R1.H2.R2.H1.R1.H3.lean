import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3

theorem ckm1 (ν0 ν1 : _) (h : ∀ m : ℕ, ν0 ≤ m → m ≤ ν1 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
    intro m h1 h2 x0
    interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨21, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨25, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨22, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨30, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨32, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)) :
    ∀ m : ℕ, ν0 ≤ m → m ≤ ν1 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 0 in
section
def C6001 := ckm1 6001 6500
def C6501 := ckm1 6501 7000
def C7001 := ckm1 7001 7500
def C7501 := ckm1 7501 8000
end
end

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H3 := by
  intro m h1 h2 x0
  by_cases c6001 : m ≤ 6500
  · exact C6001 m (by omega) c6001 x0
  by_cases c6501 : m ≤ 7000
  · exact C6501 m (by omega) c6501 x0
  by_cases c7001 : m ≤ 7500
  · exact C7001 m (by omega) c7001 x0
  exact C7501 m (by omega) h2 x0
