import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1

namespace OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H2

theorem ckm1 (ν0 ν1 : _) (h : ∀ n : ℕ, ν0 ≤ n → n ≤ ν1 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
    intro n h1 h2
    interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨109, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨113, ?_, ?_⟩ <;> norm_num; done)) :
    ∀ n : ℕ, ν0 ≤ n → n ≤ ν1 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 0 in
section
def C6001 := ckm1 6001 6500
def C6501 := ckm1 6501 7000
def C7001 := ckm1 7001 7500
def C7501 := ckm1 7501 8000
def C8001 := ckm1 8001 8500
def C8501 := ckm1 8501 9000
end
end

end OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H2

open OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1.H2 := by
  intro n h1 h2
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001
  exact C8501 n (by omega) h2
