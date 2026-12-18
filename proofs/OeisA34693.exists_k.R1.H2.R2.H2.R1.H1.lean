import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C501 : ∀ n : ℕ, 501 ≤ n → n ≤ 1000 → ∃ k < 4 * n, (4 * n * k + 1).Prime := by
  intro n h1 h2
  interval_cases n <;> first
    | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1001 : ∀ n : ℕ, 1001 ≤ n → n ≤ 1500 → ∃ k < 4 * n, (4 * n * k + 1).Prime := by
  intro n h1 h2
  interval_cases n <;> first
    | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨21, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H2_R1_H1

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1.H1 := by
  intro n h1 h2
  by_cases c501 : n ≤ 1000
  · exact C501 n (by omega) c501
  exact C1001 n (by omega) h2
