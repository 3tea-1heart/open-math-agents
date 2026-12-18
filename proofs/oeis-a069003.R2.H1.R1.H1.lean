import OMAReductions.R_oeis_a069003_R2_H1_R1

namespace OMA.Sol_oeis_a069003_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C701 : ∀ n : ℕ, 701 ≤ n → n ≤ 1000 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  intro n h1 h2
  interval_cases n <;> first
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨1, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨15, ?_⟩ <;> norm_num; done)
    | (refine ⟨9, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_⟩ <;> norm_num; done)
    | (refine ⟨44, ?_⟩ <;> norm_num; done)
    | (refine ⟨21, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_⟩ <;> norm_num; done)
    | (refine ⟨38, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_⟩ <;> norm_num; done)
    | (refine ⟨27, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a069003_R2_H1_R1_H1

open OMA.Sol_oeis_a069003_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a069003_R2_H1_R1.H1 := by
  intro n h1 h2
  exact C701 n (by omega) h2
