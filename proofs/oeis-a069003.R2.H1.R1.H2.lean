import OMAReductions.R_oeis_a069003_R2_H1_R1

namespace OMA.Sol_oeis_a069003_R2_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1001 : ∀ n : ℕ, 1001 ≤ n → n ≤ 1300 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  intro n h1 h2
  interval_cases n <;> first
    | (refine ⟨5, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨1, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_⟩ <;> norm_num; done)
    | (refine ⟨9, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨15, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨21, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_⟩ <;> norm_num; done)
    | (refine ⟨27, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, ?_⟩ <;> norm_num; done)
    | (refine ⟨46, ?_⟩ <;> norm_num; done)
    | (refine ⟨100, ?_⟩ <;> norm_num; done)
    | (refine ⟨35, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_⟩ <;> norm_num; done)
    | (refine ⟨55, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a069003_R2_H1_R1_H2

open OMA.Sol_oeis_a069003_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a069003_R2_H1_R1.H2 := by
  intro n h1 h2
  exact C1001 n (by omega) h2
