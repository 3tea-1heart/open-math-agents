import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H3

theorem ckm1 (ν0 ν1 : _) (h : ∀ n : ℕ, ν0 ≤ n → n ≤ ν1 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
    intro n h1 h2 x0
    interval_cases n <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨27, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨21, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨26, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨32, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨33, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨35, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨38, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨45, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨57, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨77, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨50, ?_, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨68, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)) :
    ∀ n : ℕ, ν0 ≤ n → n ≤ ν1 → Even n → 
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 0 in
section
def C16001 := ckm1 16001 16500
def C16501 := ckm1 16501 17000
def C17001 := ckm1 17001 17500
def C17501 := ckm1 17501 18000
def C18001 := ckm1 18001 18500
def C18501 := ckm1 18501 19000
def C19001 := ckm1 19001 19500
def C19501 := ckm1 19501 20000
def C20001 := ckm1 20001 20500
def C20501 := ckm1 20501 21000
def C21001 := ckm1 21001 21500
def C21501 := ckm1 21501 22000
end
end

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H3

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1.H3 := by
  intro n h1 h2 x0
  by_cases c16001 : n ≤ 16500
  · exact C16001 n (by omega) c16001 x0
  by_cases c16501 : n ≤ 17000
  · exact C16501 n (by omega) c16501 x0
  by_cases c17001 : n ≤ 17500
  · exact C17001 n (by omega) c17001 x0
  by_cases c17501 : n ≤ 18000
  · exact C17501 n (by omega) c17501 x0
  by_cases c18001 : n ≤ 18500
  · exact C18001 n (by omega) c18001 x0
  by_cases c18501 : n ≤ 19000
  · exact C18501 n (by omega) c18501 x0
  by_cases c19001 : n ≤ 19500
  · exact C19001 n (by omega) c19001 x0
  by_cases c19501 : n ≤ 20000
  · exact C19501 n (by omega) c19501 x0
  by_cases c20001 : n ≤ 20500
  · exact C20001 n (by omega) c20001 x0
  by_cases c20501 : n ≤ 21000
  · exact C20501 n (by omega) c20501 x0
  by_cases c21001 : n ≤ 21500
  · exact C21001 n (by omega) c21001 x0
  exact C21501 n (by omega) h2 x0
