import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨599, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨157, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11001 : ∀ n : ℕ, 11001 ≤ n → n ≤ 11500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11501 : ∀ n : ℕ, 11501 ≤ n → n ≤ 12000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H2

open OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501 x0
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001 x0
  by_cases c10501 : n ≤ 11000
  · exact C10501 n (by omega) c10501 x0
  by_cases c11001 : n ≤ 11500
  · exact C11001 n (by omega) c11001 x0
  exact C11501 n (by omega) h2 x0
