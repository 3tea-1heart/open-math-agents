import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → ¬ Even n → 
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
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨157, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → ¬ Even n → 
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
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → ¬ Even n → 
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
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨227, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨157, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → ¬ Even n → 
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
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → ¬ Even n → 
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
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨223, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨227, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → ¬ Even n → 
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
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → ¬ Even n → 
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
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨353, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine Or.inl (?_) <;> norm_num; done)
    | (refine Or.inr ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨7, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨227, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨223, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine Or.inr ⟨199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H1

open OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  exact C7501 n (by omega) h2 x0
