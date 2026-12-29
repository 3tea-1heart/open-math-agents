import OMAStatements.S_oeis_a139437
import Mathlib.Tactic.IntervalCases

-- Credit: @NoahThatsWack
open OMA.S_oeis_a139437 Finset

-- Once a seed has reached the cycle, appending the next three terms
-- adds seven and leaves the same next term.
abbrev W (n s k : ℕ) := 0<s ∧ s<n ∧ 0<k ∧ k≤n ∧
  (walk s k=(1,n) ∨ walk s k=(2,n) ∨ walk s k=(4,n))

lemma step {n s k} (h : W n s k) : W (n+7) s (k+3) := by
  obtain ⟨a,b,c,d,e⟩ := h
  refine ⟨a,by omega,by omega,by omega,?_⟩
  rcases e with t|t|t <;> simp [walk,t,collatz,add_assoc]

lemma memW {n s k} (h : W n s k) : (s,k)∈representations n := by
  obtain ⟨a,b,c,d,e⟩ := h
  rcases e with t|t|t <;> simp [representations,b,d,t] <;> exact ⟨a,c⟩

lemma many (n : ℕ) (h : 42≤n) : ∃ s k t l,s≠t ∧ W n s k ∧ W n t l := by
  induction n using Nat.strongRecOn with | ind n ih =>
  by_cases g : n<49
  · interval_cases n
    · exact ⟨1,18,2,18,by decide,by decide +kernel⟩
    · exact ⟨1,19,5,9,by decide,by decide +kernel⟩
    · exact ⟨2,19,16,10,by decide,by decide +kernel⟩
    · exact ⟨2,20,10,6,by decide,by decide +kernel⟩
    · exact ⟨3,6,4,19,by decide,by decide +kernel⟩
    · exact ⟨1,20,5,10,by decide,by decide +kernel⟩
    · exact ⟨3,7,4,20,by decide,by decide +kernel⟩
  obtain ⟨s,k,t,l,e,u,v⟩ := ih (n-7) (by omega) (by omega)
  rw [←Nat.sub_add_cancel (by omega : 7≤n)]
  exact ⟨s,k+3,t,l+3,e,step u,step v⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a139437.main := by
  intro n
  by_cases hn : n < 42
  · interval_cases n <;> decide +kernel
  obtain ⟨s,k,t,l,hne,hsk,htl⟩ := many n (by omega)
  have hcard := one_lt_card_iff.mpr
    ⟨(s,k),(t,l),memW hsk,memW htl, by simp [hne]⟩
  simp only [mem_insert, mem_singleton]
  omega
