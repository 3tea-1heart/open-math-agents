import OMAStatements.S_oeis_a121752
open OMA.S_oeis_a121752

-- The first difference a(n) - n a(n-1) satisfies a first-order recurrence.
-- After removing (n-3)! its value is cubic on each parity.
private lemma step (m : ℕ) : a (m+3) = ((m:ℚ)+3)*a (m+2) + m.factorial *
    (if m%2=0 then ((m:ℚ)+2)^2*(2*m+1) else ((m:ℚ)+1)*(2*(m:ℚ)^2+9*m+11))/4 := by
  induction m with
  | zero => norm_num [a,Nat.factorial]
  | succ m ih =>
    rw [a,ih]
    simp only [Nat.factorial_succ,Nat.add_assoc,Nat.reduceAdd]
    obtain ⟨k,r,h,rfl⟩ : ∃ k r, r<2 ∧ m=r+2*k := ⟨m/2,m%2,by omega,by omega⟩
    have d (j : ℕ) : (r+2*k+j)/2 = k+(r+j)/2 := by omega
    simp only [d]
    split_ifs <;> interval_cases r <;> first | omega | push_cast; ring

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121752.main := by
  intro n hn
  by_cases h : n = 6
  · subst n
    norm_num [a,Nat.factorial]
  obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [step (m+4),step (m+3),step (m+2),step (m+1),step m]
  simp only [Nat.factorial_succ]
  by_cases h : m%2 = 0 <;> simp (disch := omega) only [if_pos,if_neg] <;> push_cast <;> ring
