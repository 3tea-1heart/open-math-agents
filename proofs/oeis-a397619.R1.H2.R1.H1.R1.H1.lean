import OMAReductions.R_oeis_a397619_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A397619
-- Credit: @PythonProgrammer77
-- Uses cut_cycle by @i-qedaudit from the parent reduction.

private theorem cycles_252 (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 14) :
    ∃ (a : ℕ) (t : List ℕ), (a::t).Perm (List.range (2*n)) ∧
      ((a::t)++[a]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1)) := by
  interval_cases n
  · exact ⟨7, [4,1,0,5,2,9,6,3,8], by decide +kernel⟩
  · exact ⟨6, [9,0,3,2,11,8,1,4,7,10,5], by decide +kernel⟩
  · exact ⟨6, [9,12,3,0,11,2,13,8,1,4,7,10,5], by decide +kernel⟩
  · exact ⟨7, [10,1,4,13,2,5,6,15,0,9,12,3,14,11,8], by decide +kernel⟩
  · exact ⟨15, [6,9,12,3,0,5,2,11,4,1,10,7,8,13,16,17,14], by decide +kernel⟩
  · exact ⟨18, [9,12,3,6,15,0,5,10,7,16,17,14,1,2,13,4,19,8,11], by decide +kernel⟩
  · exact ⟨18, [21,20,15,6,9,12,3,0,5,10,7,16,17,14,1,2,13,4,19,8,11], by decide +kernel⟩
  · exact ⟨7, [10,17,16,23,18,21,8,13,14,15,6,3,12,9,0,11,2,1,20,5,22,19,4], by decide +kernel⟩
  · exact ⟨7, [10,17,6,15,24,23,16,13,4,25,22,19,20,5,12,3,0,1,2,9,14,11,18,21,8], by decide +kernel⟩
  · exact ⟨7, [10,1,22,25,4,19,8,13,2,11,18,21,20,15,14,17,0,27,6,3,26,9,12,5,24,23,16], by decide +kernel⟩

-- The assigned inequalities are incompatible. Include an interval on which
-- even the *specified* endpoint can be used, without needing an alternative.
private theorem endpoint_252 (n : ℕ) (hn : n ≤ 300)
    (hs : (5 ≤ n ∧ n ≤ 14) ∨ 5000 < 2*n+1) (v : ℕ) (hv : v < 2*n) :
    ∃ l : List ℕ, (l++[v]).Perm (List.range (2*n)) ∧
      (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1)) := by
  obtain ⟨a, t, hp, hc⟩ := cycles_252 n (by omega) (by omega)
  obtain ⟨l, hl, hc'⟩ := OMA.R_oeis_a397619_R1_H2_R1.cut_cycle hc
    (hp.mem_iff.mpr (List.mem_range.mpr hv))
  exact ⟨l, hl.trans hp, hc'⟩

theorem OMA.solution : OMA.R_oeis_a397619_R1_H2_R1_H1_R1.H1 := by
  intro n hn h a b ha _ _
  obtain ⟨l, hp, hc⟩ := endpoint_252 n hn (.inr h) (2*a+1) (by omega)
  exact ⟨2*a+1, l, .inl rfl, hp, hc⟩
