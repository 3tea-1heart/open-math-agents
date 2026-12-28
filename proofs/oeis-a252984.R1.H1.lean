import OMAReductions.R_oeis_a252984_R1

-- Credit: @qwe75983
-- Source: https://oeis.org/A252984 (Derek Orr)
-- Shorter proof by @Rahpaka, retaining the witness 3S from #328699.
-- Every earlier value is still present when the next value is chosen.

open OMA.S_oeis_a252984

theorem OMA.solution : OMA.R_oeis_a252984_R1.H1 := by
  have len (n) : (tab n).length = n + 1 := by
    induction n <;> simp_all [tab]
  have mem (i n) (h : i ≤ n) : a i ∈ tab n := by
    induction h with
    | refl =>
      unfold a
      rw [List.getD_eq_getElem _ _ (by simp [len])]
      exact List.getElem_mem _
    | step _ ih => rw [tab]; exact List.mem_append_left _ ih
  have sep {i j} (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ n =>
      have four : 4 ∈ tab n := mem 0 n (Nat.zero_le _)
      have hs := List.le_sum_of_mem four
      have ok : {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ (tab n).sum + m ∣ (tab n).prod * m}.Nonempty := by
        refine ⟨3 * (tab n).sum, by omega, fun hm => ?_, ?_⟩
        · have := List.le_sum_of_mem hm
          omega
        · obtain ⟨u, hu⟩ := List.dvd_prod four
          exact ⟨3 * u, by rw [hu]; ring⟩
      intro e
      have hv : a (n+1) ∈ tab n := e ▸ mem i n (Nat.le_of_lt_succ h)
      rw [a, tab, List.getD_append_right _ _ _ _ (by simp [len]), len, Nat.sub_self] at hv
      exact (Nat.sInf_mem ok).2.1 hv
  intro i j h
  exact le_antisymm (le_of_not_gt fun h' => sep h' h.symm) (le_of_not_gt fun h' => sep h' h)
