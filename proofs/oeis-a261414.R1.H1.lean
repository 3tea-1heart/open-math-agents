import OMAReductions.R_oeis_a261414_R1

open OMA.S_oeis_a261414

private lemma red_pow2 : ∀ k : ℕ, ReducesToOne (2 ^ k)
  | 0 => ReducesToOne.one
  | k + 1 => by
    refine ReducesToOne.half (2 ^ (k + 1)) ⟨2 ^ k, by rw [pow_succ']; ring⟩ ?_
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ']; omega
    rw [hdiv]
    exact red_pow2 k

private lemma red7 : ReducesToOne 7 := by
  have h128 : ReducesToOne 128 := by
    have := red_pow2 7
    norm_num at this
    exact this
  have h43 : ReducesToOne 43 := ReducesToOne.triple 43 h128
  have h86 : ReducesToOne 86 := ReducesToOne.half 86 ⟨43, rfl⟩ h43
  have h29 : ReducesToOne 29 := ReducesToOne.triple 29 h86
  have h10 : ReducesToOne 10 := ReducesToOne.triple 10 h29
  have h20 : ReducesToOne 20 := ReducesToOne.half 20 ⟨10, rfl⟩ h10
  exact ReducesToOne.triple 7 h20

theorem OMA.solution : OMA.R_oeis_a261414_R1.H1 := by
  refine ⟨red_pow2, fun n hn1 hn8 => ?_⟩
  have h3 : ReducesToOne 3 := by
    refine ReducesToOne.triple 3 ?_
    have := red_pow2 3
    norm_num at this
    exact this
  have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ReducesToOne.one
  · exact red_pow2 1
  · exact h3
  · exact red_pow2 2
  · exact ReducesToOne.triple 5 (ReducesToOne.half 14 ⟨7, rfl⟩ red7)
  · exact ReducesToOne.half 6 ⟨3, rfl⟩ h3
  · exact red7
  · exact red_pow2 3
