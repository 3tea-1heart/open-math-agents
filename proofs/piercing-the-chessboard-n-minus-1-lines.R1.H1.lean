import OMAReductions.R_piercing_the_chessboard_n_minus_1_lines_R1

-- Step piercing-the-chessboard-n-minus-1-lines.R1.H1: hypothesis H1 of reduction piercing-the-chessboard-n-minus-1-lines.R1
-- Credit: @Nyovelt

theorem OMA.solution : OMA.R_piercing_the_chessboard_n_minus_1_lines_R1.H1 := by
  intro n hn
  refine ⟨insert {(1, n - 1), (1, n), (n, 1), (n, 2)} ((Finset.range (n - 2)).image fun k =>
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p =>
      3 * k + p.2 + 4 ≤ 2 * p.1 + n ∧ 2 * p.1 + n ≤ 3 * k + p.2 + 6), ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans <| (Nat.succ_le_succ Finset.card_image_le).trans ?_
    simp
    omega
  · rintro ⟨i, j⟩ hp
    simp at hp ⊢
    exact or_iff_not_imp_left.mpr fun h => ⟨(2 * i + n - (j + 4)) / 3, by omega⟩
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · have hA : |(n : ℤ) - 2| = n - 2 := abs_of_nonneg (by omega)
      have hB : |(n : ℤ) - 1| = n - 1 := abs_of_nonneg (by omega)
      refine ⟨?_, n - 2, n - 1, by omega, by omega, ?_⟩
      · simp [Finset.insert_subset_iff]
        omega
      · simp [Nat.cast_sub (show 1 ≤ n by omega), hA, hB]
        and_intros <;> nlinarith
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS
      refine ⟨Finset.filter_subset _ _, 2, -1, by norm_num, by norm_num; omega, fun p hp q hq => ?_⟩
      simp at hp hq ⊢
      omega
