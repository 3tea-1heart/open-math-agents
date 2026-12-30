import OMAReductions.R_oeis_a187714_R1_H2_R1_H1_R1

-- Step oeis-a187714.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a187714.R1.H2.R1.H1.R1
-- Credit: @justinehler
-- H1 := ∀ m : ℕ, m ≤ 300 → m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

theorem OMA.solution : OMA.R_oeis_a187714_R1_H2_R1_H1_R1.H1 := by
  intro m _ _ _ _ h
  obtain ⟨q, hq, rfl⟩ : ∃ q, q ≤ 24 ∧ m = 12 * q + 3 := ⟨m / 12, by omega, by omega⟩
  interval_cases q <;> first | (refine (h.2 1 ?_).2 ?_ <;> norm_num; done) | (refine (h.2 2 ?_).2 ?_ <;> norm_num; done) | (refine (h.2 3 ?_).2 ?_ <;> norm_num; done) | (refine (h.2 4 ?_).2 ?_ <;> norm_num; done) | (refine (h.2 7 ?_).2 ?_ <;> norm_num; done)
