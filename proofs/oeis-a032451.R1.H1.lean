import OMAReductions.R_oeis_a032451_R1

open OMA.S_oeis_a032451

private lemma s0_eq : s 0 = 0 := by decide
private lemma s1_eq : s 1 = 0 := by decide

private lemma s_prime_eq_one {p : ℕ} (hp : p.Prime) : s p = 1 := by
  unfold s
  rw [hp.divisors, Finset.sum_pair (ne_of_lt hp.one_lt)]
  simp only [id_eq]
  omega

theorem OMA.solution : OMA.R_oeis_a032451_R1.H1 := by
  refine ⟨fun p hp => ?_, fun n hsn => ⟨0, 1, by omega, ?_⟩, fun n hn6 => ?_⟩
  · have hsp : s p = 1 := s_prime_eq_one hp
    refine ⟨hsp, 2, 3, by omega, ?_⟩
    simp [Function.iterate_succ_apply, hsp, s1_eq, s0_eq]
  · simp [hsn]
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by omega, by decide⟩
    · exact ⟨1, 2, by omega, by decide⟩
    · exact ⟨2, 3, by omega, by decide⟩
    · exact ⟨2, 3, by omega, by decide⟩
    · exact ⟨3, 4, by omega, by decide⟩
    · exact ⟨2, 3, by omega, by decide⟩
    · exact ⟨0, 1, by omega, by decide⟩
