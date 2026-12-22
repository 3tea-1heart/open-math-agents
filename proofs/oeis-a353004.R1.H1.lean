import OMAReductions.R_oeis_a353004_R1

private lemma prime_run_le28 {k : ℕ} (hk : k < 29) : (2 * k ^ 2 + 29).Prime := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma not_prime_mul_prime_of_prime {n p q : ℕ}
    (hn : n.Prime) (hp : p.Prime) (hq : q.Prime) (heq : n = p * q) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hdvd : p ∣ n := ⟨q, heq⟩
  have hpeq : p = n := ((hn.dvd_iff_eq (by omega : p ≠ 1)).mp hdvd).symm
  subst hpeq
  nlinarith

theorem OMA.solution : OMA.R_oeis_a353004_R1.H1 := by
  refine ⟨fun k ⟨p, q, hp, hq, heq⟩ => ?_, ⟨29, 59, by norm_num, by norm_num, by norm_num⟩,
    fun hunb => ?_⟩
  · by_contra hlt
    exact not_prime_mul_prime_of_prime (prime_run_le28 (by omega)) hp hq heq
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨k, hgt, hsp⟩ := hunb (max N 29) (le_max_right N 29)
    exact ⟨k, hsp, by omega⟩
