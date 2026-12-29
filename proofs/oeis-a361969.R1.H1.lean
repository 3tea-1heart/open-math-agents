import OMAReductions.R_oeis_a361969_R1

private lemma totient_two_mul_odd {m : ℕ} (hodd : Odd m) :
    Nat.totient (2 * m) = Nat.totient m := by
  have hnot2 : ¬ 2 ∣ m := by
    rcases hodd with ⟨t, rfl⟩; omega
  have hcop : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : (2 : ℕ).Prime)).mpr hnot2
  rw [Nat.totient_mul hcop]
  have ht2 : Nat.totient 2 = 1 := by decide
  rw [ht2, one_mul]

theorem OMA.solution : OMA.R_oeis_a361969_R1.H1 := by
  intro k x hx1 hnot4 htot
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | hodd
  · rw [show m + m = 2 * m by ring] at hnot4 htot hx1 ⊢
    have hm1 : 1 ≤ m := by omega
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ho
      · exfalso; exact hnot4 ⟨t, by ring⟩
      · exact ho
    refine ⟨m, hm1, by omega, ?_⟩
    rw [← totient_two_mul_odd hm_odd]
    exact htot
  · refine ⟨2 * x, by omega, by omega, ?_⟩
    rw [totient_two_mul_odd hodd]
    exact htot
