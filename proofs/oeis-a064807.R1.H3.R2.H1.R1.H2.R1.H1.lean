import OMAReductions.R_oeis_a064807_R1_H3_R2_H1_R1_H2_R1

-- Step oeis-a064807.R1.H3.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064807.R1.H3.R2.H1.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n j : ℕ, 300 < n → n ≤ 600 → 0 < n → 0 < j → sigma 1 n = n * (9 * j) →     (n % 9 = 5 → 5 ∣ n) ∧ (n % 9 = 7 → 7 ∣ n)

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro n j hlo hhi _ hj hsig
  exfalso
  have h1 : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
    simp [ArithmeticFunction.sigma_apply]
  have hsplit : ∑ d ∈ n.divisors, d =
      ∑ d ∈ n.divisors.filter (· ≤ 24), d + ∑ d ∈ n.divisors.filter (¬ · ≤ 24), d := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hpart1 : ∑ d ∈ n.divisors.filter (· ≤ 24), d ≤ ∑ d ∈ Finset.Icc 1 24, d := by
    apply Finset.sum_le_sum_of_subset
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega), hd.2⟩
  have hpart2 : ∑ d ∈ n.divisors.filter (¬ · ≤ 24), d ≤ ∑ q ∈ Finset.Icc 1 24, (600 / q) := by
    have hinj : Set.InjOn (fun d => n / d) (n.divisors.filter (¬ · ≤ 24) : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1d : d1 * (n / d1) = n := Nat.mul_div_cancel' hd1.1.1
      have h2d : d2 * (n / d2) = n := Nat.mul_div_cancel' hd2.1.1
      have hqpos : 0 < n / d2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd2.1.1) (by omega)
      dsimp only at heq
      rw [heq] at h1d
      exact Nat.eq_of_mul_eq_mul_right hqpos (h1d.trans h2d.symm)
    have hmap : ∑ d ∈ n.divisors.filter (¬ · ≤ 24), d =
        ∑ q ∈ (n.divisors.filter (¬ · ≤ 24)).image (fun d => n / d), (n / q) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact (Nat.div_div_self hd.1.1 (by omega)).symm
    rw [hmap]
    calc ∑ q ∈ (n.divisors.filter (¬ · ≤ 24)).image (fun d => n / d), (n / q)
        ≤ ∑ q ∈ (n.divisors.filter (¬ · ≤ 24)).image (fun d => n / d), (600 / q) :=
          Finset.sum_le_sum fun q _ => Nat.div_le_div_right hhi
      _ ≤ ∑ q ∈ Finset.Icc 1 24, (600 / q) := by
          apply Finset.sum_le_sum_of_subset
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Finset.mem_Icc]
          refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.1.1) (by omega), ?_⟩
          exact Nat.div_le_of_le_mul (by nlinarith [hd.2])
  have hb1 : ∑ d ∈ Finset.Icc 1 24, d = 300 := by decide
  have hb2 : ∑ q ∈ Finset.Icc 1 24, (600 / q) ≤ 2400 := by decide
  have hge : 2709 ≤ n * (9 * j) := by nlinarith
  omega

