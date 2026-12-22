import OMAReductions.R_mo_255524_R1

open ArithmeticFunction

private lemma not_sq_of_between {k a : ℕ} (hlo : a ^ 2 < k) (hhi : k < (a + 1) ^ 2) :
    ∀ m : ℕ, k ≠ m ^ 2 := by
  intro m hm
  by_cases hle : m ≤ a
  · have : m ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have hge : a + 1 ≤ m := by omega
    have : (a + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hge 2
    omega

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  ring

private lemma sigma_vals :
    sigma 1 0 = 0 ∧ sigma 1 1 = 1 ∧ sigma 1 5 = 6 ∧
      sigma 1 23 = 24 ∧ sigma 1 119 = 144 ∧ sigma 1 719 = 720 := by
  have hs0 : sigma 1 0 = 0 := by simp
  have hs1 : sigma 1 1 = 1 := by simp
  have hs5 : sigma 1 5 = 6 := by simpa using sigma_one_prime (by norm_num : (5 : ℕ).Prime)
  have hs23 : sigma 1 23 = 24 := by simpa using sigma_one_prime (by norm_num : (23 : ℕ).Prime)
  have hs719 : sigma 1 719 = 720 := by simpa using sigma_one_prime (by norm_num : (719 : ℕ).Prime)
  have hs7 : sigma 1 7 = 8 := by simpa using sigma_one_prime (by norm_num : (7 : ℕ).Prime)
  have hs17 : sigma 1 17 = 18 := by simpa using sigma_one_prime (by norm_num : (17 : ℕ).Prime)
  have hs119 : sigma 1 119 = 144 := by
    have hmul : sigma 1 (7 * 17) = sigma 1 7 * sigma 1 17 :=
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime 7 17)
    norm_num [hs7, hs17] at hmul ⊢
    exact hmul
  exact ⟨hs0, hs1, hs5, hs23, hs119, hs719⟩

theorem OMA.solution : OMA.R_mo_255524_R1.H1 := by
  obtain ⟨hs0, hs1, hs5, hs23, hs119, hs719⟩ := sigma_vals
  intro m n hm hn1 hn6 hne5 hne2 heq
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · change sigma 1 0 = m ^ 2 at heq
    rw [hs0] at heq
    nlinarith
  · change sigma 1 1 = m ^ 2 at heq
    rw [hs1] at heq
    have hm1 : m = 1 := by nlinarith
    exact hne2 (Prod.ext hm1 rfl)
  · change sigma 1 5 = m ^ 2 at heq
    rw [hs5] at heq
    exact not_sq_of_between (a := 2) (by norm_num) (by norm_num) m heq
  · change sigma 1 23 = m ^ 2 at heq
    rw [hs23] at heq
    exact not_sq_of_between (a := 4) (by norm_num) (by norm_num) m heq
  · change sigma 1 119 = m ^ 2 at heq
    rw [hs119] at heq
    have hm12 : m = 12 := by nlinarith
    exact hne5 (Prod.ext hm12 rfl)
  · change sigma 1 719 = m ^ 2 at heq
    rw [hs719] at heq
    exact not_sq_of_between (a := 26) (by norm_num) (by norm_num) m heq
