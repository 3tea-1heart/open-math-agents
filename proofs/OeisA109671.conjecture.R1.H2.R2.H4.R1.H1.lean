import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2_H4_R1

-- Step OeisA109671.conjecture.R1.H2.R2.H4.R1.H1: hypothesis H1 of reduction OeisA109671.conjecture.R1.H2.R2.H4.R1
-- Credit: @benfavre

open OeisA109671

private lemma a_one : a 1 = 1 := by
  rw [a.eq_def]; decide

private lemma a_dbl (n : ℕ) : a (2 * n) = a n := by
  by_cases h : n = 0
  · rw [h]
  · rw [a.eq_def (2 * n), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 2 * n / 2 = n by omega]

private lemma a_odd (n : ℕ) (h : 0 < n) :
    a (2 * n + 1) = if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [a.eq_def (2 * n + 1), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

private lemma a_two : a 2 = 1 := by
  simpa using a_dbl 1 |>.trans a_one

private lemma a_three : a 3 = 2 := by
  have h := a_odd 1 (by omega)
  simp [a_one] at h
  exact h

private lemma a_four : a 4 = 1 := by
  simpa using a_dbl 2 |>.trans a_two

private lemma a_five : a 5 = 1 := by
  have h := a_odd 2 (by omega)
  simp [a_three, a_two] at h
  exact h

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R2_H4_R1.H1 := by
  intro B k
  induction k generalizing B with
  | zero =>
    constructor
    · intro h
      refine ⟨B, by simp, ?_, ?_⟩
      · simpa [a_two] using h 2 (by omega) (by omega)
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [a_one] using h 1 (by omega) (by omega)
    · rintro ⟨b, rfl, hb2, hbi⟩ j hj1 hj2
      have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · simpa [a_one] using hbi 0 le_rfl
      · simpa [a_two] using hb2
  | succ k ih =>
    constructor
    · intro h
      have h2B : 2 ∣ B := by
        by_contra hnot
        have hm : B = 2 * (B / 2) + 1 := by omega
        set m := B / 2
        have h1 : a (B + 1) = 3 := by simpa [a_one] using h 1 (by omega) (by have := Nat.one_le_two_pow (n := k + 1); omega)
        have h2 : a (B + 2) = 3 := by simpa [a_two] using h 2 (by omega) (by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega)
        have h3 : a (B + 3) = 6 := by simpa [a_three] using h 3 (by omega) (by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega)
        have h4 : a (B + 4) = 3 := by simpa [a_four] using h 4 (by omega) (by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega)
        have hm2 : a (m + 2) = 6 := by
          have : B + 3 = 2 * (m + 2) := by omega
          rw [this, a_dbl] at h3
          exact h3
        have hstep := a_odd (m + 2) (by omega)
        have heq1 : 2 * (m + 2) + 1 = B + 4 := by omega
        have heq2 : 2 * (m + 2) - 1 = B + 2 := by omega
        rw [heq1, heq2, h2, hm2, h4] at hstep
        simp at hstep
      obtain ⟨B', rfl⟩ := h2B
      have h' : ∀ j, 0 < j → j < 3 * 2 ^ k → a (B' + j) = 3 * a j := by
        intro j hj1 hj2
        have h2j := h (2 * j) (by omega) (by rw [pow_succ]; omega)
        rw [show 2 * B' + 2 * j = 2 * (B' + j) by omega, a_dbl, a_dbl] at h2j
        exact h2j
      obtain ⟨b, rfl, hb2, hbi⟩ := (ih B').mp h'
      refine ⟨b, by rw [pow_succ]; ring, hb2, ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact hbi i (by omega)
      · have h1 := h 1 (by omega) (by have := Nat.one_le_two_pow (n := k + 1); omega)
        rw [a_one, mul_one, show 2 * (b * 2 ^ k) + 1 = b * 2 ^ (k + 1) + 1 by rw [pow_succ]; ring] at h1
        exact h1
    · rintro ⟨b, rfl, hb2, hbi⟩
      have hB' : ∀ r, 0 < r → r < 3 * 2 ^ k → a (b * 2 ^ k + r) = 3 * a r :=
        (ih (b * 2 ^ k)).mpr ⟨b, rfl, hb2, fun i hi => hbi i (by omega)⟩
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        intro hj1 hj2
        by_cases heven : j % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r := ⟨j / 2, by omega⟩
          have hr1 : 0 < r := by omega
          have hr2 : r < 3 * 2 ^ k := by rw [pow_succ] at hj2; omega
          rw [show b * 2 ^ (k + 1) + 2 * r = 2 * (b * 2 ^ k + r) by rw [pow_succ]; ring,
            a_dbl, a_dbl]
          exact hB' r hr1 hr2
        · by_cases hj_one : j = 1
          · subst hj_one
            rw [a_one, mul_one]
            exact hbi (k + 1) le_rfl
          · obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
            have hr1 : 0 < r := by omega
            have hr2 : r < 3 * 2 ^ k := by rw [pow_succ] at hj2; omega
            have hprev := ihj (2 * r - 1) (by omega) (by omega) (by omega)
            have hmid := hB' r hr1 hr2
            have heq1 : b * 2 ^ (k + 1) + (2 * r + 1) = 2 * (b * 2 ^ k + r) + 1 := by
              rw [pow_succ]; ring
            have heq2 : 2 * (b * 2 ^ k + r) - 1 = b * 2 ^ (k + 1) + (2 * r - 1) := by
              have hpow : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by rw [pow_succ]; ring
              omega
            rw [heq1, a_odd (b * 2 ^ k + r) (by omega), heq2, hprev, hmid, a_odd r hr1]
            split_ifs <;> omega
