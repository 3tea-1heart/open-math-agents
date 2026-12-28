import OMAReductions.R_oeis_a379442_R1_H2_R2

-- Step oeis-a379442.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a379442.R1.H2.R2
-- Credit: @survexman

theorem OMA.solution : OMA.R_oeis_a379442_R1_H2_R2.H2 := by
  intro a ha q n hq hq5 hn1 han
  have ⟨ha1, ha2, hr⟩ := ha
  have hq0 := hq.ne_zero
  have inj := @OMA.R_oeis_a379442_R1_H2_R2.injective a ha
  have uq : ∀ j, 1 ≤ j → a j = q → j = n := fun j hj h => inj hj hn1 (h.trans han.symm)
  have : n ≠ 1 := fun h => by subst h; omega
  have S : ∀ k x z y w, 3 ≤ k → a (k - 1) = 2 ^ x * q ^ (z + 1) → x + y < 2 → w < 2 → z < 2 →
      (∀ j, 1 ≤ j → j < k → a j ≠ 2 ^ y * 3 ^ w * q ^ (2 - z)) →
      a k ≤ 2 ^ y * 3 ^ w * q ^ (2 - z) := by
    intro k x z y w hk he _ _ _ hu
    refine (hr k hk).2 ⟨by positivity, hu, Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      ((dvd_pow_self q (by omega)).mul_left _) (he ▸ (dvd_pow_self q z.succ_ne_zero).mul_left _), ?_⟩
    intro p hp
    simp [he, hp.dvd_iff_one_le_factorization, Nat.factorization_mul, Nat.prime_two.factorization,
      Nat.prime_three.factorization, hq.factorization, hq0, Finsupp.single_apply]
    split_ifs <;> omega
  have M : ∀ k, 3 ≤ k → q ^ 2 ∣ a k → q ∣ a (k + 1) := by
    intro k hk h
    have := (hr (k + 1) (by omega)).1.2.2.2 q hq (Or.inl ((dvd_pow_self q two_ne_zero).trans h))
    rw [hq.pow_dvd_iff_le_factorization (hr k hk).1.1.ne'] at h
    simp at this
    exact Nat.dvd_of_factorization_pos (by omega)
  have K : ∀ i x, 3 ≤ i → i + 1 < n → x < 2 → a i = 2 ^ x * q ^ 2 → False := by
    intro i x hi hin hx h
    have h1 := S (i + 1) x 1 0 0 (by omega) h (by omega) (by omega) (by omega)
      (fun j hj _ e => by have := uq j hj (by simpa using e); omega)
    simp at h1
    have := Nat.le_of_dvd (hr (i + 1) (by omega)).1.1 (M i hi (by simp [h]))
    have := uq (i + 1) (by omega) (by omega)
    omega
  have h2 : q ^ 2 ∣ a (n + 1) := by
    obtain ⟨p1, -, c1, e1⟩ := (hr (n + 1) (by omega)).1
    simp only [Nat.add_sub_cancel, han] at c1 e1
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, not_not, hq.dvd_iff_one_le_factorization p1.ne'] at c1
    have := e1 q hq (Or.inl dvd_rfl)
    rw [hq.factorization_self] at this
    rw [hq.pow_dvd_iff_le_factorization p1.ne']
    omega
  obtain ⟨t, ht, hm, hm'⟩ : ∃ t < 2, a (n - 1) ≠ 2 ^ t * q ^ 2 ∧ (t = 1 → a (n - 1) = q ^ 2) := by
    by_cases h : a (n - 1) = q ^ 2
    · exact ⟨1, by omega, by simp [h, hq0], fun _ => h⟩
    · exact ⟨0, by omega, by simpa, by simp⟩
  have hA : a (n + 1) = 2 ^ t * q ^ 2 := by
    have h1 := S (n + 1) 0 0 t 0 (by omega) (by simp [han]) (by omega) (by omega) (by omega)
      (fun j hj hjn e => by
        simp at e
        have : q ^ 2 ≤ a j := e ▸ Nat.le_mul_of_pos_left _ (by positivity)
        have : q < q ^ 2 := by nlinarith
        by_cases hj3 : 3 ≤ j
        · by_cases e1 : j = n
          · subst e1; omega
          by_cases e2 : j = n - 1
          · exact hm (e2 ▸ e)
          exact K j t hj3 (by omega) ht e
        · interval_cases j <;> omega)
    simp at h1
    have : t = 1 → a (n + 1) ≠ q ^ 2 := fun e h => by
      have := inj (i := n + 1) (j := n - 1) (by omega) (by omega) (h.trans (hm' e).symm)
      omega
    obtain ⟨c, hc⟩ := h2
    have := (hr (n + 1) (by omega)).1.1
    have : c ≤ 2 ^ t := Nat.le_of_mul_le_mul_left (by rw [← hc, mul_comm]; exact h1) (pow_pos hq.pos 2)
    interval_cases t <;> interval_cases c <;> omega
  by_contra hu
  push Not at hu
  have h4 : a (n + 2) ≤ q * 3 := by
    have := S (n + 2) t 1 (1 - t) t (by omega) hA (by omega) ht (by omega) (fun j hj _ e => by
      have := hu j hj
      interval_cases t <;> simp at e <;> omega)
    interval_cases t <;> simp at this <;> omega
  obtain ⟨c, hc⟩ : q ∣ a (n + 2) := M (n + 1) (by omega) (by simp [hA])
  have := (hr (n + 2) (by omega)).1.1
  have : a (n + 2) ≠ q := fun h => by have := uq (n + 2) (by omega) h; omega
  have : c ≤ 3 := Nat.le_of_mul_le_mul_left (hc ▸ h4) hq.pos
  have := hu (n + 2) (by omega)
  interval_cases c <;> omega
