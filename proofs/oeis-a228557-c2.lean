import OMAStatements.S_oeis_a228557_c2

open OMA.S_oeis_a228557_c2

namespace OMA_Helpers

lemma pair_dvd {a : ℕ} (h : (a + 1).Prime) (h' : (a + 1 + 22).Prime) :
    3 ∣ a := by
  have hne : a ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime (2 + 1 + 22)) h'
  have h₁ : ¬ 3 ∣ a + 1 := by
    intro hd
    have := (Nat.dvd_prime h).mp hd
    omega
  have h₂ : ¬ 3 ∣ a + 1 + 22 := by
    intro hd
    have := (Nat.dvd_prime h').mp hd
    omega
  omega

lemma sum_indices (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (∑ i : Fin m, ((σ i).val + i.val + 1)) = m * m := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ Fin.val]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hs : (∑ i : Fin m, i.val) * 2 = m * (m - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one] at hs
    nlinarith

lemma singular (m : ℕ) (hm : ¬ 3 ∣ m) : D 22 m = 0 := by
  unfold D
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices hz : ∏ i : Fin m, M 22 m (σ i) i = 0 by rw [hz, smul_zero]
  by_contra hn
  apply hm
  have hd : 3 ∣ m * m := by
    rw [← sum_indices m σ]
    apply Finset.dvd_sum
    intro i hi
    have hne : M 22 m (σ i) i ≠ 0 := by
      intro he
      exact hn (Finset.prod_eq_zero hi he)
    unfold M at hne
    split at hne
    next h =>
      rw [show (σ i).val + 1 + (i.val + 1) = (σ i).val + i.val + 1 + 1 by omega] at h
      exact pair_dvd h.1 h.2
    next => contradiction
  exact ((Nat.prime_three.dvd_mul).mp hd).elim id id

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228557_c2.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 22 (by decide) (by decide)
  exact hN (3 * N + 1) (by omega) (OMA_Helpers.singular _ (by omega))
