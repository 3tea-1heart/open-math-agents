import OMAReductions.R_oeis_a215174_R2_H4_R1

-- Source: https://oeis.org/A215174
-- Credit: @PythonProgrammer77

-- Every distinct prime factor except possibly 2 contributes a factor of at least 5.
private theorem support_bound (m : ℕ) (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) :
    5 ^ (m.primeFactors.card - 1) ≤ m := by
  let s := m.primeFactors.erase 2
  have hmin : ∀ p ∈ s, 5 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hmod := (h p hmem).resolve_left hne
    have hlo := (Nat.prime_of_mem_primeFactors hmem).two_le
    omega
  have hd : (∏ p ∈ s, p) ∣ m :=
    dvd_trans (Finset.prod_dvd_prod_of_subset s m.primeFactors (fun p => p)
      (Finset.erase_subset 2 _)) (Nat.prod_primeFactors_dvd m)
  calc
    _ ≤ 5 ^ s.card := Nat.pow_le_pow_right (by decide) Finset.pred_card_le_card_erase
    _ ≤ ∏ p ∈ s, p := Finset.pow_card_le_prod s (fun p => p) 5 hmin
    _ ≤ m := Nat.le_of_dvd hm hd

private theorem many_factors (m : ℕ) (hc : 9 ≤ m.primeFactors.card)
    (h : ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) : 390625 ≤ m := by
  have hm : 0 < m := by
    by_contra! he
    simp [show m = 0 by omega] at hc
  exact le_trans (show 5^8 ≤ 5^(m.primeFactors.card - 1) from
    Nat.pow_le_pow_right (by decide) (by omega)) (support_bound m hm h)

theorem OMA.solution : OMA.R_oeis_a215174_R2_H4_R1.H1 := by
  intro m hle hc _ h
  have := many_factors m hc h
  omega
