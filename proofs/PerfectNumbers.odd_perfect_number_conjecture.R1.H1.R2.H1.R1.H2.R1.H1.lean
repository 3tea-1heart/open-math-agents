import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1

/-!
For `t ≤ 300`: if `61 ∤ t` then `σ(61 t) = 62 σ(t)`, and `62 σ(t) = 78 t` forces `31 ∣ t`;
the few remaining odd candidates (and `t = 61`) are checked directly.
-/

open ArithmeticFunction

set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro t ht hodd h3 h13 heq
  have ho : t % 2 = 1 := Nat.odd_iff.mp hodd
  by_cases h61 : 61 ∣ t
  · obtain ⟨k, rfl⟩ := h61
    have hk : k ≤ 4 := by omega
    interval_cases k
    · omega
    · rw [sigma_apply] at heq
      revert heq
      decide
    · omega
    · exact h3 ⟨61, by omega⟩
    · omega
  · have hc : Nat.Coprime 61 t := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h61
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at heq
    have h61s : sigma 1 61 = 62 := by
      rw [sigma_apply]
      decide
    rw [h61s] at heq
    have h31 : t % 31 = 0 := by omega
    obtain ⟨k, rfl⟩ : 31 ∣ t := Nat.dvd_of_mod_eq_zero h31
    have hk : k ≤ 9 := by omega
    interval_cases k <;> (try omega) <;> (rw [sigma_apply] at heq; revert heq; decide)
