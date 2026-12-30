import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro D hlo hhi hodd h3 h4
  exfalso
  have hne1 : D ≠ 1 := by omega
  set p := D.minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hpdvd : p ∣ D := Nat.minFac_dvd D
  have hp4 : p ^ 4 ∣ D := h4 p hp hpdvd
  have hp2 : p ≠ 2 := by
    intro heq; rw [heq] at hpdvd
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hpdvd
    omega
  have hp3 : p ≠ 3 := by intro heq; rw [heq] at hpdvd; exact h3 hpdvd
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have : p = 4 := by omega
    rw [this] at hp
    exact absurd hp (by decide)
  by_cases h5 : p = 5
  · rw [h5] at hp4
    obtain ⟨k, hk⟩ := hp4
    obtain ⟨m, hm⟩ := hodd
    norm_num at hk
    omega
  · have hp7 : 7 ≤ p := by
      by_contra hlt
      have : p = 6 := by omega
      rw [this] at hp
      exact absurd hp (by decide)
    have hpow : 7 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp7 4
    have hle : p ^ 4 ≤ D := Nat.le_of_dvd (by omega) hp4
    norm_num at hpow
    omega
