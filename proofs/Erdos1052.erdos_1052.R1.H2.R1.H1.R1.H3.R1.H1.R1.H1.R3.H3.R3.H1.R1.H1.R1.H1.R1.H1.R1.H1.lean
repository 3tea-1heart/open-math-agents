import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @nikcron

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

/-- A full prime power dividing a unitary perfect number and its successor
are coprime divisors of twice the number. -/
private lemma component_bound {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) :
    r ^ n.factorization r * (1 + r ^ n.factorization r) ≤ 2 * n := by
  let q := r ^ n.factorization r
  have hd : q ∣ 2 * n := dvd_mul_of_dvd_right (Nat.ordProj_dvd n r) 2
  have hs : 1 + q ∣ 2 * n := dvd_two_mul_of_src hn hr (dvd_refl _)
  have hc : Nat.Coprime q (1 + q) := by simp
  exact Nat.le_of_dvd (Nat.mul_pos (by decide) hn.2) (hc.mul_dvd_of_dvd_of_dvd hd hs)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n r B W hsmall hn hr hgt he _ _
  have hr5 : 5 ≤ r := by
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two (by omega)
    omega
  have hq : 25 ≤ r ^ n.factorization r := by
    calc
      25 = 5 ^ 2 := by decide
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr5 2
      _ ≤ r ^ n.factorization r := Nat.pow_le_pow_right (by omega) he
  have hlarge : 650 ≤ 2 * n :=
    (Nat.mul_le_mul hq (Nat.add_le_add (le_refl 1) hq)).trans (component_bound hn hr)
  omega
