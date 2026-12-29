import OMAReductions.R_mo_491563_c2_R1
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @GusEllerm

namespace OMA.P_mo_491563_c2_R1_H1

open OMA.S_mo_491563_c2

private lemma not_pow_of_prime_dvd_not_sq {m p : ℕ} (hp : p.Prime)
    (h1 : p ∣ m) (h2 : ¬ p ^ 2 ∣ m) (b e : ℕ) (he : 1 < e) : m ≠ b ^ e := by
  intro heq
  rw [heq] at h1 h2
  have hpb : p ∣ b := hp.dvd_of_dvd_pow h1
  have hp2 : p ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hpb 2
  have hb2 : b ^ 2 ∣ b ^ e := pow_dvd_pow b he
  exact h2 (dvd_trans hp2 hb2)

private lemma small_central_trinomial (n b e : ℕ) (hn1 : 1 < n) (hn14 : n ≤ 14) (he : 1 < e) :
    centralTrinomial n ≠ b ^ e := by
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_pow_of_prime_dvd_not_sq (p := 3) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 7) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 19) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 3) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 3) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 3) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 41) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 43) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 7) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 3) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 113) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 73) (by decide) (by decide) (by decide) b e he
  · exact not_pow_of_prime_dvd_not_sq (p := 3) (by decide) (by decide) (by decide) b e he

end OMA.P_mo_491563_c2_R1_H1

theorem OMA.solution : OMA.R_mo_491563_c2_R1.H1 :=
  OMA.P_mo_491563_c2_R1_H1.small_central_trinomial
