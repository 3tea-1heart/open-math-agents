import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos386.erdos_386.variants.two.R1.H2.R1.H1.R1.H1.R1.H1: n = 715 works for every B ≤ 300: C(715, 2) = 255255 = 3·5·7·11·13·17 is squarefree,
-- its primes are exactly the primes in [3, 17], and their product 255255 < 3 · 255255.

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro B hB
  have hC : Nat.choose 715 2 = 255255 := by rw [Nat.choose_two_right]
  refine ⟨715, 3, 17, by omega, ?_, ?_, ?_⟩
  · rw [hC]; decide +kernel
  · intro p hp hd
    rw [hC, show (255255 : ℕ) = 3 * (5 * (7 * (11 * (13 * 17)))) by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | hd
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h; omega
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | hd
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h; omega
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | hd
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h; omega
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | hd
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h; omega
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | hd
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hd; omega
  · rw [hC]; decide +kernel
