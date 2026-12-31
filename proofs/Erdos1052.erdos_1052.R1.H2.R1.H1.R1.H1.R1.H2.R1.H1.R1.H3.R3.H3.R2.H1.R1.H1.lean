import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R2.H1.R1.H1
-- Credit: @chrisneeley

open Finset

private theorem prime_mem_U_of_dvd_lhs {a : ℕ} {U : Finset ℕ}
    (hU : ∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ))
    (heq : (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpC : ¬ p ∣ 282007899)
    (hdvd : p ∣ (2^a+1)*2^29*(∏ r ∈ U, (r+1))) : p ∈ U := by
  rw [heq] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | hprod
  · rcases hp.dvd_mul.mp h1 with hpow | hC
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow)) hp2
    · exact absurd hC hpC
  · obtain ⟨r, hrU, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    have hreq : p = r := (Nat.prime_dvd_prime_iff_eq hp (hU r hrU).1).mp hpr
    exact hreq ▸ hrU

private theorem dvd_257_pow_add_one {a : ℕ} {U : Finset ℕ}
    (heq : (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r))
    (h257 : ∀ r ∈ U, ¬ 257 ∣ r + 1) : 257 ∣ 2 ^ a + 1 := by
  have hp : Nat.Prime 257 := by norm_num
  have hR : 257 ∣ 2 ^ (a + 1) * 282007899 * (∏ r ∈ U, r) := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    norm_num
  rw [← heq] at hR
  rcases hp.dvd_mul.mp hR with h1 | hprod
  · rcases hp.dvd_mul.mp h1 with hpow | h29
    · exact hpow
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h29)
      omega
  · exfalso
    obtain ⟨r, hrU, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    exact h257 r hrU hpr

private theorem kill_case {a : ℕ} {U : Finset ℕ}
    (hU : ∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ))
    (heq : (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r))
    {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpC : ¬ p ∣ 282007899) (hpa : p ∣ 2 ^ a + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqC : ¬ q ∣ 282007899) (hqp : q ∣ p + 1)
    (hqforb : q ∈ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have hpU : p ∈ U := prime_mem_U_of_dvd_lhs hU heq hp hp2 hpC
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa _) _)
  have hqL : q ∣ (2^a+1)*2^29*(∏ r ∈ U, (r+1)) :=
    dvd_mul_of_dvd_right (dvd_trans hqp (Finset.dvd_prod_of_mem (fun r => r + 1) hpU)) _
  have hqU : q ∈ U := prime_mem_U_of_dvd_lhs hU heq hq hq2 hqC hqL
  exact (hU q hqU).2 hqforb

private theorem two_pow_mod_257 (a : ℕ) : 2 ^ a % 257 = 2 ^ (a % 16) % 257 := by
  conv_lhs => rw [← Nat.div_add_mod a 16]
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h16 : 2 ^ 16 % 257 = 1 := by decide
  rw [h16, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private theorem mod257_cases (a : ℕ) (hlo : 262 ≤ a) (hhi : a ≤ 300)
    (h257 : 257 ∣ 2 ^ a + 1) : a = 264 ∨ a = 280 ∨ a = 296 := by
  have hmod : (2 ^ (a % 16) % 257 + 1) % 257 = 0 := by
    rw [← two_pow_mod_257 a]
    have h0 := Nat.mod_eq_zero_of_dvd h257
    rwa [Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 257)] at h0
  have hr : a % 16 < 16 := Nat.mod_lt a (by decide)
  have h8 : a % 16 = 8 := by
    set r := a % 16
    interval_cases r <;> first | rfl | (exfalso; revert hmod; decide)
  omega

private theorem dvd_97_264 : 97 ∣ 2 ^ 264 + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [show (264 : ℕ) = 24 * 11 by decide, Nat.add_mod, Nat.pow_mul, Nat.pow_mod]

private theorem dvd_4481_280 : 4481 ∣ 2 ^ 280 + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [show (280 : ℕ) = 40 * 7 by decide, Nat.add_mod, Nat.pow_mul, Nat.pow_mod]

private theorem dvd_80513_296 : 80513 ∣ 2 ^ 296 + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [show (296 : ℕ) = 37 * 8 by decide, Nat.add_mod, Nat.pow_mul, Nat.pow_mod]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2_H1_R1.H1 := by
  intro a hhi U hlo hU heq h257 _
  exfalso
  have hdvd := dvd_257_pow_add_one heq h257
  rcases mod257_cases a hlo hhi hdvd with rfl | rfl | rfl
  · exact kill_case hU heq (p := 97) (q := 7) (by norm_num) (by decide) (by decide)
      dvd_97_264 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact kill_case hU heq (p := 4481) (q := 83) (by norm_num) (by decide) (by decide)
      dvd_4481_280 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact kill_case hU heq (p := 80513) (q := 7) (by norm_num) (by decide) (by decide)
      dvd_80513_296 (by norm_num) (by decide) (by decide) (by decide) (by decide)
