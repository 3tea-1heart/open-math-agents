import OMAReductions.R_mo_308964_R1_H1_R1


theorem OMA.solution : OMA.R_mo_308964_R1_H1_R1.H1 := by
  intro p hp hp7 x y he
  obtain ⟨X, Y, b, D, hb, hD, hc, hd, ha⟩ :=
    OMA.R_mo_308964_R1.normalizePoint (by omega : 2 ≤ p) he
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  let q : ℚ := ((2 * b : ℤ) : ℚ) / ((D : ℤ) : ℚ) ^ k
  have hDq_ne : ((D : ℤ) : ℚ) ≠ 0 := by positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq2 : q ^ 2 = ((D : ℤ) : ℚ) := by
    dsimp [q]
    rw [div_pow, ← pow_mul, Nat.mul_comm k 2]
    have hnum : (((2 * b : ℤ) : ℚ) ^ 2) = ((D : ℤ) : ℚ) ^ p := by exact_mod_cast hd.symm
    rw [hnum, hk, pow_succ]
    exact mul_div_cancel_left₀ _ (pow_ne_zero (2 * k) hDq_ne)
  obtain ⟨u, hu⟩ := OMA.R_mo_308964_R1.ratIntegral (by decide : 2 ≠ 0) hq2
  have hu_pos : 0 < u := by
    have : (0 : ℚ) < (u : ℚ) := by rwa [hu]
    exact_mod_cast this
  have hu2 : u ^ 2 = D := by
    rw [← hu] at hq2
    exact_mod_cast hq2
  have hup_sq : (u ^ p) ^ 2 = (2 * b) ^ 2 := by
    calc (u ^ p) ^ 2 = (u ^ 2) ^ p := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = D ^ p := by rw [hu2]
      _ = (2 * b) ^ 2 := hd
  have hup : u ^ p = 2 * b :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hup_sq
  obtain ⟨Z, hZ⟩ := Int.prime_two.dvd_of_dvd_pow
    (show (2 : ℤ) ∣ u ^ p by rw [hup]; exact dvd_mul_right 2 b)
  have hZ_pos : 0 < Z := by omega
  have h2pow : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hb_eq : b = 2 ^ (p - 1) * Z ^ p := by
    have h1 : 2 * b = 2 * (2 ^ (p - 1) * Z ^ p) := by
      calc 2 * b = u ^ p := hup.symm
        _ = (2 * Z) ^ p := by rw [hZ]
        _ = 2 ^ p * Z ^ p := mul_pow 2 Z p
        _ = 2 * (2 ^ (p - 1) * Z ^ p) := by rw [h2pow, mul_assoc]
    linarith
  have hcop : IsCoprime Y (2 * Z) := by
    refine hc.of_isCoprime_of_dvd_right ?_
    rw [← hup, ← hZ]
    exact dvd_pow_self u (by omega)
  refine ⟨X, Y, Z, hZ_pos, hcop, ?_⟩
  have h2b2 : 2 * b ^ 2 = 2 ^ (2 * p - 1) * Z ^ (2 * p) := by
    rw [hb_eq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (p - 1) 2, Nat.mul_comm p 2,
      ← mul_assoc]
    congr 1
    rw [show 2 * p - 1 = 2 * (p - 1) + 1 by omega, pow_succ']
  rw [ha, h2b2]
