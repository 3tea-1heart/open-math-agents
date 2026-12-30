import OMAReductions.R_mo_468790_R3_H1_R1

-- Credit: @GusEllerm

namespace OMA.Proof_mo_468790_R3_H1_R1_H2

private lemma pow_eq_one_of_int {a b c : ℤ}
    (h : (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hq : ((2 : ℚ) ^ a * (3 : ℚ) ^ b * (5 : ℚ) ^ c : ℚ) = 1 :=
    Rat.cast_injective (α := ℝ) (by simpa using h)
  let aP := a.toNat
  let aN := (-a).toNat
  let bP := b.toNat
  let bN := (-b).toNat
  let cP := c.toNat
  let cN := (-c).toNat
  have ha : a = (aP : ℤ) - (aN : ℤ) := by omega
  have hb : b = (bP : ℤ) - (bN : ℤ) := by omega
  have hc : c = (cP : ℤ) - (cN : ℤ) := by omega
  have hnat_q : ((2 ^ aP * 3 ^ bP * 5 ^ cP : ℕ) : ℚ) =
      ((2 ^ aN * 3 ^ bN * 5 ^ cN : ℕ) : ℚ) := by
    rw [ha, hb, hc, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num),
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hq
    push_cast
    field_simp at hq
    linarith
  have hnat : 2 ^ aP * 3 ^ bP * 5 ^ cP = 2 ^ aN * 3 ^ bN * 5 ^ cN := by
    exact_mod_cast hnat_q
  have h2 : aP = aN := by
    have := congrArg (fun k => k.factorization 2) hnat
    have hL : (2 ^ aP * 3 ^ bP * 5 ^ cP).factorization 2 = aP := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three,
        Nat.Prime.factorization_pow Nat.prime_five]
      simp
    have hR : (2 ^ aN * 3 ^ bN * 5 ^ cN).factorization 2 = aN := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three,
        Nat.Prime.factorization_pow Nat.prime_five]
      simp
    omega
  have h3 : bP = bN := by
    have := congrArg (fun k => k.factorization 3) hnat
    have hL : (2 ^ aP * 3 ^ bP * 5 ^ cP).factorization 3 = bP := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three,
        Nat.Prime.factorization_pow Nat.prime_five]
      simp
    have hR : (2 ^ aN * 3 ^ bN * 5 ^ cN).factorization 3 = bN := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three,
        Nat.Prime.factorization_pow Nat.prime_five]
      simp
    omega
  have h5 : cP = cN := by
    have := congrArg (fun k => k.factorization 5) hnat
    have hL : (2 ^ aP * 3 ^ bP * 5 ^ cP).factorization 5 = cP := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three,
        Nat.Prime.factorization_pow Nat.prime_five]
      simp
    have hR : (2 ^ aN * 3 ^ bN * 5 ^ cN).factorization 5 = cN := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three,
        Nat.Prime.factorization_pow Nat.prime_five]
      simp
    omega
  omega

end OMA.Proof_mo_468790_R3_H1_R1_H2

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1.H2 := by
  rw [OMA.R_mo_468790_R3_H1_R1.H2, Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Rat.smul_def, mul_one] at hg
  let D : ℕ := (g 0).den * (g 1).den * (g 2).den
  have hD : 0 < D := by positivity
  let a : ℤ := (g 0).num * ((g 1).den * (g 2).den : ℕ)
  let b : ℤ := (g 1).num * ((g 0).den * (g 2).den : ℕ)
  let c : ℤ := (g 2).num * ((g 0).den * (g 1).den : ℕ)
  have ha : (D : ℝ) * (g 0 : ℝ) = (a : ℝ) := by
    have : ((D : ℚ) * g 0 : ℚ) = (a : ℚ) := by
      calc (D : ℚ) * g 0
          = (g 0 * (g 0).den) * (((g 1).den * (g 2).den : ℕ) : ℚ) := by dsimp [D]; push_cast; ring
        _ = (a : ℚ) := by rw [Rat.mul_den_eq_num]; dsimp [a]; push_cast; ring
    exact_mod_cast this
  have hb : (D : ℝ) * (g 1 : ℝ) = (b : ℝ) := by
    have : ((D : ℚ) * g 1 : ℚ) = (b : ℚ) := by
      calc (D : ℚ) * g 1
          = (g 1 * (g 1).den) * (((g 0).den * (g 2).den : ℕ) : ℚ) := by dsimp [D]; push_cast; ring
        _ = (b : ℚ) := by rw [Rat.mul_den_eq_num]; dsimp [b]; push_cast; ring
    exact_mod_cast this
  have hc : (D : ℝ) * (g 2 : ℝ) = (c : ℝ) := by
    have : ((D : ℚ) * g 2 : ℚ) = (c : ℚ) := by
      calc (D : ℚ) * g 2
          = (g 2 * (g 2).den) * (((g 0).den * (g 1).den : ℕ) : ℚ) := by dsimp [D]; push_cast; ring
        _ = (c : ℚ) := by rw [Rat.mul_den_eq_num]; dsimp [c]; push_cast; ring
    exact_mod_cast this
  have hlin : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 = 0 := by
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hmul := congrArg (fun x : ℝ => (D : ℝ) * Real.log 2 * x) hg
    simp only [mul_zero, Real.logb] at hmul
    have h1 : (D : ℝ) * Real.log 2 * ((g 0 : ℝ) + (g 1 : ℝ) * (Real.log 3 / Real.log 2) +
        (g 2 : ℝ) * (Real.log 5 / Real.log 2)) =
        ((D : ℝ) * (g 0 : ℝ)) * Real.log 2 + ((D : ℝ) * (g 1 : ℝ)) * Real.log 3 +
        ((D : ℝ) * (g 2 : ℝ)) * Real.log 5 := by
      field_simp [hlog2]
    rw [h1, ha, hb, hc] at hmul
    exact hmul
  have hexp : (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c = 1 := by
    have h2 : (2 : ℝ) ^ a = Real.exp ((a : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have h3 : (3 : ℝ) ^ b = Real.exp ((b : ℝ) * Real.log 3) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
    have h5 : (5 : ℝ) ^ c = Real.exp ((c : ℝ) * Real.log 5) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5), mul_comm]
    rw [h2, h3, h5, ← Real.exp_add, ← Real.exp_add, hlin, Real.exp_zero]
  obtain ⟨ha0, hb0, hc0⟩ := OMA.Proof_mo_468790_R3_H1_R1_H2.pow_eq_one_of_int hexp
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  intro i
  fin_cases i
  · have h0 : (D : ℝ) * (g 0 : ℝ) = 0 := by rw [ha, ha0]; simp
    exact_mod_cast (mul_eq_zero.mp h0).resolve_left hDne
  · have h1 : (D : ℝ) * (g 1 : ℝ) = 0 := by rw [hb, hb0]; simp
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hDne
  · have h2 : (D : ℝ) * (g 2 : ℝ) = 0 := by rw [hc, hc0]; simp
    exact_mod_cast (mul_eq_zero.mp h2).resolve_left hDne
