import OMAStatements.S_oeis_a144301

namespace A144301Proof

open PowerSeries OMA.S_oeis_a144301
open scoped BigOperators

def weight (k m : ℕ) : ℚ :=
  (k.ascFactorial (2 * m) : ℚ) / ((2 : ℚ) ^ m * (m.factorial : ℚ))

theorem peel_asc (k m : ℕ) : k.ascFactorial (m + 1) = k * (k + 1).ascFactorial m := by
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]

theorem weight_step (k m : ℕ) :
    weight (k + 1) (m + 1) - weight k (m + 1) = ((k + 1 : ℕ) : ℚ) * weight (k + 2) m := by
  have hlen : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have ha : (k + 1).ascFactorial (2 * (m + 1)) =
      ((k + 1) + (2 * m + 1)) * ((k + 1) * (k + 2).ascFactorial (2 * m)) := by
    rw [hlen, Nat.ascFactorial_succ, peel_asc (k + 1) (2 * m)]
  have hb : k.ascFactorial (2 * (m + 1)) = k * ((k + 1) * (k + 2).ascFactorial (2 * m)) := by
    rw [hlen, peel_asc k (2 * m + 1), peel_asc (k + 1) (2 * m)]
  unfold weight
  rw [ha, hb, pow_succ, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  have : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp; ring

theorem weight_one_step (m : ℕ) : weight 1 (m + 1) = (2 * (m : ℚ) + 1) * weight 1 m := by
  unfold weight
  rw [Nat.one_ascFactorial, Nat.one_ascFactorial,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  have : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp; ring

def besselTerm (n j : ℕ) : ℚ := weight 1 j * ((n + j).choose (2 * j) : ℚ)

theorem besselTerm_step (n j : ℕ) :
    besselTerm (n + 2) (j + 1) - besselTerm n (j + 1) =
      (2 * (n : ℚ) + 3) * besselTerm (n + 1) j := by
  have adj : ((n + j + 1 : ℕ) + 1 : ℚ) * ((n + j + 1).choose (2 * j) : ℚ) =
      ((n + j + 2).choose (2 * j + 1) : ℚ) * (2 * j + 1 : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + j + 1) (2 * j)
  have diff : (2 * (j : ℚ) + 1) * (((n + j + 3).choose (2 * j + 2) : ℚ) -
      ((n + j + 1).choose (2 * j + 2) : ℚ)) =
      (2 * (n : ℚ) + 3) * ((n + j + 1).choose (2 * j) : ℚ) := by
    rw [show n + j + 3 = (n + j + 2) + 1 by omega,
      Nat.choose_succ_succ' (n + j + 2) (2 * j + 1),
      show n + j + 2 = (n + j + 1) + 1 by omega,
      Nat.choose_succ_succ' (n + j + 1) (2 * j + 1)]
    rw [Nat.choose_succ_succ' (n + j + 1) (2 * j)] at adj ⊢
    push_cast at adj ⊢
    linear_combination -2 * adj
  unfold besselTerm
  rw [weight_one_step, show n + 2 + (j + 1) = n + j + 3 by omega,
    show n + (j + 1) = n + j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
    show n + 1 + j = n + j + 1 by omega]
  linear_combination weight 1 j * diff

def bessel (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n + 1), besselTerm n j

theorem bessel_step (n : ℕ) :
    bessel (n + 2) = (2 * (n : ℚ) + 3) * bessel (n + 1) + bessel n := by
  have hpad : (∑ j ∈ Finset.range (n + 3), besselTerm n j) = bessel n := by
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ,
      show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
    simp [bessel, besselTerm, Nat.choose_eq_zero_of_lt (show n + (n + 1) < 2 * (n + 1) by omega),
      Nat.choose_eq_zero_of_lt (show n + (n + 2) < 2 * (n + 2) by omega)]
  apply eq_add_of_sub_eq
  calc
    bessel (n + 2) - bessel n =
        ∑ j ∈ Finset.range (n + 3), (besselTerm (n + 2) j - besselTerm n j) := by
      rw [Finset.sum_sub_distrib, hpad]; rfl
    _ = (2 * (n : ℚ) + 3) * bessel (n + 1) := by
      rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ']
      simp only [besselTerm, mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, sub_self,
        add_zero]
      unfold bessel; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => besselTerm_step n j

theorem a_succ_eq_bessel (n : ℕ) : (a (n + 1) : ℚ) = bessel n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [a, bessel, besselTerm, weight]
  | one =>
    have h : weight 1 1 = 1 := by simp [weight]
    norm_num [a, bessel, Finset.sum_range_succ, besselTerm, weight, h]
  | more n hn hn' =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, a, bessel_step]
    push_cast; rw [hn', hn]; ring

def F (k : ℕ) : PowerSeries ℚ := mk (weight k)

theorem F_zero : F 0 = 1 := by
  ext n; cases n with
  | zero => simp [F, weight]
  | succ n => simp [F, weight, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.zero_ascFactorial]

theorem F_step (k : ℕ) : F (k + 1) - F k = X * (C ((k : ℚ) + 1) * F (k + 2)) := by
  ext n; cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, F, weight]
  | succ n =>
    simp only [F, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_mk]
    simpa only [Nat.cast_add, Nat.cast_one] using weight_step k n

noncomputable def v : PowerSeries ℚ := X * (invOneSubPow ℚ 2).val
noncomputable def substV : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (a := v) (by simp [v]))
noncomputable def B (k : ℕ) : PowerSeries ℚ := substV (F k)

theorem B_step (k : ℕ) : B (k + 1) - B k = v * ((k : PowerSeries ℚ) + 1) * B (k + 2) := by
  have h := congrArg substV (F_step k)
  simp only [substV, map_sub, map_mul, substAlgHom_X, map_add, map_natCast, map_one] at h
  rw [B, B, B, substV, h, mul_assoc]

theorem inv_square_pow (m : ℕ) :
    (invOneSubPow ℚ 2).val ^ m = (invOneSubPow ℚ (2 * m)).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih => rw [pow_succ, ih, Nat.mul_succ, invOneSubPow_add]; rfl

theorem B_split (k n : ℕ) :
    B k = v ^ n * substV (mk fun i => coeff (i + n) (F k)) +
      ∑ j ∈ Finset.range n, C (weight k j) * v ^ j := by
  have h := congrArg substV ((F k).eq_X_pow_mul_shift_add_trunc n)
  simpa only [B, map_add, map_mul, map_pow, substAlgHom_X, substV, substAlgHom_coe,
    trunc_apply, Nat.Ico_zero_eq_range, F, Polynomial.aeval_monomial, algebraMap_eq,
    coeff_mk, map_sum] using h

theorem B_const (k : ℕ) : constantCoeff (B k) = 1 := by
  rw [B_split k 1]; simp [v, weight]

theorem coeff_B_one (n : ℕ) : coeff n ((invOneSubPow ℚ 1).val * B 1) = bessel n := by
  have hp (j : ℕ) : (invOneSubPow ℚ 1).val * v ^ j =
      X ^ j * (invOneSubPow ℚ (2 * j + 1)).val := by
    rw [v, mul_pow, inv_square_pow, invOneSubPow_add, Units.val_mul]; ring
  rw [B_split 1 (n + 1), mul_add, map_add]
  have hr (p : PowerSeries ℚ) :
      coeff n ((invOneSubPow ℚ 1).val * (v ^ (n + 1) * p)) = 0 := by
    rw [← mul_assoc, hp, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  rw [hr, zero_add, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simpa using hj
  rw [show (invOneSubPow ℚ 1).val * (C (weight 1 j) * v ^ j) =
    C (weight 1 j) * ((invOneSubPow ℚ 1).val * v ^ j) by ring,
    hp, coeff_C_mul, coeff_X_pow_mul', if_pos hjn,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, besselTerm,
    show 2 * j + (n - j) = n + j by omega]

theorem gf_eq : gf - 1 = X * ((invOneSubPow ℚ 1).val * B 1) := by
  ext n; cases n with
  | zero => simp [gf, a]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_B_one]
    simpa [gf, coeff_one] using a_succ_eq_bessel n

noncomputable def R : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => B (2 * k + 1)

theorem R_const (k : ℕ) : constantCoeff (R k) = 1 := by cases k <;> simp [R, B_const]

theorem R_step (k : ℕ) :
    R k = (1 - (4 * (k : PowerSeries ℚ) + 1) * v) * R (k + 1) -
      (2 * ((k : PowerSeries ℚ) + 1) * (2 * (k : PowerSeries ℚ) + 1)) * v ^ 2 * R (k + 2) := by
  cases k with
  | zero =>
    have h₀ := B_step 0; have h₁ := B_step 1
    have hb0 : B 0 = 1 := by simp [B, F_zero]
    rw [hb0] at h₀
    simp only [R, Nat.cast_zero, mul_zero, zero_add]
    push_cast at h₀ h₁
    linear_combination -h₀ - v * h₁
  | succ k =>
    have h₀ := B_step (2 * k + 1); have h₁ := B_step (2 * k + 2); have h₂ := B_step (2 * k + 3)
    simp only [R, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
      show 2 * (k + 1 + 1) + 1 = 2 * k + 5 by omega]
    push_cast at h₀ h₁ h₂ ⊢
    linear_combination -h₀ - h₁ - v * (2 * (k : PowerSeries ℚ) + 3) * h₂

noncomputable def W : PowerSeries ℚ := (1 - X) ^ 2

theorem R_step_clear (k : ℕ) :
    W ^ 2 * R k = W * diagonal k * R (k + 1) - numerator k * R (k + 2) := by
  have Wv : W * v = X := by
    have h : W * (invOneSubPow ℚ 2).val = 1 := by
      rw [W, ← invOneSubPow_inv_eq_one_sub_pow]; exact (invOneSubPow ℚ 2).inv_val
    rw [v, mul_left_comm, h, mul_one]
  calc
    _ = W * (W - (4 * (k : PowerSeries ℚ) + 1) * (W * v)) * R (k + 1) -
        2 * ((k : PowerSeries ℚ) + 1) * (2 * (k : PowerSeries ℚ) + 1) * (W * v) ^ 2 * R (k + 2) := by
      linear_combination W ^ 2 * R_step k
    _ = _ := by
      rw [Wv, diagonal, numerator, W]
      simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]
      ring

noncomputable def Q (k : ℕ) : PowerSeries ℚ := diagonal k * R (k + 1) * (W * R k)⁻¹

theorem Q_mul (k : ℕ) : Q k * (W * R k) = diagonal k * R (k + 1) := by
  rw [Q, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [W, R_const]), mul_one]

theorem Q_const (k : ℕ) : constantCoeff (Q k) = 1 := by
  simp [Q, diagonal, W, R_const]

theorem Q_step (k : ℕ) :
    (1 - Q k) * (numerator k * Q (k + 1) - diagonal k * diagonal (k + 1)) =
      numerator k * Q (k + 1) := by
  apply mul_right_cancel₀ (fun h : W * R (k + 1) = 0 => by
    have := congrArg constantCoeff h; simp [W, R_const] at this)
  have hq1 : Q (k + 1) * (W * R (k + 1)) = diagonal (k + 1) * R (k + 2) := Q_mul (k + 1)
  have h1 : (numerator k * Q (k + 1) - diagonal k * diagonal (k + 1)) * (W * R (k + 1)) =
      -W ^ 2 * R k * diagonal (k + 1) := by
    linear_combination numerator k * hq1 + diagonal (k + 1) * R_step_clear k
  linear_combination (1 - Q k) * h1 + W * diagonal (k + 1) * Q_mul k -
    numerator k * hq1 - diagonal (k + 1) * R_step_clear k

theorem Q_gf : diagonal 0 * (gf - 1) = X * (1 - X) * Q 0 := by
  have hi : (invOneSubPow ℚ 1).val * W = 1 - X := by
    rw [mul_comm, W]
    simpa only [pow_one] using one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℚ 1 1
  have h0 : Q 0 * W = diagonal 0 * B 1 := by simpa [R] using Q_mul 0
  rw [gf_eq]
  linear_combination -X * (invOneSubPow ℚ 1).val * h0 + X * Q 0 * hi

end A144301Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a144301.main :=
  ⟨A144301Proof.Q, A144301Proof.Q_const, A144301Proof.Q_step, A144301Proof.Q_gf⟩
