import OMAStatements.S_oeis_a045743

-- Problem: A045743: Number of noncrossing connected graphs on n nodes on a circle having no triangular faces.
-- Upstream: formal-conjectures statements/oeis-a045743.lean:0 (declaration OMA.S_oeis_a045743.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-!
Taking Y = 1/F gives the polynomial parametrization X = Y B(Y).
Set D = (Y B(Y))' and E = X d/dX. The scaled derivation D E sends Y
to Y B(Y). Successive applications give polynomials Q_k(Y) satisfying
Y D^(2k-1) E^k F = Q_k(Y). The differential equation thus reduces to
a univariate polynomial identity. Its coefficients give Mathar's recurrence.
-/

open PowerSeries

namespace A045743Aux

private noncomputable def E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private theorem coeff_E (k : ℕ) (F : ℚ⟦X⟧) : coeff k (E F) = k * coeff k F := by
  change coeff k (X * d⁄dX ℚ F) = _
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k => simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

private theorem dnum (φ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (n : ℕ) [n.AtLeastTwo] :
    φ (OfNat.ofNat n) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact φ.map_natCast n

set_option maxHeartbeats 2200000 in
private theorem ode (F : ℚ⟦X⟧) (h0 : coeff 0 F = 1)
    (hF : X*F^4 = (1-F)*(1-3*F+F^2)) :
    (-141110640*X^2 - 218701272*X^3 + 52437120*X^4)*F +
      (11489225 - 44286816*X - 563017808*X^2 - 1588953952*X^3 + 420729344*X^4)*E (F) +
      (-6769090 - 10981232*X - 1870803168*X^2 - 3241717728*X^3 + 1104390656*X^4)*E (E (F)) +
      (-11489225 + 69088080*X - 2190304768*X^2 - 1664486912*X^3 + 1138376704*X^4)*E (E (E (F))) +
      (6769090 + 35782496*X - 741408768*X^2 + 425485824*X^3 + 386031616*X^4)*E (E (E (E (F)))) =
      -54626922*X^2 + 4061664*X^3 := by
  let Y := F⁻¹
  let B := Y^3 - 4*Y^2 + 4*Y - 1
  let D := 4*Y^3 - 12*Y^2 + 8*Y - 1
  let δ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := D • E
  have act (U : ℚ⟦X⟧) : δ U = D*E U := rfl
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  have inv : Y*F = 1 := PowerSeries.inv_mul_cancel _ (by simp [h0])
  have param : X = Y*B := by
    calc
      X = (1-F)*(1-3*F+F^2)*Y^4 := by
        rw [← hF, mul_assoc, ← mul_pow, mul_comm F Y, inv, one_pow, mul_one]
      _ = _ := by
        unfold B
        linear_combination (-4*Y^3+4*Y^2*(Y*F+1)-Y*((Y*F)^2+Y*F+1))*inv
  have dy : δ Y = Y*B := by
    have h := congrArg E param
    simp [B, Derivation.leibniz, smul_eq_mul, dnum E 4, show E X = X by
      simp [E, Derivation.smul_apply]] at h
    rw [act, ← param]
    unfold D
    linear_combination -h
  have dd : δ D = (12*Y^2-24*Y+8)*(Y*B) := by
    simp [D, Derivation.leibniz, smul_eq_mul, dy, dnum δ 4, dnum δ 8, dnum δ 12]
    ring
  let Q1 := 1 - 4*Y + 4*Y^2 - Y^3
  let Q2 := -1 + 20*Y - 132*Y^2 + 431*Y^3 - 800*Y^4 + 888*Y^5 - 594*Y^6 + 232*Y^7 - 48*Y^8 + 4*Y^9
  let Q3 := 1 - 36*Y + 564*Y^2 - 4587*Y^3 + 22368*Y^4 - 71464*Y^5 + 157716*Y^6 - 247920*Y^7 + 281984*Y^8 - 233130*Y^9 + 139344*Y^10 - 59208*Y^11 + 17296*Y^12 - 3264*Y^13 + 352*Y^14 - 16*Y^15
  let Q4 := -1 + 52*Y - 1204*Y^2 + 17483*Y^3 - 163168*Y^4 + 1022232*Y^5 - 4513922*Y^6 + 14615752*Y^7 - 35722576*Y^8 + 67259304*Y^9 - 98887456*Y^10 + 114455024*Y^11 - 104652600*Y^12 + 75537056*Y^13 - 42821056*Y^14 + 18873352*Y^15 - 6359808*Y^16 + 1595264*Y^17 - 285280*Y^18 + 33792*Y^19 - 2304*Y^20 + 64*Y^21
  have h1 : Y*D*E F = Q1 := by
    have h := congrArg δ inv
    simp only [Derivation.leibniz, smul_eq_mul, dy, act F, Derivation.map_one_eq_zero] at h
    unfold B at h
    unfold Q1
    linear_combination h - (Y^3-4*Y^2+4*Y-1)*inv
  have h2 : Y*D^3*E (E (F)) = Q2 := by
    have h := congrArg δ h1
    simp [Q1, Derivation.leibniz, smul_eq_mul, dy, dd, act (E (F)),
      dnum δ 4] at h
    linear_combination (norm := (unfold Q2 Q1 D B; ring))
      D*h - (D*B + 1*(12*Y^2-24*Y+8)*(Y*B))*h1
  have h3 : Y*D^5*E (E (E (F))) = Q3 := by
    have h := congrArg δ h2
    simp [Q2, Derivation.leibniz, smul_eq_mul, dy, dd, act (E (E (F))),
      dnum δ 4, dnum δ 20, dnum δ 48, dnum δ 132, dnum δ 232, dnum δ 431, dnum δ 594, dnum δ 800, dnum δ 888] at h
    linear_combination (norm := (unfold Q3 Q2 D B; ring))
      D*h - (D*B + 3*(12*Y^2-24*Y+8)*(Y*B))*h2
  have h4 : Y*D^7*E (E (E (E (F)))) = Q4 := by
    have h := congrArg δ h3
    simp [Q3, Derivation.leibniz, smul_eq_mul, dy, dd, act (E (E (E (F)))),
      dnum δ 16, dnum δ 36, dnum δ 352, dnum δ 564, dnum δ 3264, dnum δ 4587, dnum δ 17296, dnum δ 22368, dnum δ 59208, dnum δ 71464, dnum δ 139344, dnum δ 157716, dnum δ 233130, dnum δ 247920, dnum δ 281984] at h
    linear_combination (norm := (unfold Q4 Q3 D B; ring))
      D*h - (D*B + 5*(12*Y^2-24*Y+8)*(Y*B))*h3
  have nz : Y*D^7 ≠ 0 := by
    intro he
    have hy : constantCoeff Y = 1 := by simp [Y, h0]
    have h := congrArg constantCoeff he
    norm_num [D, hy, map_ofNat] at h
  have poly :
      (-141110640*X^2 - 218701272*X^3 + 52437120*X^4)*D^7 +
      (11489225 - 44286816*X - 563017808*X^2 - 1588953952*X^3 + 420729344*X^4)*(D^6*Q1) +
      (-6769090 - 10981232*X - 1870803168*X^2 - 3241717728*X^3 + 1104390656*X^4)*(D^4*Q2) +
      (-11489225 + 69088080*X - 2190304768*X^2 - 1664486912*X^3 + 1138376704*X^4)*(D^2*Q3) +
      (6769090 + 35782496*X - 741408768*X^2 + 425485824*X^3 + 386031616*X^4)*Q4 =
        Y*D^7*(-54626922*X^2 + 4061664*X^3) := by
    rw [param]
    unfold Q1 Q2 Q3 Q4 D B
    ring
  apply mul_left_cancel₀ nz
  linear_combination poly +
    (-141110640*X^2 - 218701272*X^3 + 52437120*X^4)*D^7*inv +
    (11489225 - 44286816*X - 563017808*X^2 - 1588953952*X^3 + 420729344*X^4)*D^6*h1 +
    (-6769090 - 10981232*X - 1870803168*X^2 - 3241717728*X^3 + 1104390656*X^4)*D^4*h2 +
    (-11489225 + 69088080*X - 2190304768*X^2 - 1664486912*X^3 + 1138376704*X^4)*D^2*h3 +
    (6769090 + 35782496*X - 741408768*X^2 + 425485824*X^3 + 386031616*X^4)*D^0*h4

end A045743Aux

open A045743Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a045743.main := by
  intro F h0 hF n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m+5)) (ode F h0 hF)
  simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul',
    coeff_X_pow, coeff_succ_X_mul, coeff_E] at h
  simp only [Nat.reduceSubDiff]
  push_cast
  linear_combination h
