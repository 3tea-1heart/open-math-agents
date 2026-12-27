import OMAStatements.S_oeis_a157125

open OMA.S_oeis_a157125 PowerSeries

private theorem rootSeries (u : ℚ⟦X⟧) (hu : constantCoeff u = 0) :
    ∃ S : ℚ⟦X⟧, S^2 = 1+u ∧ constantCoeff S = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hu
  refine ⟨substAlgHom hs (binomialSeries ℚ (1/2 : ℚ)), ?_, ?_⟩
  · rw [← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add,
      show (1/2+1/2 : ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one,
      map_add, map_one, substAlgHom_X]
  · rw [← coeff_zero_eq_constantCoeff_apply, coe_substAlgHom, coeff_subst' hs,
      finsum_eq_single _ 0]
    · simp
    · intro k hk
      simp [hu, hk]

private theorem existsGF : ∃ U V A : ℚ⟦X⟧, IsGF U V A := by
  obtain ⟨U, hu, cu⟩ := rootSeries (X^2+4*X^3) (by simp)
  obtain ⟨V, hv, cv⟩ := rootSeries (X^2) (by simp)
  rw [← add_assoc] at hu
  let A := (2*(1-X)) * (V*(U+V))⁻¹
  have h : A*(V*(U+V)) = 2*(1-X) :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cu, cv])).mp rfl
  refine ⟨U,V,A,hu,cu,hv,cv,?_⟩
  apply mul_left_cancel₀ (a := U+V)
  · intro hz
    simpa [cu, cv] using congrArg constantCoeff hz
  linear_combination 2*X^3*h - (1-X)*(hu-hv)

private noncomputable def Q : ℚ⟦X⟧ := 1+2*X^2+4*X^3+X^4+4*X^5
private noncomputable def L : ℚ⟦X⟧ := 2*X^2*(3+X^2)

-- H is the quotient of the two radicals. Its logarithmic derivative is L/Q.
private theorem ratio (H : ℚ⟦X⟧) (hc : constantCoeff H = 1)
    (h : (1+X^2)*H^2 = 1+X^2+4*X^3) : Q*d⁄dX ℚ H = L*H := by
  have d := congrArg (d⁄dX ℚ) h
  simp [← map_ofNat C] at d
  simp only [map_ofNat] at d
  apply mul_left_cancel₀ (a := 2*H)
  · intro hz
    simpa [hc, ← map_ofNat C] using congrArg constantCoeff hz
  unfold Q L
  linear_combination (1+X^2+4*X^3)*d - (2*X+12*X^2)*h

private noncomputable def E (F : ℚ⟦X⟧) := X*d⁄dX ℚ F

private theorem ode (H A : ℚ⟦X⟧) (r : Q*d⁄dX ℚ H = L*H)
    (e : 2*X^3*A = (1-X)*(H-1)) :
    (-6-4*X-4*X^2-2*X^3+24*X^5)*A +
      (1+6*X^2+10*X^3+5*X^4+22*X^5)*E A + Q*E (E A) = -6-2*X^3 := by
  let R : ℚ⟦X⟧ := 1+6*X^2+10*X^3+5*X^4+22*X^5
  let S : ℚ⟦X⟧ := -6-4*X-4*X^2-2*X^3+24*X^5
  have t := congrArg (d⁄dX ℚ) r
  have d := congrArg (d⁄dX ℚ) e
  have dd := congrArg (d⁄dX ℚ) d
  simp [Q, L, E, ← map_ofNat C] at t d dd ⊢
  simp only [map_ofNat] at t d dd ⊢
  apply mul_left_cancel₀ (a := (2*X^3 : ℚ⟦X⟧))
  · exact mul_ne_zero (by simp [← map_ofNat C]) (pow_ne_zero _ X_ne_zero)
  unfold Q L at r
  linear_combination (norm := (unfold R S Q; ring))
    X^2*Q*dd + X*(R-5*Q)*d + (9*Q-3*R+S)*e +
    X^2*(1-X)*t + (2*X^2-4*X)*r

theorem OMA.solution : type_of% @OMA.S_oeis_a157125.main := by
  refine ⟨existsGF, ?_⟩
  rintro U V A ⟨hu, cu, hv, cv, ha⟩ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let H := U*V⁻¹
  have h : H*V = U := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cv])).mp rfl
  have hc : constantCoeff H = 1 := by simpa [cu,cv] using congrArg constantCoeff h
  have sq : (1+X^2)*H^2 = 1+X^2+4*X^3 := by rw [← hv, mul_comm, ← mul_pow, h, hu, hv]
  have e : 2*X^3*A = (1-X)*(H-1) := by
    apply mul_left_cancel₀ (a := V)
    · intro hz; simp [hz] at cv
    linear_combination ha - (1-X)*h
  have c (F : ℚ⟦X⟧) (j : ℕ) : coeff j (E F) = j * coeff j F := by
    cases j <;> simp [E, coeff_derivative, mul_comm]
  have z := congrArg (coeff (m+5)) (ode H A (ratio H hc sq) e)
  simp [Q, ← map_ofNat C, add_mul, sub_mul, neg_mul, mul_assoc, c, coeff_X_pow_mul', coeff_X_pow] at z ⊢
  linear_combination z