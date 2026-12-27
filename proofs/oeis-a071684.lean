import OMAStatements.S_oeis_a071684

-- Problem: A071684: Number of plane trees with n edges and having an odd number of leaves (Mathar's recurrence).
-- Upstream: formal-conjectures statements/oeis-a071684.lean:0 (declaration OMA.S_oeis_a071684.main)
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Differentiate each square once and multiply by the corresponding square root.
This gives first-order differential equations with polynomial coefficients.
The T coefficients satisfy a one-step recurrence and W a two-step recurrence.
Both imply the same fourth-order recurrence for the shifted coefficients.
-/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a071684.main := by
  intro T W G hT _ hW _ hG _ n hn
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := (derivative ℚ).map_natCast 4
  simp [sq, Derivation.leibniz, d4] at dt dw
  have t (k : ℕ) : ((k : ℚ)+2) * coeff (k+2) T = (4*k+2) * coeff (k+1) T := by
    have ode : 2 * ((1-4*X) * d⁄dX ℚ T) = -4*T := by
      linear_combination T*dt - (2*d⁄dX ℚ T)*hT
    have h := congrArg (coeff (k+1)) ode
    simp [sub_mul, mul_assoc, ← map_ofNat C, coeff_succ_X_mul, coeff_derivative] at h
    linear_combination h/2
  have w (k : ℕ) : ((k : ℚ)+3) * coeff (k+3) W = -4*k * coeff (k+1) W := by
    have ode : 2 * ((1+4*X^2) * d⁄dX ℚ W) = 8*X*W := by
      linear_combination W*dw - (2*d⁄dX ℚ W)*hW
    have h := congrArg (coeff (k+2)) ode
    simp [sq, add_mul, mul_assoc, ← map_ofNat C, coeff_succ_X_mul, coeff_derivative] at h
    linear_combination h/2
  have g (k : ℕ) : coeff k G =
      (coeff (k+1) W - coeff (k+1) T - (if k=0 then 2 else 0))/4 := by
    have h := congrArg (coeff (k+1)) hG
    simp [mul_assoc, ← map_ofNat C, coeff_succ_X_mul, coeff_C] at h
    linear_combination h/4
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have boundary : (m : ℚ) * (if m=0 then 2 else 0) = 0 := by split <;> simp_all only [Nat.cast_zero, zero_mul, mul_zero]
  have t1 := t (m+1)
  have t2 := t (m+2)
  have t3 := t (m+3)
  have w1 := w (m+1)
  have w2 := w (m+2)
  simp [Nat.reduceSubDiff, g]
  push_cast at t1 t2 t3 w1 w2 ⊢
  let z : ℚ := m + 4
  linear_combination
    (z*(10*z-37)*(w2-t3) + (182-84*z+10*z^2)*w1 + (-1428+1108*z-200*z^2)*w m -
      (256-252*z+50*z^2)*t2 - (108-188*z+40*z^2)*t1 -
      (1632-1208*z+200*z^2)*t m)/4 + 4*(25*z-51)*(2*z-7)*boundary
