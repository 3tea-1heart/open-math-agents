import OMAStatements.S_oeis_a119975

open OMA.S_oeis_a119975 PowerSeries

-- Keep the two Bessel series separate. They satisfy a first-order system.
private theorem pair (n : ℕ) :
    ((n : ℚ)+1)*b0 (n+1) = 4*b1 n ∧ ((n : ℚ)+2)*b1 (n+1) = 2*b0 n := by
  obtain ⟨k, h⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  rcases h with rfl | rfl
  · simp [b0, b1, Nat.odd_iff, show (2*k+1+1)/2 = k+1 by omega,
      Nat.factorial_succ]
    field_simp
  · simp [b0, b1, Nat.even_iff, Nat.odd_iff, show (2*k+1+1)/2 = k+1 by omega,
      show (2*k+1+1)%2 = 0 by omega, Nat.factorial_succ, pow_succ]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a119975.main := by
  let U := exp ℚ * mk b0
  let V := exp ℚ * mk b1
  have du : d⁄dX ℚ U = U + 4*V := by
    have d : d⁄dX ℚ (mk b0) = 4*mk b1 := by
      ext k
      simp [coeff_derivative, ← map_ofNat C]
      linear_combination (pair k).1
    unfold U V
    rw [Derivation.leibniz, d, derivative_exp]
    simp only [smul_eq_mul]
    ring
  have dv : X*d⁄dX ℚ V + V = X*(V + 2*U) := by
    have d : X*d⁄dX ℚ (mk b1) + mk b1 = X*(2*mk b0) := by
      ext (_|k)
      · simp [b1]
      · simp [coeff_derivative, ← map_ofNat C]
        linear_combination (pair k).2
    unfold V U
    rw [Derivation.leibniz, derivative_exp]
    simp only [smul_eq_mul]
    linear_combination exp ℚ * d
  let p (k : ℕ) := (k.factorial : ℚ)*coeff k U
  let q (k : ℕ) := (k.factorial : ℚ)*coeff k V
  have hp (k : ℕ) : p (k+1) = p k + 4*q k := by
    have h := congrArg (coeff k) du
    simp [coeff_derivative, ← map_ofNat C] at h
    simp only [p, q, Nat.factorial_succ]
    push_cast
    linear_combination (k.factorial : ℚ)*h
  have hq (k : ℕ) : ((k : ℚ)+2)*q (k+1) = (k+1 : ℚ)*(q k + 2*p k) := by
    have h := congrArg (coeff (k+1)) dv
    simp [coeff_derivative, ← map_ofNat C] at h
    simp only [p, q, Nat.factorial_succ]
    push_cast
    linear_combination ((k : ℚ)+1)*k.factorial*h
  have split (k : ℕ) : a k = p k + q k := by simp [a, p, q, U, V, mul_add]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have q₁ := hq (m+1)
  have q₂ := hq (m+2)
  simp [split] at q₁ q₂ ⊢
  linear_combination ((m : ℚ)+4)*hp (m+2) + q₂ + (4*m+9 : ℚ)*hp (m+1) + 6*q₁
    + 3*((m : ℚ)+1)*hp m + 9*hq m
