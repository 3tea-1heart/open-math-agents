import OMAStatements.S_oeis_a096471

-- Problem: A096471: Number of degree-n permutations with exactly one even cycle.
-- Upstream: formal-conjectures statements/oeis-a096471.lean:0 (declaration OMA.S_oeis_a096471.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-!
The square-root equation gives (1 - X²) S' = S.  By the product rule,
(1 - X²) G' = G + X S.  Thus a shifted three-term difference of the
coefficients of G equals a coefficient of S. Substituting it into the
recurrence for S eliminates that series before the factorial rescaling.
-/

open PowerSeries OMA.S_oeis_a096471

theorem OMA.solution : type_of% @OMA.S_oeis_a096471.main := by
  intro S L G hS hS0 _ hL hG n hn
  have two : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    simpa [map_ofNat] using congrArg constantCoeff h
  have s : (1-X^2) * d⁄dX ℚ S = S := by
    have snz : S ≠ 0 := by rintro rfl; simp at hS0
    apply mul_left_cancel₀ (mul_ne_zero two snz)
    have ds := congrArg (derivative ℚ) hS
    simp [sq, Derivation.leibniz] at ds
    linear_combination (1+X)*ds - hS
  have g : (1-X^2) * d⁄dX ℚ G = G + X*S := by
    apply mul_left_cancel₀ two
    have dg := congrArg (derivative ℚ) hG
    simp [Derivation.leibniz, show d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 from (derivative ℚ).map_natCast 2] at dg
    linear_combination (1-X^2)*dg - L*s - S*hL - hG
  let A (k : ℕ) := ((k : ℚ)+2)*coeff (k+2) G - coeff (k+1) G - k*coeff k G
  have diff (k : ℕ) (F : ℚ⟦X⟧) :
      coeff (k+1) ((1-X^2)*d⁄dX ℚ F) =
        ((k : ℚ)+2)*coeff (k+2) F - k*coeff k F := by
    simp only [sub_mul, one_mul, sq, mul_assoc, map_sub, coeff_succ_X_mul, coeff_derivative]
    cases k <;> simp [coeff_zero_eq_constantCoeff_apply, coeff_succ_X_mul, coeff_derivative] <;> ring
  have eq (k : ℕ) : A k = coeff k S := by
    have h := congrArg (coeff (k+1)) g
    rw [diff, map_add, coeff_succ_X_mul] at h
    unfold A
    linear_combination h
  have recA (k : ℕ) : ((k : ℚ)+2)*A (k+2) - A (k+1) - k*A k = 0 := by
    have h := congrArg (coeff (k+1)) s
    rw [diff] at h
    rw [eq, eq, eq]
    linear_combination h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := recA (m+1)
  have f := recA m
  simp only [A, a, Nat.reduceSubDiff, Nat.factorial_succ] at h f ⊢
  push_cast at h f ⊢
  linear_combination (m.factorial : ℚ)*(m+1)*(m+2)*((m+4)*h-f)
