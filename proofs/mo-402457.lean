import OMAStatements.S_mo_402457

section
open OMA.S_mo_402457 MeasureTheory Matrix
open scoped Matrix.Norms.Operator

namespace MO402457

variable {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
  (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)

/-- The chart transition in terms of the blocks. -/
noncomputable def Phi (X : Fin k → Fin m → ℂ) : Fin k → Fin m → ℂ :=
  (A + of X * C)⁻¹ * (B + of X * D)

/-- `H ↦ U * (H * R)` -/
noncomputable def Jac (U : Matrix (Fin k) (Fin k) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin k) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin m) ℂ :=
  mulLeftLinearMap (Fin m) ℂ U ∘ₗ mulRightLinearMap (Fin k) ℂ R

lemma det_right (n : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.det (mulRightLinearMap (Fin n) ℂ R) = R.det ^ n := by
  have e : LinearMap.det (LinearMap.pi fun i : Fin n => toLin' Rᵀ ∘ₗ LinearMap.proj i) =
      R.det ^ n := by
    rw [LinearMap.det_pi]
    simp
  rw [← e]
  exact congrArg _ (LinearMap.ext fun H => funext fun i => (mulVec_transpose R (H i)).symm)

lemma det_Jac (U : Matrix (Fin k) (Fin k) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.det (Jac U R) = U.det ^ m * R.det ^ k := by
  have e : mulLeftLinearMap (Fin m) ℂ U =
      (transposeLinearEquiv (Fin m) (Fin k) ℂ ℂ).toLinearMap ∘ₗ mulRightLinearMap (Fin m) ℂ Uᵀ ∘ₗ
        (transposeLinearEquiv (Fin m) (Fin k) ℂ ℂ).symm.toLinearMap :=
    LinearMap.ext fun H => by simp [transpose_mul]
  rw [Jac, LinearMap.det_comp, e, LinearMap.det_conj, det_right, det_right, det_transpose]

lemma hasFDerivAt_Phi (X : Fin k → Fin m → ℂ) (hP : (A + of X * C).det ≠ 0) :
    HasFDerivAt (Phi A B C D) (LinearMap.toContinuousLinearMap
      ((Jac (A + of X * C)⁻¹ (D - C * of (Phi A B C D X))).restrictScalars ℝ) :
        (Fin k → Fin m → ℂ) →L[ℝ] (Fin k → Fin m → ℂ)) X := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (A + of X * C)).mpr (isUnit_iff_ne_zero.mpr hP)
  have aff := fun {n : ℕ} (E : Matrix (Fin k) (Fin n) ℂ) (F : Matrix (Fin m) (Fin n) ℂ) =>
    ((mulRightLinearMap (Fin k) ℝ F ∘ₗ
      (ofLinearEquiv ℝ).toLinearMap).toContinuousLinearMap.hasFDerivAt (x := X)).const_add E
  have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h0
  have h2 := (mulLinearMap ℝ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Matrix (Fin k) (Fin m) ℂ →ₗ[ℝ]
    Matrix (Fin k) (Fin m) ℂ).toContinuousBilinearMap.hasFDerivAt_of_bilinear
      (h0.comp X (aff A C)) (aff B D)
  refine (h2.congr_of_eventuallyEq (.of_forall fun Y => ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun H => ?_)
  · exact congrArg (· * (B + of Y * D)) (nonsing_inv_eq_ringInverse _)
  · rw [coe_units_inv, hu]
    show Ring.inverse (A + of X * C) * (of H * D) +
        -((A + of X * C)⁻¹ * (of H * C) * (A + of X * C)⁻¹) * (B + of X * D) =
      (A + of X * C)⁻¹ * (of H * (D - C * ((A + of X * C)⁻¹ * (B + of X * D))))
    rw [← nonsing_inv_eq_ringInverse, Matrix.mul_sub, Matrix.mul_sub, sub_eq_add_neg]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]

lemma gram (h : fromBlocks A B C D * (fromBlocks A B C D)ᴴ = 1)
    (X : Matrix (Fin k) (Fin m) ℂ) :
    (A + X * C) * (A + X * C)ᴴ + (B + X * D) * (B + X * D)ᴴ = 1 + X * Xᴴ := by
  have := congrArg (fun M => M * Mᴴ) (fromCols_mul_fromBlocks 1 X A B C D)
  simp only [Matrix.one_mul, conjTranspose_mul, Matrix.mul_assoc] at this
  rw [← Matrix.mul_assoc (fromBlocks A B C D), h, Matrix.one_mul] at this
  simpa [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows] using this.symm

lemma det_eq (h : fromBlocks A B C D * (fromBlocks A B C D)ᴴ = 1)
    (X : Matrix (Fin k) (Fin m) ℂ) (hP : (A + X * C).det ≠ 0) :
    Complex.normSq (A + X * C).det *
      Complex.normSq (D - C * ((A + X * C)⁻¹ * (B + X * D))).det = 1 := by
  have : Invertible (A + X * C) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hP)
  have e : fromBlocks 1 X 0 1 * fromBlocks A B C D = fromBlocks (A + X * C) (B + X * D) C D := by
    simp [fromBlocks_multiply]
  have e2 := congrArg det e
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks₁₁ (A + X * C), invOf_eq_nonsing_inv, det_one,
    det_one, one_mul, one_mul, Matrix.mul_assoc] at e2
  have h3 := congrArg det h
  rw [det_mul, det_conjTranspose, det_one, Complex.star_def, Complex.mul_conj] at h3
  rw [← map_mul, ← e2]
  exact_mod_cast h3

lemma detJac (h : fromBlocks A B C D * (fromBlocks A B C D)ᴴ = 1)
    (X : Fin k → Fin m → ℂ) (hP : (A + of X * C).det ≠ 0) :
    ENNReal.ofReal |(LinearMap.toContinuousLinearMap
      ((Jac (A + of X * C)⁻¹ (D - C * of (Phi A B C D X))).restrictScalars ℝ)).det| *
      density k m (Phi A B C D X) = density k m X := by
  have hu : IsUnit (A + of X * C).det := isUnit_iff_ne_zero.mpr hP
  have hb : Complex.normSq (D - C * of (Phi A B C D X)).det =
      Complex.normSq (A + of X * C)⁻¹.det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]
    exact (inv_eq_of_mul_eq_one_right (det_eq A B C D h (of X) hP)).symm
  have ha : Complex.normSq (A + of X * C)⁻¹.det ≠ 0 := by
    simp [det_nonsing_inv, hP]
  have hz : (1 + of (Phi A B C D X) * (of (Phi A B C D X))ᴴ).det =
      (1 + of X * (of X)ᴴ).det * (Complex.normSq (A + of X * C)⁻¹.det : ℂ) := by
    have e : 1 + of (Phi A B C D X) * (of (Phi A B C D X))ᴴ =
        (A + of X * C)⁻¹ * (1 + of X * (of X)ᴴ) * (A + of X * C)⁻¹ᴴ := by
      change 1 + (A + of X * C)⁻¹ * (B + of X * D) * ((A + of X * C)⁻¹ * (B + of X * D))ᴴ = _
      conv_rhs => rw [← gram A B C D h (of X), Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, ← conjTranspose_mul,
        nonsing_inv_mul _ hu, conjTranspose_one]
    rw [e, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj, ← Complex.star_def]
    ring
  have hn := pow_nonneg (Complex.normSq_nonneg (A + of X * C)⁻¹.det) (k + m)
  change ENNReal.ofReal |LinearMap.det ((Jac _ _).restrictScalars ℝ)| * _ = _
  unfold density
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_Jac, map_mul, map_pow,
    map_pow, hb, ← pow_add, add_comm m, hz, Complex.re_mul_ofReal, abs_of_nonneg hn,
    ← ENNReal.ofReal_mul hn, mul_pow, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ ha),
    mul_one]

lemma core (h : fromBlocks A B C D * (fromBlocks A B C D)ᴴ = 1)
    (s : Set (Fin k → Fin m → ℂ)) (hs : MeasurableSet s)
    (hsU : ∀ X ∈ s, (A + of X * C).det ≠ 0) :
    (volume.withDensity (density k m)) (Phi A B C D '' s) =
      (volume.withDensity (density k m)) s := by
  have hs' := fun X (hX : X ∈ s) =>
    (hasFDerivAt_Phi A B C D X (hsU X hX)).hasFDerivWithinAt (s := s)
  have hinj : Set.InjOn (Phi A B C D) s := by
    intro X hX X' hX' hXX
    have key : ∀ Z ∈ s, Phi A B C D Z = Phi A B C D X →
        of Z * (D - C * of (Phi A B C D X)) = A * of (Phi A B C D X) - B := by
      intro Z hZ e
      have : (A + of Z * C) * of (Phi A B C D Z) = B + of Z * D :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hsU Z hZ))
      rw [e, Matrix.add_mul, Matrix.mul_assoc] at this
      rw [Matrix.mul_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
    have hS : IsUnit (D - C * of (Phi A B C D X)).det := isUnit_iff_ne_zero.mpr fun h0 =>
      right_ne_zero_of_mul_eq_one (det_eq A B C D h (of X) (hsU X hX))
        (Complex.normSq_eq_zero.mpr h0)
    have := congrArg (· * (D - C * of (Phi A B C D X))⁻¹)
      ((key X hX rfl).trans (key X' hX' hXX.symm).symm)
    simpa [mul_nonsing_inv_cancel_right _ _ hS] using this
  have : (volume : Measure (Fin k → Fin m → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [withDensity_apply _ (measurable_image_of_fderivWithin hs hs' hinj),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hs' hinj, withDensity_apply _ hs]
  exact setLIntegral_congr_fun hs fun X hX => detJac A B C D h X (hsU X hX)

end MO402457
end

theorem OMA.solution : type_of% @OMA.S_mo_402457.main := by
  intro k m g hg s hs hsU
  exact MO402457.core g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂
    (by rw [Matrix.fromBlocks_toBlocks]; exact Matrix.mem_unitaryGroup_iff.mp hg) s hs hsU
