import OMAStatements.S_mo_89818_c2

namespace OMA.P_mo_89818_c2
open Matrix Filter Topology OMA.S_mo_89818_c2

variable {n : ℕ}

noncomputable local instance : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra

theorem pow_tendsto (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ z ∈ spectrum ℂ B, ‖z‖ < 1) : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  have h1 : spectralRadius ℂ B < ((1 : NNReal) : ENNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt B (fun z hz => by
      have := h z hz
      exact_mod_cast this)
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
  have hr3 : r < 1 := by exact_mod_cast hr2
  have h2 := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius B).eventually
    (gt_mem_nhds hr1)
  have h3 : ∀ᶠ k : ℕ in atTop, ‖B ^ k‖ ≤ (r : ℝ) ^ k := by
    filter_upwards [h2, eventually_gt_atTop 0] with k hk hk0
    have h4 : ((‖B ^ k‖₊ : ENNReal) ^ (1 / k : ℝ)) ^ (k : ℝ) ≤ (r : ENNReal) ^ (k : ℝ) :=
      ENNReal.rpow_le_rpow hk.le (by positivity)
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one,
      ENNReal.rpow_natCast] at h4
    have h5 : ‖B ^ k‖₊ ≤ r ^ k := by exact_mod_cast h4
    exact_mod_cast h5
  exact squeeze_zero_norm' h3 (tendsto_pow_atTop_nhds_zero_of_lt_one r.2 (by exact_mod_cast hr3))

theorem stable_shift (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) (α : ℝ) (hα : 0 < α) :
    Stable (A - α • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro z hz
  have : z + (α : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff] at hz ⊢
    convert! hz using 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.algebraMap_matrix_apply]; ring
    · simp [Matrix.algebraMap_matrix_apply, hij]
  have h := hA _ this
  simp at h
  linarith

theorem isUnit_one_sub (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) : IsUnit (1 - A) := by
  by_contra h
  have h1 : (1 : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff]
    intro h2
    apply h
    rw [Matrix.isUnit_iff_isUnit_det] at h2 ⊢
    have h3 : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) 1 - A.map (algebraMap ℝ ℂ)
        = (algebraMap ℝ ℂ).mapMatrix (1 - A) := by
      rw [map_sub, map_one, map_one]; rfl
    rw [h3, ← RingHom.map_det] at h2
    simpa using h2
  have := hA _ h1
  norm_num at this

/-- The Cayley transform of `A`. -/
noncomputable def cay (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - A)⁻¹ * (1 + A)

theorem cay_spec (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) :
    (1 - A) * cay A = 1 + A := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub A hA)
  rw [cay, Matrix.mul_nonsing_inv_cancel_left _ _ h]

theorem cay_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) :
    ∀ z ∈ spectrum ℂ ((cay A).map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
  intro z hz
  set M := A.map (algebraMap ℝ ℂ) with hM
  set C := (cay A).map (algebraMap ℝ ℂ) with hC
  have h1 : (1 - M) * C = 1 + M := by
    have := congrArg (algebraMap ℝ ℂ).mapMatrix (cay_spec A hA)
    rw [map_mul, map_sub, map_add, map_one] at this
    exact this
  have h2 : ¬ IsUnit ((z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • M) := by
    intro h
    rw [spectrum.mem_iff] at hz
    apply hz
    have h3 : (1 - M) * (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - C)
        = (z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • M := by
      rw [mul_sub, h1, Algebra.algebraMap_eq_smul_one]
      simp only [mul_smul_comm, mul_one]
      module
    rw [← h3, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at h
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right h
  have hz1 : z + 1 ≠ 0 := by
    intro h0
    apply h2
    have : z - 1 = -2 := by linear_combination h0
    rw [h0, this, zero_smul, sub_zero]
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (IsUnit.mk0 (-2 : ℂ) (by norm_num)).map _
  have h4 : (z - 1) / (z + 1) ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff]
    intro h
    apply h2
    have h5 : (z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • M
        = (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (z + 1)) *
          (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ((z - 1) / (z + 1)) - M) := by
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hz1]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [h5]
    exact ((IsUnit.mk0 _ hz1).map _).mul h
  have h6 := hA _ h4
  rw [Complex.div_re] at h6
  have h7 : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.2 hz1
  rw [← add_div, div_lt_iff₀ h7] at h6
  simp at h6
  have h8 : ‖z‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg z]

theorem cay_pow (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) :
    Tendsto (fun k : ℕ => (cay A) ^ k) atTop (𝓝 0) := by
  have h := pow_tendsto hn _ (cay_spectrum A hA)
  have h2 : ∀ k : ℕ, ((cay A).map (algebraMap ℝ ℂ)) ^ k = ((cay A) ^ k).map (algebraMap ℝ ℂ) := by
    intro k
    exact (map_pow (algebraMap ℝ ℂ).mapMatrix (cay A) k).symm
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h3 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
  have h4 := (Complex.continuous_re.tendsto _).comp h3
  simp only [h2] at h4
  simpa [Function.comp_def] using h4

/-- The transformed forcing term. -/
noncomputable def frc (A Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • ((1 - A)⁻¹ * Q * ((1 - A)⁻¹)ᵀ)

theorem psd_conj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (M : Matrix (Fin n) (Fin n) ℝ) : (M * Q * Mᵀ).PosSemidef := by
  have := hQ.mul_mul_conjTranspose_same M
  simpa using this

theorem frc_psd (A Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) : (frc A Q).PosSemidef :=
  (psd_conj hQ _).smul (by norm_num)

theorem frc_back (A Q : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) :
    (1 - A) * frc A Q * (1 - A)ᵀ = (2 : ℝ) • Q := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub A hA)
  have h1 : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  have h2 : ((1 - A)⁻¹)ᵀ * (1 - A)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, transpose_one]
  calc (1 - A) * frc A Q * (1 - A)ᵀ
      = (2 : ℝ) • (((1 - A) * (1 - A)⁻¹) * Q * (((1 - A)⁻¹)ᵀ * (1 - A)ᵀ)) := by
        simp only [frc, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    _ = _ := by rw [h1, h2, one_mul, mul_one]

theorem stein (A Q X : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) (hX : Lyapunov A Q X) :
    X = frc A Q + cay A * X * (cay A)ᵀ := by
  have h := isUnit_one_sub A hA
  have h' : IsUnit (1 - A)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact h
  apply h.mul_left_cancel
  apply h'.mul_right_cancel
  have e1 : (1 - A) * (frc A Q + cay A * X * (cay A)ᵀ) * (1 - A)ᵀ
      = (1 - A) * frc A Q * (1 - A)ᵀ + ((1 - A) * cay A) * X * ((1 - A) * cay A)ᵀ := by
    rw [transpose_mul]; noncomm_ring
  rw [e1, frc_back A Q hA, cay_spec A hA]
  have e2 : Q = -(A * X + X * Aᵀ) := by
    rw [Lyapunov] at hX
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hX
  rw [e2, two_smul]
  simp only [transpose_sub, transpose_add, transpose_one]
  noncomm_ring

theorem iter (A Q X : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) (hX : Lyapunov A Q X) (k : ℕ) :
    X = (∑ i ∈ Finset.range k, cay A ^ i * frc A Q * (cay A ^ i)ᵀ)
      + cay A ^ k * X * (cay A ^ k)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := stein A Q X hA hX
    have e : cay A ^ k * X * (cay A ^ k)ᵀ = cay A ^ k * frc A Q * (cay A ^ k)ᵀ
        + cay A ^ (k + 1) * X * (cay A ^ (k + 1))ᵀ := by
      conv_lhs => rw [h]
      rw [pow_succ, transpose_mul]
      noncomm_ring
    rw [add_assoc, ← e]
    exact ih

theorem lim_zero (hn : 0 < n) (A X : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) :
    Tendsto (fun k : ℕ => cay A ^ k * X * (cay A ^ k)ᵀ) atTop (𝓝 0) := by
  have h := cay_pow hn A hA
  have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M * X * Mᵀ) := by fun_prop
  have h2 := (h1.tendsto 0).comp h
  simpa [Function.comp_def] using h2

theorem lyap_psd (hn : 0 < n) (A Q X : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A)
    (hQ : Q.PosSemidef) (hX : Lyapunov A Q X) : X.PosSemidef := by
  have hS : ∀ k : ℕ, (X - cay A ^ k * X * (cay A ^ k)ᵀ).PosSemidef := by
    intro k
    have h := iter A Q X hA hX k
    have h1 : X - cay A ^ k * X * (cay A ^ k)ᵀ
        = ∑ i ∈ Finset.range k, cay A ^ i * frc A Q * (cay A ^ i)ᵀ :=
      sub_eq_of_eq_add h
    rw [h1]
    exact Matrix.posSemidef_sum _ (fun i _ => psd_conj (frc_psd A Q hQ) _)
  have hL : Tendsto (fun k : ℕ => X - cay A ^ k * X * (cay A ^ k)ᵀ) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.sub (lim_zero hn A X hA)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => Mᴴ) := by fun_prop
    have h2 := (h1.tendsto X).comp hL
    have h3 : ((fun M : Matrix (Fin n) (Fin n) ℝ => Mᴴ) ∘
        fun k : ℕ => X - cay A ^ k * X * (cay A ^ k)ᵀ)
        = fun k : ℕ => X - cay A ^ k * X * (cay A ^ k)ᵀ := by
      funext k; exact (hS k).1
    rw [h3] at h2
    exact tendsto_nhds_unique h2 hL
  · intro x
    have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => star x ⬝ᵥ (M *ᵥ x)) := by fun_prop
    exact ge_of_tendsto' ((h1.tendsto X).comp hL) (fun k => (hS k).dotProduct_mulVec_nonneg x)

/-- `M Q' Mᵀ` is bounded by a multiple of the solution, uniformly in the forcing term. -/
def Good (A M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X : Matrix (Fin n) (Fin n) ℝ, Q.PosSemidef → Lyapunov A Q X →
    (C • X - M * frc A Q * Mᵀ).PosSemidef

theorem good_pow (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) (k : ℕ) :
    Good A (cay A ^ k) := by
  refine ⟨1, zero_le_one, fun Q X hQ hX => ?_⟩
  have h := iter A Q X hA hX (k + 1)
  rw [Finset.sum_range_succ] at h
  have h1 : (1 : ℝ) • X - cay A ^ k * frc A Q * (cay A ^ k)ᵀ
      = (∑ i ∈ Finset.range k, cay A ^ i * frc A Q * (cay A ^ i)ᵀ)
      + cay A ^ (k + 1) * X * (cay A ^ (k + 1))ᵀ := by
    rw [one_smul]
    conv_lhs => rw [h]
    abel
  rw [h1]
  exact (Matrix.posSemidef_sum _ (fun i _ => psd_conj (frc_psd A Q hQ) _)).add
    (psd_conj (lyap_psd hn A Q X hA hQ hX) _)

theorem good_smul (A M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (h : Good A M) : Good A (c • M) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨c ^ 2 * C, by positivity, fun Q X hQ hX => ?_⟩
  have h1 := (h Q X hQ hX).smul (sq_nonneg c)
  convert! h1 using 1
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, pow_two]

theorem good_add (A M N : Matrix (Fin n) (Fin n) ℝ) (h : Good A M) (h' : Good A N) :
    Good A (M + N) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨2 * C + 2 * D, by positivity, fun Q X hQ hX => ?_⟩
  have h1 := (((h Q X hQ hX).smul (zero_le_two (α := ℝ))).add
    ((h' Q X hQ hX).smul (zero_le_two (α := ℝ)))).add (psd_conj (frc_psd A Q hQ) (M - N))
  convert! h1 using 1
  simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul]
  module

theorem good_poly (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A)
    (p : Polynomial ℝ) : Good A (Polynomial.aeval (cay A) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact good_add A _ _ hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact good_smul A _ c (good_pow hn A hA k)

theorem poly_inv (R S : Matrix (Fin n) (Fin n) ℝ) (h : S * R = 1) :
    ∃ p : Polynomial ℝ, S = Polynomial.aeval R p := by
  have h1 := Matrix.aeval_self_charpoly R
  rw [← Polynomial.divX_mul_X_add R.charpoly] at h1
  have hd : R.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hc : R.charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply hd
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  set a := R.charpoly.coeff 0
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
  have h2 := congrArg (· * S) h1
  have hRS : R * S = 1 := mul_eq_one_comm.1 h
  simp only [add_mul, mul_assoc, hRS, mul_one, zero_mul, ← Algebra.smul_def] at h2
  refine ⟨(-a⁻¹) • R.charpoly.divX, ?_⟩
  rw [map_smul, eq_neg_of_add_eq_zero_left h2, smul_neg, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

theorem good_one_sub (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Stable A) :
    Good A (1 - A) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub A hA)
  have h1 : 1 + cay A = (2 : ℝ) • (1 - A)⁻¹ := by
    have h2 : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ h
    calc 1 + cay A = (1 - A)⁻¹ * (1 - A) + (1 - A)⁻¹ * (1 + A) := by rw [h2, cay]
      _ = _ := by rw [two_smul]; noncomm_ring
  have h3 : ((1 / 2 : ℝ) • (1 - A)) * (1 + cay A) = 1 := by
    rw [h1, smul_mul_assoc, mul_smul_comm, Matrix.mul_nonsing_inv _ h, smul_smul]
    norm_num
  obtain ⟨p, hp⟩ := poly_inv _ _ h3
  have h4 : Polynomial.aeval (cay A) (p.comp (1 + Polynomial.X)) = (1 / 2 : ℝ) • (1 - A) := by
    rw [Polynomial.aeval_comp, hp]
    simp
  have h5 := good_smul A _ 2 (good_poly hn A hA (p.comp (1 + Polynomial.X)))
  rw [h4, smul_smul] at h5
  norm_num at h5
  exact h5

theorem diff_lyap (A Q P Pm : Matrix (Fin n) (Fin n) ℝ) (α c : ℝ) (hP : Lyapunov A Q P)
    (hPm : Lyapunov (A - α • (1 : Matrix (Fin n) (Fin n) ℝ)) Q Pm) :
    Lyapunov A ((2 * α) • Pm - (1 - c) • Q) (c • P - Pm) := by
  unfold Lyapunov at *
  have h1 : A * (c • P - Pm) + (c • P - Pm) * Aᵀ + ((2 * α) • Pm - (1 - c) • Q)
      = c • (A * P + P * Aᵀ + Q) - ((A - α • (1 : Matrix (Fin n) (Fin n) ℝ)) * Pm
        + Pm * (A - α • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ + Q) := by
    simp only [transpose_sub, transpose_smul, transpose_one, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, one_mul, mul_one]
    module
  rw [h1, hP, hPm, smul_zero, sub_zero]

theorem stable_neg (s : ℝ) (hs : 0 < s) :
    Stable ((-s) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro z hz
  have e : ((-s) • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)
      = algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-(s : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, hij]
  rw [e, spectrum.mem_iff, ← map_sub] at hz
  have h0 : z - -(s : ℂ) = 0 := by
    by_contra h
    exact hz ((IsUnit.mk0 _ h).map _)
  have : z = -(s : ℂ) := by linear_combination h0
  rw [this]; simpa using hs

theorem lyap_scalar (s : ℝ) (hs : 0 < s) :
    Lyapunov ((-s) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1
      ((1 / (2 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  unfold Lyapunov
  simp only [transpose_smul, transpose_one, mul_smul_comm, mul_one, smul_smul]
  rw [← add_smul]
  have : 1 / (2 * s) * -s + -s * (1 / (2 * s)) = -1 := by field_simp; norm_num
  rw [this, neg_one_smul, neg_add_cancel]

end OMA.P_mo_89818_c2

open Matrix OMA.S_mo_89818_c2 OMA.P_mo_89818_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_89818_c2.main := by
  intro n hn α hα
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro A Q P Pm hA hQ hP hPm
    have hm := lyap_psd hn _ Q Pm (stable_shift A hA α hα) hQ hPm
    refine lyap_psd hn A _ _ hA ?_ (diff_lyap A Q P Pm α 1 hP hPm)
    rw [sub_self, zero_smul, sub_zero]
    exact hm.smul (by positivity)
  · intro c hc
    by_contra hlt
    rw [not_le] at hlt
    have hd : 0 < 1 - c := by linarith
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ c * α < (1 - c) * s := by
      refine ⟨(|c| * α + 1) / (1 - c), by positivity, ?_⟩
      rw [mul_div_cancel₀ _ hd.ne']
      nlinarith [le_abs_self c]
    have e : (-s) • (1 : Matrix (Fin n) (Fin n) ℝ) - α • (1 : Matrix (Fin n) (Fin n) ℝ)
        = (-(s + α)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by module
    have h := hc ((-s) • 1) 1 ((1 / (2 * s)) • 1) ((1 / (2 * (s + α))) • 1) (stable_neg s hs0)
      Matrix.PosSemidef.one (lyap_scalar s hs0)
      (by rw [e]; exact lyap_scalar (s + α) (by positivity))
    have h1 := h.diag_nonneg (i := ⟨0, hn⟩)
    simp at h1
    have h2 : c * (1 / (2 * s)) - 1 / (2 * (s + α)) = (c * α - (1 - c) * s) / (2 * s * (s + α)) := by
      field_simp; ring
    have h3 : (c * α - (1 - c) * s) / (2 * s * (s + α)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [← h2] at h3
    have h4 : c * (1 / (2 * s)) - 1 / (2 * (s + α)) = c * (s⁻¹ * 2⁻¹) - (s + α)⁻¹ * 2⁻¹ := by
      field_simp
    linarith
  · intro A hA
    have hA' := stable_shift A hA α hα
    obtain ⟨C, hC, h⟩ := good_one_sub hn _ hA'
    refine ⟨1 - 4 * α / (C + 1), by
      have : 0 < 4 * α / (C + 1) := by positivity
      linarith, fun Q P Pm hQ hP hPm => ?_⟩
    have hm := lyap_psd hn _ Q Pm hA' hQ hPm
    refine lyap_psd hn A _ _ hA ?_ (diff_lyap A Q P Pm α _ hP hPm)
    have h1 := h Q Pm hQ hPm
    rw [frc_back _ Q hA'] at h1
    have h2 := (hm.add h1).smul (show 0 ≤ 2 * α / (C + 1) by positivity)
    convert! h2 using 1
    have hC1 : C + 1 ≠ 0 := by positivity
    have e1 : (2 * α) • Pm = (2 * α / (C + 1)) • ((C + 1) • Pm) := by
      rw [smul_smul, div_mul_cancel₀ _ hC1]
    rw [e1]
    module
