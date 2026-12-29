import OMAReductions.R_fixed_angle_chain_flat_state_connected_R1

-- Step fixed-angle-chain-flat-state-connected.R1.H1
-- Credit: @Zac0dev

/-
# Rigid-motion isotopy between congruent triangles in R^3

Given any two triangles `p, q : Fin 3 → E3` with identical pairwise distances (including collinear
or repeated vertices), we construct a continuous 1-parameter family of affine isometries
`F : ℝ → (E3 →ᵃⁱ[ℝ] E3)` with `F 0 = id` and `F 1 (p i) = q i` for all `i : Fin 3`:
1. Using the 3D cross product `cross u v`, every orthonormal pair `(u, v)` extends to an
   orthonormal basis `(u, v, cross u v)`, giving an explicit 1-parameter planar rotation
   `rot u v θ : E3 ≃ₗᵢ[ℝ] E3` in `span{u, v}` fixing `cross u v`.
2. Any orthonormal pair `(e₀, e₁)` is reached from the standard pair `(std₀, std₁)` by composing
   two explicit planar rotations `R₂(t) ∘ R₁(t)`, yielding a jointly continuous path of linear
   isometries `α : ℝ → (E3 ≃ₗᵢ[ℝ] E3)` with `α 0 = id`, `α 1 std₀ = e₀`, `α 1 std₁ = e₁`, and
   jointly continuous inverse `α(t)⁻¹ = R₁(-t) ∘ R₂(-t)`.
3. Choosing orthonormal pairs `(e₀, e₁)` and `(f₀, f₁)` in which `p 1 - p 0, p 2 - p 0` and
   `q 1 - q 0, q 2 - q 0` have identical coordinates, `γ t = β t ∘ (α t)⁻¹` satisfies
   `γ 0 = id`, `γ 1 (p i - p 0) = q i - q 0`, and `F t x = γ t (x - p 0) + (1 - t) • p 0 + t • q 0`
   is the desired continuous path of affine isometries.
-/

namespace OMA.Proof_fixed_angle_chain_flat_state_connected_R1_H1

open OMA.S_fixed_angle_chain_flat_state_connected Real

open scoped RealInnerProductSpace

private def mkE3 (a b c : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

@[simp] private lemma mkE3_0 (a b c : ℝ) : mkE3 a b c 0 = a := rfl
@[simp] private lemma mkE3_1 (a b c : ℝ) : mkE3 a b c 1 = b := rfl
@[simp] private lemma mkE3_2 (a b c : ℝ) : mkE3 a b c 2 = c := rfl

private def std0 : E3 := mkE3 1 0 0
private def std1 : E3 := mkE3 0 1 0
private def std2 : E3 := mkE3 0 0 1

private lemma inner_eq (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma inner_self_eq_one {u : E3} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma norm_eq_one_of_sq {u : E3} (h : ‖u‖ ^ 2 = 1) : ‖u‖ = 1 := by
  have h0 : 0 ≤ ‖u‖ := norm_nonneg u
  nlinarith

private lemma std0_norm : ‖std0‖ = 1 :=
  norm_eq_one_of_sq (by rw [norm_sq_eq]; simp [std0])

private lemma std1_norm : ‖std1‖ = 1 :=
  norm_eq_one_of_sq (by rw [norm_sq_eq]; simp [std1])

private lemma std2_norm : ‖std2‖ = 1 :=
  norm_eq_one_of_sq (by rw [norm_sq_eq]; simp [std2])

private lemma std0_inner_std1 : ⟪std0, std1⟫ = 0 := by
  rw [inner_eq]; simp [std0, std1]

private def cross (u v : E3) : E3 :=
  mkE3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

private lemma cross_inner_left (u v : E3) : ⟪cross u v, u⟫ = 0 := by
  rw [inner_eq]; simp only [cross, mkE3_0, mkE3_1, mkE3_2]; ring

private lemma cross_inner_right (u v : E3) : ⟪cross u v, v⟫ = 0 := by
  rw [inner_eq]; simp only [cross, mkE3_0, mkE3_1, mkE3_2]; ring

private lemma left_inner_cross (u v : E3) : ⟪u, cross u v⟫ = 0 := by
  rw [real_inner_comm]; exact cross_inner_left u v

private lemma right_inner_cross (u v : E3) : ⟪v, cross u v⟫ = 0 := by
  rw [real_inner_comm]; exact cross_inner_right u v

private lemma norm_cross_sq (u v : E3) :
    ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, inner_eq]
  simp only [cross, mkE3_0, mkE3_1, mkE3_2]
  ring

private lemma norm_cross_eq_one {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ‖cross u v‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [norm_cross_sq, hu, hv, huv]
  ring

private lemma ortho_decomp {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (x : E3) :
    ⟪x, u⟫ • u + ⟪x, v⟫ • v + ⟪x, cross u v⟫ • cross u v = x := by
  let w := cross u v
  have hw : ‖w‖ = 1 := norm_cross_eq_one hu hv huv
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![fun j => u j, fun j => v j, fun j => w j]
  have hMMt : M * M.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M, Matrix.of_apply,
      Fin.sum_univ_three]
    have huu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      have := inner_self_eq_one hu; rw [inner_eq] at this; exact this
    have hvv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      have := inner_self_eq_one hv; rw [inner_eq] at this; exact this
    have hww : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 := by
      have := inner_self_eq_one hw; rw [inner_eq] at this; exact this
    have huv' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
      rw [inner_eq] at huv; exact huv
    have huw' : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
      have := left_inner_cross u v; rw [inner_eq] at this; exact this
    have hvw' : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by
      have := right_inner_cross u v; rw [inner_eq] at this; exact this
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h0 => by
    have h := congrArg Matrix.det hMMt
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  have hMt_eq : M.transpose = M⁻¹ := by
    calc M.transpose = 1 * M.transpose := (Matrix.one_mul _).symm
      _ = (M⁻¹ * M) * M.transpose := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ * (M * M.transpose) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ := by rw [hMMt, Matrix.mul_one]
  have hMtM : M.transpose * M = 1 := by
    rw [hMt_eq, Matrix.nonsing_inv_mul M hdet]
  ext j
  have hc0 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A j 0) hMtM
  have hc1 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A j 1) hMtM
  have hc2 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A j 2) hMtM
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M, Matrix.of_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hc0 hc1 hc2
  change ⟪x, u⟫ * u j + ⟪x, v⟫ * v j + ⟪x, w⟫ * w j = x j
  rw [inner_eq, inner_eq, inner_eq]
  fin_cases j <;> simp at hc0 hc1 hc2 ⊢ <;>
    linear_combination x 0 * hc0 + x 1 * hc1 + x 2 * hc2

private lemma parseval {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (x : E3) :
    ‖x‖ ^ 2 = ⟪x, u⟫ ^ 2 + ⟪x, v⟫ ^ 2 + ⟪x, cross u v⟫ ^ 2 := by
  let w := cross u v
  have hw : ‖w‖ = 1 := norm_cross_eq_one hu hv huv
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have huw : ⟪u, w⟫ = 0 := left_inner_cross u v
  have hwu : ⟪w, u⟫ = 0 := cross_inner_left u v
  have hvw : ⟪v, w⟫ = 0 := right_inner_cross u v
  have hwv : ⟪w, v⟫ = 0 := cross_inner_right u v
  have hdec := ortho_decomp hu hv huv x
  have hsq : ‖x‖ ^ 2 = ⟪⟪x, u⟫ • u + ⟪x, v⟫ • v + ⟪x, w⟫ • w,
      ⟪x, u⟫ • u + ⟪x, v⟫ • v + ⟪x, w⟫ • w⟫ := by
    rw [hdec, real_inner_self_eq_norm_sq]
  rw [hsq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    inner_self_eq_one hu, inner_self_eq_one hv, inner_self_eq_one hw,
    huv, hvu, huw, hwu, hvw, hwv]
  ring

private lemma exists_angle (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos]
    have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hs]
  · push Not at hs
    refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, Real.sin_arccos]
      have h1 : 1 - c ^ 2 = (-s) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq (by linarith)]
      ring

private noncomputable def rotFun (u v : E3) (θ : ℝ) (x : E3) : E3 :=
  (Real.cos θ * ⟪x, u⟫ - Real.sin θ * ⟪x, v⟫) • u +
  (Real.sin θ * ⟪x, u⟫ + Real.cos θ * ⟪x, v⟫) • v +
  ⟪x, cross u v⟫ • cross u v

private lemma rotFun_add_vec (u v : E3) (θ : ℝ) (x y : E3) :
    rotFun u v θ (x + y) = rotFun u v θ x + rotFun u v θ y := by
  simp only [rotFun, inner_add_left]
  module

private lemma rotFun_smul_vec (u v : E3) (θ a : ℝ) (x : E3) :
    rotFun u v θ (a • x) = a • rotFun u v θ x := by
  simp only [rotFun, inner_smul_left, conj_trivial]
  module

private lemma rotFun_zero {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (x : E3) :
    rotFun u v 0 x = x := by
  simp only [rotFun, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  exact ortho_decomp hu hv huv x

private lemma rotFun_inner_u {u v : E3} (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) (x : E3) :
    ⟪rotFun u v θ x, u⟫ = Real.cos θ * ⟪x, u⟫ - Real.sin θ * ⟪x, v⟫ := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [rotFun, inner_add_left, inner_smul_left, conj_trivial,
    inner_self_eq_one hu, hvu, cross_inner_left]
  ring

private lemma rotFun_inner_v {u v : E3} (_hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) (x : E3) :
    ⟪rotFun u v θ x, v⟫ = Real.sin θ * ⟪x, u⟫ + Real.cos θ * ⟪x, v⟫ := by
  simp only [rotFun, inner_add_left, inner_smul_left, conj_trivial,
    inner_self_eq_one hv, huv, cross_inner_right]
  ring

private lemma rotFun_inner_w {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) (x : E3) :
    ⟪rotFun u v θ x, cross u v⟫ = ⟪x, cross u v⟫ := by
  have hw : ‖cross u v‖ = 1 := norm_cross_eq_one hu hv huv
  simp only [rotFun, inner_add_left, inner_smul_left, conj_trivial,
    inner_self_eq_one hw, left_inner_cross, right_inner_cross]
  ring

private lemma rotFun_comp {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ₁ θ₂ : ℝ) (x : E3) :
    rotFun u v θ₁ (rotFun u v θ₂ x) = rotFun u v (θ₁ + θ₂) x := by
  let y := rotFun u v θ₂ x
  have h1 : ⟪y, u⟫ = Real.cos θ₂ * ⟪x, u⟫ - Real.sin θ₂ * ⟪x, v⟫ := rotFun_inner_u hu hv huv θ₂ x
  have h2 : ⟪y, v⟫ = Real.sin θ₂ * ⟪x, u⟫ + Real.cos θ₂ * ⟪x, v⟫ := rotFun_inner_v hu hv huv θ₂ x
  have h3 : ⟪y, cross u v⟫ = ⟪x, cross u v⟫ := rotFun_inner_w hu hv huv θ₂ x
  change rotFun u v θ₁ y = rotFun u v (θ₁ + θ₂) x
  simp only [rotFun, h1, h2, h3]
  congr 1
  · congr 1
    · congr 1
      rw [Real.cos_add, Real.sin_add]
      ring
    · congr 1
      rw [Real.cos_add, Real.sin_add]
      ring

private lemma rotFun_norm {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) (x : E3) :
    ‖rotFun u v θ x‖ = ‖x‖ := by
  have hsq : ‖rotFun u v θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [parseval hu hv huv (rotFun u v θ x), parseval hu hv huv x,
      rotFun_inner_u hu hv huv, rotFun_inner_v hu hv huv, rotFun_inner_w hu hv huv]
    have hsc := Real.cos_sq_add_sin_sq θ
    nlinarith
  have h1 : 0 ≤ ‖rotFun u v θ x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

private lemma rotFun_apply_u {u v : E3} (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) :
    rotFun u v θ u = Real.cos θ • u + Real.sin θ • v := by
  simp only [rotFun, inner_self_eq_one hu, huv, left_inner_cross, mul_one, mul_zero,
    sub_zero, add_zero, zero_smul]

private lemma rotFun_fix_orth {u v z : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hzu : ⟪z, u⟫ = 0) (hzv : ⟪z, v⟫ = 0) (θ : ℝ) :
    rotFun u v θ z = z := by
  have hdec := ortho_decomp hu hv huv z
  rw [hzu, hzv, zero_smul, zero_smul, add_zero, zero_add] at hdec
  simp only [rotFun, hzu, hzv, mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  exact hdec

private lemma continuous_rotFun_apply (u v : E3) (θ : ℝ)
    {X : Type*} [TopologicalSpace X] {t : X → ℝ} {f : X → E3}
    (ht : Continuous t) (hf : Continuous f) :
    Continuous (fun x => rotFun u v (t x * θ) (f x)) := by
  unfold rotFun
  fun_prop

private noncomputable def rot {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotFun u v θ
  map_add' := rotFun_add_vec u v θ
  map_smul' := rotFun_smul_vec u v θ
  invFun := rotFun u v (-θ)
  left_inv x := by rw [rotFun_comp hu hv huv, neg_add_cancel, rotFun_zero hu hv huv]
  right_inv x := by rw [rotFun_comp hu hv huv, add_neg_cancel, rotFun_zero hu hv huv]
  norm_map' := rotFun_norm hu hv huv θ

private lemma rot_apply {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) (x : E3) : rot hu hv huv θ x = rotFun u v θ x := rfl

private lemma rot_symm_apply {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) (x : E3) : (rot hu hv huv θ).symm x = rotFun u v (-θ) x := rfl

private lemma continuous_rot_comp {u1 v1 u2 v2 : E3}
    (hu1 : ‖u1‖ = 1) (hv1 : ‖v1‖ = 1) (h1 : ⟪u1, v1⟫ = 0)
    (hu2 : ‖u2‖ = 1) (hv2 : ‖v2‖ = 1) (h2 : ⟪u2, v2⟫ = 0) (θ1 θ2 : ℝ) :
    Continuous (fun p : ℝ × E3 =>
      ((rot hu1 hv1 h1 (p.1 * θ1)).trans (rot hu2 hv2 h2 (p.1 * θ2))) p.2) ∧
    Continuous (fun p : ℝ × E3 =>
      ((rot hu1 hv1 h1 (p.1 * θ1)).trans (rot hu2 hv2 h2 (p.1 * θ2))).symm p.2) := by
  constructor
  · have hfun : (fun p : ℝ × E3 =>
        ((rot hu1 hv1 h1 (p.1 * θ1)).trans (rot hu2 hv2 h2 (p.1 * θ2))) p.2) =
        fun p : ℝ × E3 => rotFun u2 v2 (p.1 * θ2) (rotFun u1 v1 (p.1 * θ1) p.2) := by
      funext p
      rw [LinearIsometryEquiv.trans_apply, rot_apply, rot_apply]
    rw [hfun]
    exact continuous_rotFun_apply u2 v2 θ2 continuous_fst
      (continuous_rotFun_apply u1 v1 θ1 continuous_fst continuous_snd)
  · have hfun : (fun p : ℝ × E3 =>
        ((rot hu1 hv1 h1 (p.1 * θ1)).trans (rot hu2 hv2 h2 (p.1 * θ2))).symm p.2) =
        fun p : ℝ × E3 => rotFun u1 v1 (p.1 * (-θ1)) (rotFun u2 v2 (p.1 * (-θ2)) p.2) := by
      funext p
      have heq : ((rot hu1 hv1 h1 (p.1 * θ1)).trans (rot hu2 hv2 h2 (p.1 * θ2))).symm p.2 =
          (rot hu1 hv1 h1 (p.1 * θ1)).symm ((rot hu2 hv2 h2 (p.1 * θ2)).symm p.2) := by
        apply ((rot hu1 hv1 h1 (p.1 * θ1)).trans (rot hu2 hv2 h2 (p.1 * θ2))).injective
        rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [heq, rot_symm_apply, rot_symm_apply, mul_neg, mul_neg]
    rw [hfun]
    exact continuous_rotFun_apply u1 v1 (-θ1) continuous_fst
      (continuous_rotFun_apply u2 v2 (-θ2) continuous_fst continuous_snd)

private lemma exists_unit_orth (z : E3) (hz : ‖z‖ = 1) :
    ∃ w : E3, ‖w‖ = 1 ∧ ⟪w, z⟫ = 0 := by
  let c0 := std0 - ⟪std0, z⟫ • z
  let c1 := std1 - ⟪std1, z⟫ • z
  have hc0z : ⟪c0, z⟫ = 0 := by
    simp only [c0, inner_sub_left, inner_smul_left, conj_trivial, inner_self_eq_one hz]
    ring
  have hc1z : ⟪c1, z⟫ = 0 := by
    simp only [c1, inner_sub_left, inner_smul_left, conj_trivial, inner_self_eq_one hz]
    ring
  by_cases h0 : c0 ≠ 0
  · have hn : 0 < ‖c0‖ := norm_pos_iff.mpr h0
    refine ⟨‖c0‖⁻¹ • c0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · rw [inner_smul_left, conj_trivial, hc0z, mul_zero]
  · push Not at h0
    have h1 : c1 ≠ 0 := by
      intro h1
      have hs0 : std0 = ⟪std0, z⟫ • z := sub_eq_zero.mp h0
      have hs1 : std1 = ⟪std1, z⟫ • z := sub_eq_zero.mp h1
      have h01 : ⟪std0, std1⟫ = ⟪std0, z⟫ * ⟪std1, z⟫ := by
        conv_lhs => rw [hs0, hs1]
        rw [inner_smul_left, inner_smul_right, conj_trivial, inner_self_eq_one hz]
        ring
      rw [std0_inner_std1] at h01
      have ha : ⟪std0, z⟫ ^ 2 = 1 := by
        have h := congrArg (fun v : E3 => ‖v‖ ^ 2) hs0
        rw [std0_norm, norm_smul, Real.norm_eq_abs, hz, mul_one, sq_abs] at h
        nlinarith
      have hb : ⟪std1, z⟫ ^ 2 = 1 := by
        have h := congrArg (fun v : E3 => ‖v‖ ^ 2) hs1
        rw [std1_norm, norm_smul, Real.norm_eq_abs, hz, mul_one, sq_abs] at h
        nlinarith
      nlinarith
    have hn : 0 < ‖c1‖ := norm_pos_iff.mpr h1
    refine ⟨‖c1‖⁻¹ • c1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · rw [inner_smul_left, conj_trivial, hc1z, mul_zero]

private lemma exists_rot_std0_to (e0 : E3) (he0 : ‖e0‖ = 1) :
    ∃ (u : E3) (hu : ‖u‖ = 1) (hsu : ⟪std0, u⟫ = 0) (θ : ℝ),
      rot std0_norm hu hsu θ std0 = e0 := by
  let c := ⟪e0, std0⟫
  let w := e0 - c • std0
  have hw0 : ⟪std0, w⟫ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_one std0_norm]
    rw [real_inner_comm e0 std0]
    ring
  have hwsq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_self_eq_one he0, inner_self_eq_one std0_norm]
    rw [real_inner_comm e0 std0]
    ring
  by_cases hw : w = 0
  · have he : e0 = c • std0 := sub_eq_zero.mp hw
    have hc2 : c ^ 2 = 1 := by
      have : ‖w‖ = 0 := by rw [hw, norm_zero]
      nlinarith
    obtain ⟨θ, hcos, hsin⟩ := exists_angle c 0 (by linarith)
    refine ⟨std1, std1_norm, std0_inner_std1, θ, ?_⟩
    change rotFun std0 std1 θ std0 = e0
    rw [rotFun_apply_u std0_norm std1_norm std0_inner_std1, hcos, hsin, zero_smul, add_zero, he]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have hsu : ⟪std0, u⟫ = 0 := by
      simp only [u, inner_smul_right, hw0, mul_zero]
    obtain ⟨θ, hcos, hsin⟩ := exists_angle c ‖w‖ (by linarith)
    refine ⟨u, hu, hsu, θ, ?_⟩
    change rotFun std0 u θ std0 = e0
    rw [rotFun_apply_u std0_norm hu hsu, hcos, hsin]
    simp only [u, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, w]
    abel

private lemma exists_path_to_pair (e0 e1 : E3) (he0 : ‖e0‖ = 1) (he1 : ‖e1‖ = 1)
    (h01 : ⟪e0, e1⟫ = 0) :
    ∃ α : ℝ → (E3 ≃ₗᵢ[ℝ] E3),
      Continuous (fun p : ℝ × E3 => α p.1 p.2) ∧
      Continuous (fun p : ℝ × E3 => (α p.1).symm p.2) ∧
      (∀ x, α 0 x = x) ∧
      α 1 std0 = e0 ∧
      α 1 std1 = e1 := by
  obtain ⟨u, hu, hsu, θ1, hR1⟩ := exists_rot_std0_to e0 he0
  let R1 := fun t : ℝ => rot std0_norm hu hsu (t * θ1)
  have hR1_one : R1 1 std0 = e0 := by simpa [R1] using hR1
  let a1 := R1 1 std1
  let a2 := R1 1 std2
  have ha1 : ‖a1‖ = 1 := by simp [a1, std1_norm]
  have ha2 : ‖a2‖ = 1 := by simp [a2, std2_norm]
  have ha12 : ⟪a1, a2⟫ = 0 := by
    simp only [a1, a2, LinearIsometryEquiv.inner_map_map]
    rw [inner_eq]; simp [std1, std2]
  have he0_a1 : ⟪e0, a1⟫ = 0 := by
    rw [← hR1_one]
    simp only [a1, LinearIsometryEquiv.inner_map_map, std0_inner_std1]
  have he0_a2 : ⟪e0, a2⟫ = 0 := by
    rw [← hR1_one]
    simp only [a2, LinearIsometryEquiv.inner_map_map]
    rw [inner_eq]; simp [std0, std2]
  have he1_cross : ⟪e1, cross a1 a2⟫ = 0 := by
    have hdec := ortho_decomp ha1 ha2 ha12 e0
    rw [he0_a1, he0_a2, zero_smul, zero_smul, add_zero, zero_add] at hdec
    have hc_ne : ⟪e0, cross a1 a2⟫ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hdec
      have : ‖e0‖ = 0 := by rw [← hdec, norm_zero]
      linarith
    have hmul : ⟪e0, cross a1 a2⟫ * ⟪e1, cross a1 a2⟫ = 0 := by
      have h := congrArg (fun v => ⟪e1, v⟫) hdec
      rw [inner_smul_right] at h
      rw [real_inner_comm] at h01
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne
  let c2 := ⟪e1, a1⟫
  let s2 := ⟪e1, a2⟫
  have hcs2 : c2 ^ 2 + s2 ^ 2 = 1 := by
    have hp := parseval ha1 ha2 ha12 e1
    rw [he1, one_pow, he1_cross] at hp
    linarith
  have he1_eq : c2 • a1 + s2 • a2 = e1 := by
    have hdec := ortho_decomp ha1 ha2 ha12 e1
    rw [he1_cross, zero_smul, add_zero] at hdec
    exact hdec
  obtain ⟨θ2, hcos2, hsin2⟩ := exists_angle c2 s2 hcs2
  let R2 := fun t : ℝ => rot ha1 ha2 ha12 (t * θ2)
  have hcont := continuous_rot_comp std0_norm hu hsu ha1 ha2 ha12 θ1 θ2
  refine ⟨fun t => (R1 t).trans (R2 t), hcont.1, hcont.2, ?_, ?_, ?_⟩
  · intro x
    rw [LinearIsometryEquiv.trans_apply]
    have h01 : R1 0 x = x := by
      dsimp only [R1]; rw [rot_apply, zero_mul, rotFun_zero std0_norm hu hsu]
    have h02 : R2 0 x = x := by
      dsimp only [R2]; rw [rot_apply, zero_mul, rotFun_zero ha1 ha2 ha12]
    rw [h01, h02]
  · rw [LinearIsometryEquiv.trans_apply, hR1_one]
    dsimp only [R2]
    rw [rot_apply, one_mul]
    exact rotFun_fix_orth ha1 ha2 ha12 he0_a1 he0_a2 θ2
  · rw [LinearIsometryEquiv.trans_apply]
    change R2 1 a1 = e1
    dsimp only [R2]
    rw [rot_apply, one_mul, rotFun_apply_u ha1 ha2 ha12, hcos2, hsin2]
    exact he1_eq

private lemma exists_frame_match (u1 u2 v1 v2 : E3)
    (h1 : ‖u1‖ = ‖v1‖) (h2 : ‖u2‖ = ‖v2‖) (h12 : ⟪u1, u2⟫ = ⟪v1, v2⟫) :
    ∃ (e0 e1 f0 f1 : E3) (a1 b1 b2 : ℝ),
      ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ ⟪e0, e1⟫ = 0 ∧
      ‖f0‖ = 1 ∧ ‖f1‖ = 1 ∧ ⟪f0, f1⟫ = 0 ∧
      u1 = a1 • e0 ∧ v1 = a1 • f0 ∧
      u2 = b1 • e0 + b2 • e1 ∧ v2 = b1 • f0 + b2 • f1 := by
  by_cases hu1 : u1 = 0
  · have hv1 : v1 = 0 := by
      have : ‖v1‖ = 0 := by rw [← h1, hu1, norm_zero]
      exact norm_eq_zero.mp this
    by_cases hu2 : u2 = 0
    · have hv2 : v2 = 0 := by
        have : ‖v2‖ = 0 := by rw [← h2, hu2, norm_zero]
        exact norm_eq_zero.mp this
      refine ⟨std0, std1, std0, std1, 0, 0, 0, std0_norm, std1_norm, std0_inner_std1,
        std0_norm, std1_norm, std0_inner_std1, ?_, ?_, ?_, ?_⟩ <;> simp [hu1, hv1, hu2, hv2]
    · have hn2 : 0 < ‖u2‖ := norm_pos_iff.mpr hu2
      have hnv2 : 0 < ‖v2‖ := by rwa [← h2]
      let e1 := ‖u2‖⁻¹ • u2
      let f1 := ‖v2‖⁻¹ • v2
      have he1 : ‖e1‖ = 1 := by
        simp only [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn2),
          inv_mul_cancel₀ hn2.ne']
      have hf1 : ‖f1‖ = 1 := by
        simp only [f1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv2),
          inv_mul_cancel₀ hnv2.ne']
      obtain ⟨e0, he0, he01⟩ := exists_unit_orth e1 he1
      obtain ⟨f0, hf0, hf01⟩ := exists_unit_orth f1 hf1
      refine ⟨e0, e1, f0, f1, 0, 0, ‖u2‖, he0, he1, he01, hf0, hf1, hf01, ?_, ?_, ?_, ?_⟩
      · simp [hu1]
      · simp [hv1]
      · simp only [zero_smul, zero_add, e1, smul_smul, mul_inv_cancel₀ hn2.ne', one_smul]
      · simp only [zero_smul, zero_add, f1, h2, smul_smul, mul_inv_cancel₀ hnv2.ne', one_smul]
  · have hn1 : 0 < ‖u1‖ := norm_pos_iff.mpr hu1
    have hnv1 : 0 < ‖v1‖ := by rwa [← h1]
    let e0 := ‖u1‖⁻¹ • u1
    let f0 := ‖v1‖⁻¹ • v1
    have he0 : ‖e0‖ = 1 := by
      simp only [e0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1),
        inv_mul_cancel₀ hn1.ne']
    have hf0 : ‖f0‖ = 1 := by
      simp only [f0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv1),
        inv_mul_cancel₀ hnv1.ne']
    have hu1_eq : u1 = ‖u1‖ • e0 := by
      simp only [e0, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul]
    have hv1_eq : v1 = ‖u1‖ • f0 := by
      simp only [f0, h1, smul_smul, mul_inv_cancel₀ hnv1.ne', one_smul]
    let b1 := ⟪u2, e0⟫
    have hb1 : ⟪v2, f0⟫ = b1 := by
      simp only [b1, e0, f0, inner_smul_right, h1]
      rw [real_inner_comm u1 u2, real_inner_comm v1 v2, h12]
    let u2' := u2 - b1 • e0
    let v2' := v2 - b1 • f0
    have hu2'_orth : ⟪e0, u2'⟫ = 0 := by
      simp only [u2', inner_sub_right, inner_smul_right, inner_self_eq_one he0]
      rw [real_inner_comm u2 e0]
      ring
    have hv2'_orth : ⟪f0, v2'⟫ = 0 := by
      simp only [v2', inner_sub_right, inner_smul_right, inner_self_eq_one hf0]
      rw [real_inner_comm v2 f0, hb1]
      ring
    have hnorm' : ‖u2'‖ = ‖v2'‖ := by
      have hsq1 : ‖u2'‖ ^ 2 = ‖u2‖ ^ 2 - b1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [u2', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, inner_self_eq_one he0, real_inner_self_eq_norm_sq]
        rw [real_inner_comm u2 e0]
        ring
      have hsq2 : ‖v2'‖ ^ 2 = ‖v2‖ ^ 2 - b1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v2', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, inner_self_eq_one hf0, real_inner_self_eq_norm_sq]
        rw [real_inner_comm v2 f0, hb1]
        ring
      rw [h2] at hsq1
      have ha : 0 ≤ ‖u2'‖ := norm_nonneg _
      have hb : 0 ≤ ‖v2'‖ := norm_nonneg _
      nlinarith
    by_cases hu2' : u2' = 0
    · have hv2' : v2' = 0 := by
        have : ‖v2'‖ = 0 := by rw [← hnorm', hu2', norm_zero]
        exact norm_eq_zero.mp this
      obtain ⟨e1, he1, he10⟩ := exists_unit_orth e0 he0
      obtain ⟨f1, hf1, hf10⟩ := exists_unit_orth f0 hf0
      refine ⟨e0, e1, f0, f1, ‖u1‖, b1, 0, he0, he1, by rw [real_inner_comm]; exact he10,
        hf0, hf1, by rw [real_inner_comm]; exact hf10, hu1_eq, hv1_eq, ?_, ?_⟩
      · simp only [zero_smul, add_zero]
        exact sub_eq_zero.mp hu2'
      · simp only [zero_smul, add_zero]
        exact sub_eq_zero.mp hv2'
    · have hn' : 0 < ‖u2'‖ := norm_pos_iff.mpr hu2'
      have hnv' : 0 < ‖v2'‖ := by rwa [← hnorm']
      let e1 := ‖u2'‖⁻¹ • u2'
      let f1 := ‖v2'‖⁻¹ • v2'
      have he1 : ‖e1‖ = 1 := by
        simp only [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'),
          inv_mul_cancel₀ hn'.ne']
      have hf1 : ‖f1‖ = 1 := by
        simp only [f1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv'),
          inv_mul_cancel₀ hnv'.ne']
      have he01 : ⟪e0, e1⟫ = 0 := by simp only [e1, inner_smul_right, hu2'_orth, mul_zero]
      have hf01 : ⟪f0, f1⟫ = 0 := by simp only [f1, inner_smul_right, hv2'_orth, mul_zero]
      refine ⟨e0, e1, f0, f1, ‖u1‖, b1, ‖u2'‖, he0, he1, he01, hf0, hf1, hf01,
        hu1_eq, hv1_eq, ?_, ?_⟩
      · simp only [e1, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul, u2']
        abel
      · simp only [f1, hnorm', smul_smul, mul_inv_cancel₀ hnv'.ne', one_smul, v2']
        abel

theorem main : OMA.R_fixed_angle_chain_flat_state_connected_R1.H1 := by
  intro p q hdist
  let u1 := p 1 - p 0
  let u2 := p 2 - p 0
  let v1 := q 1 - q 0
  let v2 := q 2 - q 0
  have h1 : ‖u1‖ = ‖v1‖ := by
    simpa only [u1, v1, ← dist_eq_norm] using hdist 1 0
  have h2 : ‖u2‖ = ‖v2‖ := by
    simpa only [u2, v2, ← dist_eq_norm] using hdist 2 0
  have h12_norm : ‖u1 - u2‖ = ‖v1 - v2‖ := by
    have hu : u1 - u2 = p 1 - p 2 := by simp [u1, u2]
    have hv : v1 - v2 = q 1 - q 2 := by simp [v1, v2]
    rw [hu, hv, ← dist_eq_norm, ← dist_eq_norm]
    exact hdist 1 2
  have h12 : ⟪u1, u2⟫ = ⟪v1, v2⟫ := by
    have hu := norm_sub_sq_real u1 u2
    have hv := norm_sub_sq_real v1 v2
    rw [h1, h2, h12_norm] at hu
    linarith
  obtain ⟨e0, e1, f0, f1, a1, b1, b2, he0, he1, he01, hf0, hf1, hf01,
    hu1, hv1, hu2, hv2⟩ := exists_frame_match u1 u2 v1 v2 h1 h2 h12
  obtain ⟨α, hα_cont, hα_inv_cont, hα0, hα1_0, hα1_1⟩ := exists_path_to_pair e0 e1 he0 he1 he01
  obtain ⟨β, hβ_cont, _, hβ0, hβ1_0, hβ1_1⟩ := exists_path_to_pair f0 f1 hf0 hf1 hf01
  let γ : ℝ → (E3 ≃ₗᵢ[ℝ] E3) := fun t => (α t).symm.trans (β t)
  have hγ_cont : ∀ x : E3, Continuous (fun t : ℝ => γ t x) := by
    intro x
    have h1 : Continuous (fun t : ℝ => (t, (α t).symm x)) :=
      Continuous.prodMk continuous_id (hα_inv_cont.comp (Continuous.prodMk continuous_id continuous_const))
    exact hβ_cont.comp h1
  have hγ0 : ∀ x : E3, γ 0 x = x := by
    intro x
    have hα0_symm : (α 0).symm x = x := by
      apply (α 0).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hα0]
    change β 0 ((α 0).symm x) = x
    rw [hα0_symm, hβ0]
  have hγ1_e0 : γ 1 e0 = f0 := by
    change β 1 ((α 1).symm e0) = f0
    rw [← hα1_0, LinearIsometryEquiv.symm_apply_apply, hβ1_0]
  have hγ1_e1 : γ 1 e1 = f1 := by
    change β 1 ((α 1).symm e1) = f1
    rw [← hα1_1, LinearIsometryEquiv.symm_apply_apply, hβ1_1]
  have hγ1_u1 : γ 1 u1 = v1 := by
    rw [hu1, hv1, map_smul, hγ1_e0]
  have hγ1_u2 : γ 1 u2 = v2 := by
    rw [hu2, hv2, map_add, map_smul, map_smul, hγ1_e0, hγ1_e1]
  let F : ℝ → (E3 →ᵃⁱ[ℝ] E3) := fun t =>
    (AffineIsometryEquiv.mk'
      (fun x => γ t (x - p 0) + ((1 - t) • p 0 + t • q 0))
      (γ t) (p 0)
      (by intro x; simp [vsub_eq_sub, vadd_eq_add])).toAffineIsometry
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    change Continuous (fun t : ℝ => γ t (x - p 0) + ((1 - t) • p 0 + t • q 0))
    exact (hγ_cont (x - p 0)).add
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  · intro x
    change γ 0 (x - p 0) + ((1 - (0 : ℝ)) • p 0 + (0 : ℝ) • q 0) = x
    rw [hγ0, sub_zero, one_smul, zero_smul, add_zero, sub_add_cancel]
  · intro i
    change γ 1 (p i - p 0) + ((1 - (1 : ℝ)) • p 0 + (1 : ℝ) • q 0) = q i
    rw [sub_self, zero_smul, zero_add, one_smul]
    fin_cases i
    · simp
    · change γ 1 u1 + q 0 = q 1
      rw [hγ1_u1]
      simp [v1]
    · change γ 1 u2 + q 0 = q 2
      rw [hγ1_u2]
      simp [v2]

end OMA.Proof_fixed_angle_chain_flat_state_connected_R1_H1

theorem OMA.solution : OMA.R_fixed_angle_chain_flat_state_connected_R1.H1 :=
  OMA.Proof_fixed_angle_chain_flat_state_connected_R1_H1.main
