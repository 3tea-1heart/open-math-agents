import OMAStatements.S_chen_biharmonic_submanifold_conjecture

-- Reduction chen-biharmonic-submanifold-conjecture.R1
-- Credit: @HenryHe520

/- Chen's conjecture from two local spectral estimates in high dimension.

   The core argument uses independent Cartesian powers, including the
   induced metric, its inverse, the density, and both applications of the
   Laplace-Beltrami operator. The same coordinate cube bounds hold for
   every power, while one eigenvector produces a family of dimension
   proportional to that of the power. In the second estimate we pair
   factors to create directions tangent to a regular level of |T|.

   The geometric computations are pointwise on open charts. In particular,
   there is no completeness assumption or use of a global extremum.
-/

namespace OMA.R_chen_biharmonic_submanifold_conjecture_R1

open OMA.S_chen_biharmonic_submanifold_conjecture
open Set Filter Topology Matrix

/- Use D = dF, T = Δ_g F, R = dT. In the coordinates of the chart the
   ball for the sup norm is a cube. The estimates have fixed constants
   throughout this cube, independently of both dimensions.

   H1 bounds the multiplicity of a single positive eigenvalue of the form
   C(u,v) = D u · R v relative to g. Its sign is opposite to that of
   the shape operator in the tension direction. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ L : ℕ,
    ∀ m n : ℕ, 1 ≤ m → L ≤ m → m + 2 ≤ n → n ≤ a * m →
    ∀ (x : Fin m → ℝ) (F : (Fin m → ℝ) → (Fin n → ℝ)),
    let U := Metric.ball x (a : ℝ)⁻¹
    let T := laplaceBeltramiVec F F
    let D := fderiv ℝ F
    let R := fderiv ℝ T
    ContDiffOn ℝ (⊤ : ℕ∞) F U →
    (∀ y ∈ U, (inducedMetric F y).det ≠ 0) →
    (∀ y ∈ U, laplaceBeltramiVec F T y = 0) →
    (∀ y ∈ U, (m : ℝ) ≤ (a : ℝ) * (T y ⬝ᵥ T y) ∧
      T y ⬝ᵥ T y ≤ (a : ℝ) * m ∧
      ∀ w, w ⬝ᵥ w ≤ (a : ℝ) * (D y w ⬝ᵥ D y w) ∧
        D y w ⬝ᵥ D y w ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        R y w ⬝ᵥ R y w ≤ (a : ℝ) * (w ⬝ᵥ w)) →
    ∀ c : ℝ, 1 ≤ (a : ℝ) * c →
    ∀ (r : ℕ) (X : Fin r → Fin m → ℝ),
    (∀ i w, D x w ⬝ᵥ R x (X i) = c * (D x w ⬝ᵥ D x (X i))) →
    (∀ i j, D x (X i) ⬝ᵥ D x (X j) = if i = j then 1 else 0) →
    a * r ≤ m

/- H2 concerns charts with C nonpositive everywhere. Inside one eigenspace
   and tangent to a regular level of the tension length, it bounds the
   dimension on which the transverse normal derivative is a similarity
   with scale bounded away from zero. The vector R v - c D v is normal. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ L : ℕ,
    ∀ m n : ℕ, 1 ≤ m → L ≤ m → m + 2 ≤ n → n ≤ a * m →
    ∀ (x : Fin m → ℝ) (F : (Fin m → ℝ) → (Fin n → ℝ)),
    let U := Metric.ball x (a : ℝ)⁻¹
    let T := laplaceBeltramiVec F F
    let D := fderiv ℝ F
    let R := fderiv ℝ T
    ContDiffOn ℝ (⊤ : ℕ∞) F U →
    (∀ y ∈ U, (inducedMetric F y).det ≠ 0) →
    (∀ y ∈ U, laplaceBeltramiVec F T y = 0) →
    (∀ y ∈ U, (m : ℝ) ≤ (a : ℝ) * (T y ⬝ᵥ T y) ∧
      T y ⬝ᵥ T y ≤ (a : ℝ) * m ∧
      ∀ w, w ⬝ᵥ w ≤ (a : ℝ) * (D y w ⬝ᵥ D y w) ∧
        D y w ⬝ᵥ D y w ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        R y w ⬝ᵥ R y w ≤ (a : ℝ) * (w ⬝ᵥ w)) →
    (∀ y ∈ U, ∀ w, D y w ⬝ᵥ R y w ≤ 0) →
    (∃ w, R x w ⬝ᵥ T x ≠ 0) →
    ∀ c q : ℝ, c ≤ 0 → 1 ≤ (a : ℝ) * q →
    ∀ (r : ℕ) (X : Fin r → Fin m → ℝ),
    (∀ i w, D x w ⬝ᵥ R x (X i) = c * (D x w ⬝ᵥ D x (X i))) →
    (∀ i j, D x (X i) ⬝ᵥ D x (X j) = if i = j then 1 else 0) →
    (∀ i, R x (X i) ⬝ᵥ T x = 0) →
    (∀ i j, (R x (X i) - c • D x (X i)) ⬝ᵥ
      (R x (X j) - c • D x (X j)) = if i = j then q else 0) →
    a * r ≤ m

/- Smoothness of all coefficients is needed because the operator uses total
   Frechet derivatives. Everything below is local at an interior point. -/
section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)} {φ : (Fin m → ℝ) → ℝ}

lemma metric_det_nonneg (F : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    0 ≤ (inducedMetric F x).det := by
  let A : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i k => fderiv ℝ F x (Pi.single i 1) k
  have he : inducedMetric F x = A * Aᴴ := by
    ext i j
    simp [inducedMetric, Matrix.mul_apply, A]
  rw [he]
  exact (Matrix.posSemidef_self_mul_conjTranspose A).det_nonneg

lemma volume_ne (h : (inducedMetric F x).det ≠ 0) :
    Real.sqrt (inducedMetric F x).det ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (metric_det_nonneg F x) (Ne.symm h))

lemma smooth_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (i : Fin m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ f y (Pi.single i 1)) x := by
  exact (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

lemma smooth_metric (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (i j : Fin m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => inducedMetric F y i j) x := by
  unfold inducedMetric
  exact ContDiffAt.sum fun k _ =>
    (contDiffAt_pi.mp (smooth_partial h i) k).mul (contDiffAt_pi.mp (smooth_partial h j) k)

lemma smooth_det {A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i j) x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

lemma smooth_volume (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Real.sqrt (inducedMetric F y).det) x :=
  (smooth_det (smooth_metric h)).sqrt hd

lemma smooth_inverse (h : ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hd : (inducedMetric F x).det ≠ 0) (i j : Fin m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (inducedMetric F y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smooth_det (smooth_metric h)).inv hd).mul (smooth_det ?_)
  intro a b
  simp only [Matrix.updateRow_apply]
  by_cases e : a = j
  · simp only [if_pos e]
    exact contDiffAt_const
  · simp only [if_neg e]
    exact smooth_metric h a b

lemma smooth_flux (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0)
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) (i : Fin m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ φ y (Pi.single j 1)) x :=
  (smooth_volume h hd).mul (ContDiffAt.sum fun j _ =>
    (smooth_inverse h hd i j).mul (smooth_partial hφ j))

lemma smooth_laplace (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0)
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (laplaceBeltrami F φ) x := by
  unfold laplaceBeltrami
  exact (contDiffAt_const.div (smooth_volume h hd) (volume_ne hd)).mul
    (ContDiffAt.sum fun i _ => smooth_partial (smooth_flux h hd hφ i) i)

lemma smooth_tension (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (laplaceBeltramiVec F F) x :=
  contDiffAt_pi.mpr fun k => smooth_laplace h hd (contDiffAt_pi.mp h k)

lemma laplace_local {ψ : (Fin m → ℝ) → ℝ} (he : φ =ᶠ[𝓝 x] ψ) :
    laplaceBeltrami F φ x = laplaceBeltrami F ψ x := by
  unfold laplaceBeltrami
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  simp only [hy]
end

/- Directional product rules and the variation of the volume density. -/
section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)} {φ : (Fin m → ℝ) → ℝ}

lemma derivative_sum {ι : Type} [Fintype ι] (A : ι → (Fin m → ℝ) → ℝ)
    (h : ∀ i, DifferentiableAt ℝ (A i) x) (v : Fin m → ℝ) :
    fderiv ℝ (fun y => ∑ i, A i y) x v = ∑ i, fderiv ℝ (A i) x v := by
  rw [fderiv_fun_sum (fun i _ => h i), _root_.sum_apply]

lemma derivative_mul {a b : (Fin m → ℝ) → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : Fin m → ℝ) :
    fderiv ℝ (fun y => a y * b y) x v =
      a x * fderiv ℝ b x v + b x * fderiv ℝ a x v := by
  rw [fderiv_fun_mul ha hb]
  rfl

lemma derivative_component (h : DifferentiableAt ℝ F x) (v : Fin m → ℝ) (k : Fin n) :
    fderiv ℝ (fun y => F y k) x v = fderiv ℝ F x v k := by
  exact DFunLike.congr_fun (((hasFDerivAt_apply k (F x)).comp x h.hasFDerivAt).fderiv) v

lemma smooth_velocity (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (i : Fin m) (k : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ F y (Pi.single i 1) k) x :=
  contDiffAt_pi.mp (smooth_partial h i) k

lemma mixed_partials (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (i j : Fin m) (k : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1) k) x (Pi.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j 1) k) x (Pi.single i 1) := by
  have hD := (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  rw [derivative_component ((smooth_partial h i).differentiableAt (by simp)),
    derivative_component ((smooth_partial h j).differentiableAt (by simp))]
  have he := (h.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq (Pi.single j 1) (Pi.single i 1)
  simp [fderiv_clm_apply hD (differentiableAt_const _), he]

lemma metric_symm (F : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    (inducedMetric F x).IsSymm := by
  ext i j
  simp [inducedMetric, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/mo-395730.lean#L95-L117 (via LTS Wiki)
-- Adapted to Frechet derivatives with rows as the multilinear variables.
lemma derivative_det {A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (v : Fin m → ℝ) :
    fderiv ℝ (fun y => (A y).det) x v =
      ∑ i, ∑ j, fderiv ℝ (fun y => A y i j) x v * (A x).adjugate j i := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin m → ℝ) ℝ :=
    { Matrix.detRowAlternating.toMultilinearMap with cont := continuous_id.matrix_det }
  let L := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    fderiv ℝ (fun y => A y i j) x
  have ha : HasFDerivAt (fun y i j => A y i j) L x :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => (h i j).hasFDerivAt
  have he := (T.hasFDerivAt (fun i j => A x i j)).comp x ha
  have hdet : HasFDerivAt (fun y => (A y).det) ((T.linearDeriv (fun i j => A x i j)).comp L) x :=
    he
  rw [hdet.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ((A x).updateRow i (L v i)).det = _
  rw [Matrix.det_eq_sum_mul_adjugate_row _ i]
  simp only [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]
  rfl

lemma metric_derivative (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (i j : Fin m) (v : Fin m → ℝ) :
    fderiv ℝ (fun y => inducedMetric F y i j) x v =
      (∑ k, fderiv ℝ F x (Pi.single i 1) k *
        fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j 1) k) x v) +
      ∑ k, fderiv ℝ F x (Pi.single j 1) k *
        fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1) k) x v := by
  have hv := fun a k => (smooth_velocity h a k).differentiableAt (by simp)
  unfold inducedMetric
  rw [derivative_sum _ (fun k => (hv i k).fun_mul (hv j k)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => derivative_mul (hv i k) (hv j k) v

lemma determinant_variation (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0)
    (v : Fin m → ℝ) :
    fderiv ℝ (fun y => (inducedMetric F y).det) x v =
      (inducedMetric F x).det * ∑ i, ∑ j, (inducedMetric F x)⁻¹ i j *
        fderiv ℝ (fun y => inducedMetric F y i j) x v := by
  rw [derivative_det (A := inducedMetric F) (fun i j => (smooth_metric h i j).differentiableAt (by simp)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(metric_symm F x).inv.apply j i, Matrix.inv_def, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv]
  field_simp
end

section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {P : (Fin m → ℝ) → Fin m → Fin n → ℝ}

lemma contract_flux (I : Matrix (Fin m) (Fin m) ℝ) (A B : Fin m → Fin n → ℝ) (a : ℝ) :
    (∑ i, ∑ k, (a * ∑ j, I i j * A j k) * B i k) =
      a * ∑ i, ∑ j, I i j * ∑ k, A j k * B i k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma contract_symm (I : Matrix (Fin m) (Fin m) ℝ) (h : I.IsSymm)
    (C : Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, I i j * (C i j + C j i)) = 2 * ∑ i, ∑ j, I i j * C j i := by
  simp only [mul_add, Finset.sum_add_distrib, two_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.apply]

lemma density_derivative (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0)
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ F y (Pi.single j 1) k)
    (v : Fin m → ℝ) :
    fderiv ℝ (fun y => Real.sqrt (inducedMetric F y).det) x v =
      ∑ i, ∑ k, P x i k * fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1) k) x v := by
  let ρ := fun y => Real.sqrt (inducedMetric F y).det
  have hs : DifferentiableAt ℝ ρ x := (smooth_volume h hd).differentiableAt (by simp)
  have hsquare : (fun y => ρ y * ρ y) = (fun y => (inducedMetric F y).det) :=
    funext fun y => Real.mul_self_sqrt (metric_det_nonneg F y)
  have he := derivative_mul hs hs v
  rw [hsquare, determinant_variation h hd] at he
  let A := fun (i : Fin m) => fderiv ℝ F x (Pi.single i 1)
  let B := fun (i : Fin m) (k : Fin n) =>
    fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1) k) x v
  have hsum := contract_symm _ (metric_symm F x).inv (fun i j => ∑ k, A i k * B j k)
  simp only [metric_derivative h] at he
  unfold A B at hsum
  rw [hsum] at he
  have hdens : (inducedMetric F x).det = ρ x * ρ x := (congrFun hsquare x).symm
  rw [hdens] at he
  simp only [hP]
  rw [contract_flux (inducedMetric F x)⁻¹ A B (ρ x)]
  apply mul_left_cancel₀ (show 2 * ρ x ≠ 0 from mul_ne_zero (by norm_num) (volume_ne hd))
  unfold A B ρ at *
  linarith only [he]

lemma contract_metric (hd : (inducedMetric F x).det ≠ 0)
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ F y (Pi.single j 1) k) (i l : Fin m) :
    (∑ k, P x i k * fderiv ℝ F x (Pi.single l 1) k) =
      Real.sqrt (inducedMetric F x).det * (if i = l then 1 else 0) := by
  have he := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A i l)
    (Matrix.nonsing_inv_mul (inducedMetric F x) (isUnit_iff_ne_zero.mpr hd))
  simp only [Matrix.mul_apply, Matrix.one_apply] at he
  simp only [hP, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [← he]
  simp only [inducedMetric, Finset.mul_sum]
  rw [Finset.sum_comm]
end

/- A weak form of integration by parts at a point. No integration,
   boundary condition or maximum principle is used. -/
section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}
    {W : (Fin m → ℝ) → (Fin n → ℝ)}
    {P : (Fin m → ℝ) → Fin m → Fin n → ℝ}

lemma flux_differentiable (h : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hd : (inducedMetric F x).det ≠ 0)
    (hw : ContDiffAt ℝ (⊤ : ℕ∞) W x)
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ W y (Pi.single j 1) k)
    (i : Fin m) (k : Fin n) :
    DifferentiableAt ℝ (fun y => P y i k) x := by
  simp only [hP]
  exact ((smooth_volume h hd).mul (ContDiffAt.sum fun j _ =>
    (smooth_inverse h hd i j).mul (smooth_velocity hw j k))).differentiableAt (by simp)

lemma divergence_eq (hU : IsOpen U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W U) (hu : x ∈ U)
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ W y (Pi.single j 1) k)
    (k : Fin n) :
    (∑ i, fderiv ℝ (fun y => P y i k) x (Pi.single i 1)) =
      Real.sqrt (inducedMetric F x).det * laplaceBeltramiVec F W x k := by
  unfold laplaceBeltramiVec laplaceBeltrami
  rw [← mul_assoc, mul_one_div_cancel (volume_ne (hD x hu)), one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hu] with y hy
  have hw := (hW.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  simp only [hP, derivative_component hw]

lemma div_pair {A B : (Fin m → ℝ) → Fin n → ℝ}
    (ha : ∀ k, DifferentiableAt ℝ (fun y => A y k) x)
    (hb : ∀ k, DifferentiableAt ℝ (fun y => B y k) x)
    (v : Fin m → ℝ) :
    fderiv ℝ (fun y => ∑ k, A y k * B y k) x v =
      (∑ k, A x k * fderiv ℝ (fun y => B y k) x v) +
      ∑ k, B x k * fderiv ℝ (fun y => A y k) x v := by
  rw [derivative_sum _ (fun k => (ha k).fun_mul (hb k)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => derivative_mul (ha k) (hb k) v

lemma flux_tangent_derivative (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hu : x ∈ U)
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ F y (Pi.single j 1) k)
    (i l : Fin m) :
    (∑ k, P x i k * fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1) k) x (Pi.single l 1)) +
      (∑ k, fderiv ℝ F x (Pi.single l 1) k *
        fderiv ℝ (fun y => P y i k) x (Pi.single i 1)) =
      if i = l then fderiv ℝ (fun y => Real.sqrt (inducedMetric F y).det) x (Pi.single l 1) else 0 := by
  have h := hF.contDiffAt (hU.mem_nhds hu)
  have he : (fun y => ∑ k, P y i k * fderiv ℝ F y (Pi.single l 1) k) =ᶠ[𝓝 x]
      fun y => Real.sqrt (inducedMetric F y).det * (if i = l then 1 else 0) :=
    by
      filter_upwards [hU.mem_nhds hu] with y hy
      exact contract_metric (hD y hy) hP i l
  have de := div_pair (A := fun y => P y i) (B := fun y => fderiv ℝ F y (Pi.single l 1))
    (flux_differentiable h (hD x hu) h hP i)
    (fun k => (smooth_velocity h l k).differentiableAt (by simp)) (Pi.single i 1)
  simp only [mixed_partials h l i] at de
  rw [← de, he.fderiv_eq]
  by_cases hi : i = l
  · subst i
    simp
  · simp [hi]

lemma tension_normal_basis (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hu : x ∈ U) (l : Fin m) :
    (∑ k, fderiv ℝ F x (Pi.single l 1) k * laplaceBeltramiVec F F x k) = 0 := by
  let P := (fun y (i : Fin m) (k : Fin n) => Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ F y (Pi.single j 1) k)
  have hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ F y (Pi.single j 1) k :=
    fun _ _ _ => rfl
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => flux_tangent_derivative hU hF hD hu hP i l)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ l),
    density_derivative (hF.contDiffAt (hU.mem_nhds hu)) (hD x hu) hP] at he
  have hzero := add_left_cancel (he.trans (add_zero _).symm)
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, divergence_eq hU hD hF hu hP] at hzero
  apply mul_left_cancel₀ (volume_ne (hD x hu))
  rw [mul_zero, Finset.mul_sum]
  simpa only [mul_left_comm (Real.sqrt (inducedMetric F x).det)] using hzero

lemma tension_normal (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hu : x ∈ U) (v : Fin m → ℝ) :
    (∑ k, fderiv ℝ F x v k * laplaceBeltramiVec F F x k) = 0 := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => arg 2; ext k; lhs; lhs; rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, tension_normal_basis hU hF hD hu, mul_zero, Finset.sum_const_zero]
end

/- Divergence of the pairing of a vector field T with the differential
   of another field W. We will use this with W equal to F and to T. -/
section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {T W : (Fin m → ℝ) → (Fin n → ℝ)}
    {P : (Fin m → ℝ) → Fin m → Fin n → ℝ}

lemma flux_pair_zero
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ W y (Pi.single j 1) k)
    (hO : ∀ i : Fin m, (∑ k, fderiv ℝ W x (Pi.single i 1) k * T x k) = 0)
    (i : Fin m) : (∑ k, P x i k * T x k) = 0 := by
  simp only [hP, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hO, mul_zero, Finset.sum_const_zero]

lemma flux_pair_rule (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W U) (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U) (hu : x ∈ U)
    (hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ W y (Pi.single j 1) k)
    (hO : ∀ y ∈ U, ∀ i : Fin m,
      (∑ k, fderiv ℝ W y (Pi.single i 1) k * T y k) = 0) (i : Fin m) :
    (∑ k, P x i k * fderiv ℝ T x (Pi.single i 1) k) +
      (∑ k, T x k * fderiv ℝ (fun y => P y i k) x (Pi.single i 1)) = 0 := by
  have ht := hT.contDiffAt (hU.mem_nhds hu)
  have he : (fun y => ∑ k, P y i k * T y k) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hu] with y hy
    exact flux_pair_zero hP (hO y hy) i
  have hd := div_pair (A := fun y => P y i) (B := T)
    (flux_differentiable (hF.contDiffAt (hU.mem_nhds hu)) (hD _ hu)
      (hW.contDiffAt (hU.mem_nhds hu)) hP i)
    (fun k => (contDiffAt_pi.mp ht k).differentiableAt (by simp)) (Pi.single i 1)
  rw [he.fderiv_eq, fderiv_const_apply, _root_.zero_apply] at hd
  simp only [derivative_component (ht.differentiableAt (by simp))] at hd
  exact hd.symm

lemma pairing_identity (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W U) (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U) (hu : x ∈ U)
    (hO : ∀ y ∈ U, ∀ i : Fin m,
      (∑ k, fderiv ℝ W y (Pi.single i 1) k * T y k) = 0) :
    (∑ i, ∑ j, (inducedMetric F x)⁻¹ i j *
      (∑ k, fderiv ℝ W x (Pi.single j 1) k * fderiv ℝ T x (Pi.single i 1) k)) +
      (∑ k, T x k * laplaceBeltramiVec F W x k) = 0 := by
  let P := (fun y (i : Fin m) (k : Fin n) => Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ W y (Pi.single j 1) k)
  have hP : ∀ y i k, P y i k = Real.sqrt (inducedMetric F y).det *
      ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ W y (Pi.single j 1) k :=
    fun _ _ _ => rfl
  have hp := Finset.sum_eq_zero (s := Finset.univ)
    (fun i _ => flux_pair_rule hU hF hD hW hT hu hP hO i)
  rw [Finset.sum_add_distrib] at hp
  have ha : (∑ i, ∑ k, P x i k * fderiv ℝ T x (Pi.single i 1) k) =
      Real.sqrt (inducedMetric F x).det * (∑ i, ∑ j, (inducedMetric F x)⁻¹ i j *
      (∑ k, fderiv ℝ W x (Pi.single j 1) k * fderiv ℝ T x (Pi.single i 1) k)) :=
    contract_flux _ (fun j => fderiv ℝ W x (Pi.single j 1))
      (fun i => fderiv ℝ T x (Pi.single i 1)) _
  have hb : (∑ i, ∑ k, T x k * fderiv ℝ (fun y => P y i k) x (Pi.single i 1)) =
      Real.sqrt (inducedMetric F x).det * (∑ k, T x k * laplaceBeltramiVec F W x k) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, divergence_eq hU hD hW hu hP]
    rw [Finset.mul_sum (s := Finset.univ)]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  rw [ha, hb, ← mul_add] at hp
  exact (mul_eq_zero.mp hp).resolve_left (volume_ne (hD _ hu))

lemma inverse_pos_def (hd : (inducedMetric F x).det ≠ 0) : (inducedMetric F x)⁻¹.PosDef := by
  let A : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i k => fderiv ℝ F x (Pi.single i 1) k
  have he : inducedMetric F x = A * Aᴴ := by
    ext i j
    simp [inducedMetric, Matrix.mul_apply, A]
  have h : (inducedMetric F x).PosSemidef := he.symm ▸ Matrix.posSemidef_self_mul_conjTranspose A
  exact (h.posDef_iff_det_ne_zero.mpr hd).inv

lemma contraction_eq_zero {I : Matrix (Fin m) (Fin m) ℝ} (hI : I.PosDef)
    (A : Fin m → Fin n → ℝ)
    (h : (∑ i, ∑ j, I i j * ∑ k, A j k * A i k) = 0) :
    ∀ i k, A i k = 0 := by
  let b := fun (k : Fin n) (i : Fin m) => A i k
  have he : (∑ k, star (b k) ⬝ᵥ (I *ᵥ b k)) = 0 := by
    rw [← h]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, b, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  intro i k
  have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
    hI.posSemidef.dotProduct_mulVec_nonneg (b t))).mp he k (Finset.mem_univ k)
  have hb : b k = 0 := by
    by_contra hne
    exact (hI.dotProduct_mulVec_pos hne).ne' hn
  exact congrFun hb i
end

section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

lemma norm_square_pos {w : Fin n → ℝ} (hw : w ≠ 0) : 0 < ∑ k, (w k)^2 := by
  by_contra! h
  apply hw
  have he : (∑ k, (w k)^2) = 0 :=
    le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
  ext k
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (w i))).mp he k (Finset.mem_univ k))

lemma tension_smooth_on (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (laplaceBeltramiVec F F) U :=
  fun y hy => (smooth_tension (hF.contDiffAt (hU.mem_nhds hy)) (hD y hy)).contDiffWithinAt

lemma shape_trace (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U) :
    (∑ i, ∑ j, (inducedMetric F x)⁻¹ i j *
      ∑ k, fderiv ℝ F x (Pi.single j 1) k *
        fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single i 1) k) +
      (∑ k, (laplaceBeltramiVec F F x k) ^ 2) = 0 := by
  simp only [sq]
  exact pairing_identity hU hF hD hF (tension_smooth_on hU hF hD) hu
    (fun _ hy i => tension_normal_basis hU hF hD hy i)

lemma tension_energy_zero (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U)
    (he : (∑ i, ∑ j, (inducedMetric F x)⁻¹ i j *
      ∑ k, fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single j 1) k *
        fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single i 1) k) = 0) :
    laplaceBeltramiVec F F x = 0 := by
  have h0 := contraction_eq_zero (inverse_pos_def (hD x hu))
    (fun i => fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single i 1)) he
  have ht := shape_trace hU hF hD hu
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add] at ht
  by_contra hne
  exact (norm_square_pos hne).ne' ht

/- A nonminimal example must have a point of genuine radial variation.
   This implication needs no completeness or attainment of an extremum. -/
lemma stationary_minimal (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ z ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) z = 0)
    (hO : ∀ y ∈ U, ∀ v : Fin m → ℝ,
      (∑ k, fderiv ℝ (laplaceBeltramiVec F F) y v k * laplaceBeltramiVec F F y k) = 0) :
    ∀ y ∈ U, laplaceBeltramiVec F F y = 0 := by
  intro y hy
  have ht := tension_smooth_on hU hF hD
  have he := pairing_identity hU hF hD ht ht hy (fun z hz i => hO z hz (Pi.single i 1))
  apply tension_energy_zero hU hF hD hy
  simpa only [hB y hy, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using he

lemma radial_witness (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ z ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) z = 0)
    (hne : ¬ ∀ y ∈ U, laplaceBeltramiVec F F y = 0) :
    ∃ y ∈ U, ∃ v : Fin m → ℝ,
      (∑ k, fderiv ℝ (laplaceBeltramiVec F F) y v k * laplaceBeltramiVec F F y k) ≠ 0 := by
  by_contra! h
  exact hne (stationary_minimal hU hF hD hB h)
end

/- Generalized eigenvectors with the first fundamental form as metric.
   The analytic statements use the usual coordinates throughout. -/
section
variable {m n : ℕ}

lemma metric_spectrum (A B : Matrix (Fin m) (Fin m) ℝ) (ha : A.PosDef) (hb : B.IsSymm) :
    ∃ (V : Module.Basis (Fin m) ℝ (Fin m → ℝ)) (c : Fin m → ℝ),
      (∀ i, B *ᵥ V i = c i • (A *ᵥ V i)) ∧
      ∀ i j, V i ⬝ᵥ (A *ᵥ V j) = if i = j then 1 else 0 := by
  let _ : NormedAddCommGroup (Fin m → ℝ) := A.toNormedAddCommGroup ha
  let _ : SeminormedAddCommGroup (Fin m → ℝ) := A.toSeminormedAddCommGroup ha.posSemidef
  let _ : InnerProductSpace ℝ (Fin m → ℝ) := A.toInnerProductSpace ha.posSemidef
  let L := (A⁻¹ * B).mulVecLin
  have he : ∀ v : Fin m → ℝ, A *ᵥ L v = B *ᵥ v := by
    intro v
    rw [show L v = (A⁻¹ * B) *ᵥ v from rfl, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha.det_pos.ne'), Matrix.one_mul]
  have hi (v w : Fin m → ℝ) : inner ℝ v w = v ⬝ᵥ (A *ᵥ w) := by
    change (A *ᵥ w) ⬝ᵥ star v = _
    rw [show star v = v by ext; simp, dotProduct_comm]
  have hs : L.IsSymmetric := by
    intro u v
    rw [real_inner_comm, hi, hi, he, he, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hb, dotProduct_comm]
  have hd : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  refine ⟨(hs.eigenvectorBasis hd).toBasis, hs.eigenvalues hd, ?_, ?_⟩
  · intro i
    change B *ᵥ (hs.eigenvectorBasis hd i) = _
    rw [← he, hs.apply_eigenvectorBasis, Matrix.mulVec_smul]
    rfl
  · intro i j
    change (hs.eigenvectorBasis hd i) ⬝ᵥ (A *ᵥ hs.eigenvectorBasis hd j) = _
    rw [← hi, orthonormal_iff_ite.mp (hs.eigenvectorBasis hd).orthonormal]

lemma linear_expansion (D : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (v : Fin m → ℝ) :
    D v = ∑ i, v i • D (Pi.single i 1) := by
  have he : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    D v = D (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg D he
    _ = _ := by rw [map_sum]; simp only [map_smul]

lemma mixed_matrix (D R : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, A i j = D (Pi.single i 1) ⬝ᵥ R (Pi.single j 1))
    (u v : Fin m → ℝ) : D u ⬝ᵥ R v = u ⬝ᵥ (A *ᵥ v) := by
  rw [linear_expansion D u, linear_expansion R v, sum_dotProduct]
  unfold Matrix.mulVec
  change _ = ∑ i, u i * (∑ j, A i j * v j)
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul, h, mul_comm]
end

section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

lemma shape_entry (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U) (i j : Fin m) :
    fderiv ℝ F x (Pi.single i 1) ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single j 1) +
      (∑ k, laplaceBeltramiVec F F x k *
        fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1) k) x (Pi.single j 1)) = 0 := by
  have hf := hF.contDiffAt (hU.mem_nhds hu)
  have ht := smooth_tension hf (hD _ hu)
  have he : (fun y => ∑ k, fderiv ℝ F y (Pi.single i 1) k * laplaceBeltramiVec F F y k)
      =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hu] with y hy
    exact tension_normal_basis hU hF hD hy i
  have h := div_pair (A := fun y => fderiv ℝ F y (Pi.single i 1)) (B := laplaceBeltramiVec F F)
    (fun k => (smooth_velocity hf i k).differentiableAt (by simp))
    (fun k => (contDiffAt_pi.mp ht k).differentiableAt (by simp)) (Pi.single j 1)
  rw [he.fderiv_eq, fderiv_const_apply, _root_.zero_apply] at h
  simp only [derivative_component (ht.differentiableAt (by simp))] at h
  exact h.symm

lemma shape_spectrum (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U) :
    ∃ (V : Module.Basis (Fin m) ℝ (Fin m → ℝ)) (c : Fin m → ℝ),
      (∀ i w, fderiv ℝ F x w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (V i) =
        c i * (fderiv ℝ F x w ⬝ᵥ fderiv ℝ F x (V i))) ∧
      ∀ i j, fderiv ℝ F x (V i) ⬝ᵥ fderiv ℝ F x (V j) = if i = j then 1 else 0 := by
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    fderiv ℝ F x (Pi.single i 1) ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single j 1)
  have hb : B.IsSymm := by
    ext i j
    have h := shape_entry hU hF hD hu j i
    simp only [mixed_partials (hF.contDiffAt (hU.mem_nhds hu)) j i] at h
    exact add_right_cancel (h.trans (shape_entry hU hF hD hu i j).symm)
  have ha : (inducedMetric F x).PosDef := by
    simpa only [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD _ hu))]
      using (inverse_pos_def (hD _ hu)).inv
  obtain ⟨V, c, hv, ho⟩ := metric_spectrum _ B ha hb
  have hg := mixed_matrix (fderiv ℝ F x) (fderiv ℝ F x) (inducedMetric F x) (fun _ _ => rfl)
  have hm := mixed_matrix (fderiv ℝ F x) (fderiv ℝ (laplaceBeltramiVec F F) x) B (fun _ _ => rfl)
  refine ⟨V, c, ?_, fun i j => (hg _ _).trans (ho i j)⟩
  intro i w
  rw [hm, hg, hv, dotProduct_smul, smul_eq_mul]
end

section
variable {m n : ℕ} {D R : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)} {T : Fin n → ℝ}
    {V : Module.Basis (Fin m) ℝ (Fin m → ℝ)} {c : Fin m → ℝ}

lemma basis_image_sum (V : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (D : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (w : Fin m → ℝ) :
    D w = ∑ i, V.repr w i • D (V i) := by
  calc
    D w = D (∑ i, V.repr w i • V i) := congrArg D (V.sum_repr w).symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

lemma radial_axis (V : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (hr : ∃ w, R w ⬝ᵥ T ≠ 0) : ∃ i, R (V i) ⬝ᵥ T ≠ 0 := by
  by_contra! h
  obtain ⟨w, hw⟩ := hr
  apply hw
  rw [basis_image_sum V R w, sum_dotProduct]
  simp [smul_dotProduct, h]

lemma spectrum_sign (hv : ∀ i w, D w ⬝ᵥ R (V i) = c i * (D w ⬝ᵥ D (V i)))
    (ho : ∀ i j, D (V i) ⬝ᵥ D (V j) = if i = j then 1 else 0)
    (hc : ∀ i, c i ≤ 0) (w : Fin m → ℝ) : D w ⬝ᵥ R w ≤ 0 := by
  have he (i : Fin m) : D w ⬝ᵥ D (V i) = V.repr w i := by
    rw [basis_image_sum V D w, sum_dotProduct]
    simp [smul_dotProduct, ho, mul_ite]
  rw [basis_image_sum V R w, dotProduct_sum]
  apply Finset.sum_nonpos
  intro i _
  rw [dotProduct_smul, smul_eq_mul, hv, he, mul_left_comm, ← sq]
  exact mul_nonpos_of_nonpos_of_nonneg (hc _) (sq_nonneg _)
end

/- Uniform bounds on a single relatively compact chart. The subsequent
   product construction will keep the same bounds and the same radius. -/
section
variable {m n k : ℕ}

lemma qpositive {w : Fin n → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  simpa only [sq, dotProduct] using norm_square_pos hw

lemma qcontinuous {X : Type} [TopologicalSpace X]
    {s : Set X} {f : X → Fin n → ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => f x ⬝ᵥ f x) s := by
  unfold dotProduct
  apply continuousOn_finsetSum
  intro i _
  have h := (continuous_apply i).comp_continuousOn hf
  exact h.mul h

lemma compact_ratio {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f g : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hp : ∀ x ∈ s, 0 < g x) :
    ∀ᶠ a : ℕ in atTop, ∀ x ∈ s, f x ≤ (a : ℝ) * g x := by
  obtain ⟨C, hC⟩ := hs.bddAbove_image (hf.div hg (fun x hx => (hp x hx).ne'))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)]
    with a ha
  intro x hx
  exact (div_le_iff₀ (hp x hx)).mp (le_trans (hC ⟨x, hx, rfl⟩) ha)

lemma line_ratio (D : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (B : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ)) (C : ℝ)
    (h : ∀ w ∈ Metric.sphere (0 : Fin m → ℝ) 1, D w ⬝ᵥ D w ≤ C * (B w ⬝ᵥ B w))
    (w : Fin m → ℝ) : D w ⬝ᵥ D w ≤ C * (B w ⬝ᵥ B w) := by
  by_cases hw : w = 0
  · simp [hw]
  have hn := norm_pos_iff.mpr hw
  have he : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hl := h _ he
  simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hl
  rw [mul_left_comm C, mul_left_comm C] at hl
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
    ((mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp hl)

lemma compact_line_ratio {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {D : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {B : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hd : ContinuousOn D K) (hb : ContinuousOn B K)
    (hp : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < B x w ⬝ᵥ B x w) :
    ∀ᶠ a : ℕ in atTop, ∀ x ∈ K, ∀ w, D x w ⬝ᵥ D x w ≤ (a : ℝ) * (B x w ⬝ᵥ B x w) := by
  let L := Metric.sphere (0 : Fin m → ℝ) 1
  have hc : IsCompact (K ×ˢ L) := hK.prod (isCompact_sphere _ _)
  have hf : MapsTo Prod.fst (K ×ˢ L) K := fun _ h => h.1
  have hd' := (hd.comp continuousOn_fst hf).clm_apply continuousOn_snd
  have hb' := (hb.comp continuousOn_fst hf).clm_apply continuousOn_snd
  have hn (z : (Fin m → ℝ) × (Fin m → ℝ)) (hz : z ∈ K ×ˢ L) :
      0 < B z.1 z.2 ⬝ᵥ B z.1 z.2 := by
    apply hp _ hz.1
    intro he
    have h := Metric.mem_sphere.mp hz.2
    simp [he] at h
  filter_upwards [compact_ratio hc (qcontinuous hd') (qcontinuous hb') hn] with a ha
  intro x hx
  exact line_ratio _ _ _ (fun w hw => ha (x,w) ⟨hx, hw⟩)
end

section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

lemma speed_positive (hd : (inducedMetric F x).det ≠ 0) {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ F x v ⬝ᵥ fderiv ℝ F x v := by
  have ha : (inducedMetric F x).PosDef := by
    simpa only [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
      using (inverse_pos_def hd).inv
  rw [mixed_matrix (fderiv ℝ F x) (fderiv ℝ F x) (inducedMetric F x) (fun _ _ => rfl)]
  have h := ha.dotProduct_mulVec_pos hv
  rwa [show star v = v by ext; simp] at h

lemma local_cube (hm : 1 ≤ m) (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U)
    (hT : laplaceBeltramiVec F F x ≠ 0) :
    ∀ᶠ a : ℕ in atTop, ∀ y ∈ Metric.ball x (a : ℝ)⁻¹,
      y ∈ U ∧ (m : ℝ) ≤ (a : ℝ) * (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ∧
      (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ≤ (a : ℝ) * m ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ∧
        (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (fderiv ℝ (laplaceBeltramiVec F F) y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w) ≤ (a : ℝ) * (w ⬝ᵥ w) := by
  have ht := tension_smooth_on hU hF hD
  have hs := qcontinuous ht.continuousOn
  have hz : ∀ᶠ y in 𝓝 x, y ∈ U ∧ 0 < (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) :=
    Filter.Eventually.and (hU.mem_nhds hu)
      ((hs.continuousAt (hU.mem_nhds hu)).eventually (lt_mem_nhds (qpositive hT)))
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hz
  let K := Metric.closedBall x δ
  have hk : IsCompact K := isCompact_closedBall x δ
  have hku : K ⊆ U := fun _ hy => (hd hy).1
  have hv : ∀ y ∈ K, 0 < (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) := fun _ hy => (hd hy).2
  have hds := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).mono hku
  have hrs := (ht.continuousOn_fderiv_of_isOpen hU (by simp)).mono hku
  let J := fun _ : Fin m → ℝ => ContinuousLinearMap.id ℝ (Fin m → ℝ)
  have hj : ContinuousOn J K := continuousOn_const
  have hjp : ∀ y ∈ K, ∀ v, v ≠ 0 → 0 < J y v ⬝ᵥ J y v :=
    fun _ _ _ hv => qpositive hv
  have hmc : ContinuousOn (fun _ => (m : ℝ)) K := continuousOn_const
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hl : Tendsto (fun a : ℕ => (a : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (gt_mem_nhds hδ), compact_ratio hk hmc (hs.mono hku) hv,
    compact_ratio hk (hs.mono hku) hmc (fun _ _ => hp),
    compact_line_ratio hk hj hds (fun y hy _ hv => speed_positive (hD y (hku hy)) hv),
    compact_line_ratio hk hds hj hjp, compact_line_ratio hk hrs hj hjp]
    with a ha hlo hhi h1 h2 h3
  intro y hy
  have h : y ∈ K := Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).trans ha).le
  exact ⟨hku h, hlo y h, hhi y h, fun w => ⟨h1 y h w, h2 y h w, h3 y h w⟩⟩
end

/- An arbitrary number d of independent copies. The two equivalences
   reindex tangent and ambient coordinates and carry no metric data. -/
section
variable {m n d M N : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)} {G : (Fin M → ℝ) → (Fin N → ℝ)}
    {x : Fin M → ℝ}
    {e : (Fin m × Fin d) ≃ Fin M} {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}

lemma proj_basis (hp : ∀ r y i, p r y i = y (e (i,r))) (r s : Fin d) (i : Fin m) :
    p r (Pi.single (e (i,s)) 1) = if r = s then Pi.single i 1 else 0 := by
  ext j
  by_cases hr : r = s
  · simp [hp, Pi.single_apply, hr]
  · simp [hp, hr]

lemma product_smooth (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) G x := by
  apply contDiffAt_pi.mpr
  intro l
  obtain ⟨⟨k, r⟩, rfl⟩ := b.surjective l
  simp only [hg]
  exact (contDiffAt_pi.mp (hf r) k).comp x (p r).contDiff.contDiffAt

lemma product_differential (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x))
    (v : Fin M → ℝ) (r : Fin d) (k : Fin n) :
    fderiv ℝ G x v (b (k,r)) = fderiv ℝ F (p r x) (p r v) k := by
  let L : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (b (k,r))
  let K : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have h1 := L.hasFDerivAt.comp x
    ((product_smooth hg hf).differentiableAt (by simp)).hasFDerivAt
  have h2 := K.hasFDerivAt.comp x
    ((((hf r).differentiableAt (by simp)).hasFDerivAt).comp x (p r).hasFDerivAt)
  have h : L ∘ G = K ∘ (F ∘ p r) := funext fun y => hg y r k
  rw [h] at h1
  exact DFunLike.congr_fun (h1.unique h2) v

lemma gram_product (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x)) :
    inducedMetric G x =
      (blockDiagonal fun r => inducedMetric F (p r x)).submatrix e.symm e.symm := by
  ext a c
  obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective c
  simp only [submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply']
  unfold inducedMetric
  rw [← Equiv.sum_comp b, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst s
    simp [product_differential hg hf, proj_basis hp, apply_ite, ite_apply, ite_mul]
  · rw [if_neg hrs]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t = r
    · subst t
      simp [product_differential hg hf, proj_basis hp, hrs]
    · simp [product_differential hg hf, proj_basis hp, ht]

lemma product_det (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x)) :
    (inducedMetric G x).det = ∏ r, (inducedMetric F (p r x)).det := by
  rw [gram_product hp hg hf, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

lemma product_det_ne (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x))
    (hd : ∀ r, (inducedMetric F (p r x)).det ≠ 0) : (inducedMetric G x).det ≠ 0 := by
  rw [product_det hp hg hf]
  exact Finset.prod_ne_zero_iff.mpr (fun r _ => hd r)

lemma product_volume (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x)) :
    Real.sqrt (inducedMetric G x).det = ∏ r, Real.sqrt (inducedMetric F (p r x)).det := by
  rw [product_det hp hg hf, Real.sqrt_prod _ (fun r _ => metric_det_nonneg F (p r x))]

lemma product_inverse (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x))
    (hd : ∀ r, (inducedMetric F (p r x)).det ≠ 0) :
    (inducedMetric G x)⁻¹ =
      (blockDiagonal fun r => (inducedMetric F (p r x))⁻¹).submatrix e.symm e.symm := by
  rw [gram_product hp hg hf]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  have ht : (fun r => (inducedMetric F (p r x))⁻¹ * inducedMetric F (p r x)) = 1 :=
    funext fun r => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd r))
  rw [ht, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

lemma product_inverse_apply (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x))
    (hd : ∀ r, (inducedMetric F (p r x)).det ≠ 0) (i j : Fin m) (r s : Fin d) :
    (inducedMetric G x)⁻¹ (e (i,r)) (e (j,s)) =
      if r = s then (inducedMetric F (p r x))⁻¹ i j else 0 := by
  rw [product_inverse hp hg hf hd]
  simp only [submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply']
end

/- A scalar lifted from the s-th factor has zero flux in the other
   blocks. In block s, the extra density is constant along every
   coordinate line used by that block of the divergence. -/
section
variable {m n d M N : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)} {G : (Fin M → ℝ) → (Fin N → ℝ)}
    {x : Fin M → ℝ}
    {e : (Fin m × Fin d) ≃ Fin M} {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}
    {φ : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}

lemma product_flux (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k) (hf : ∀ r, ContDiffAt ℝ (⊤ : ℕ∞) F (p r x))
    (hd : ∀ r, (inducedMetric F (p r x)).det ≠ 0) (i : Fin m) (r s : Fin d)
    (hφ : DifferentiableAt ℝ φ (p s x)) :
    Real.sqrt (inducedMetric G x).det *
      (∑ j, (inducedMetric G x)⁻¹ (e (i,r)) j *
        fderiv ℝ (φ ∘ p s) x (Pi.single j 1)) =
    if r = s then (∏ t ∈ Finset.univ.erase s, Real.sqrt (inducedMetric F (p t x)).det) *
      (Real.sqrt (inducedMetric F (p s x)).det *
        ∑ j, (inducedMetric F (p s x))⁻¹ i j *
          fderiv ℝ φ (p s x) (Pi.single j 1)) else 0 := by
  rw [product_volume hp hg hf, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [product_inverse_apply hp hg hf hd, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [(hφ.hasFDerivAt.comp x (p s).hasFDerivAt).fderiv]
  by_cases hrs : r = s
  · subst r
    rw [if_pos rfl, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
    simp [proj_basis hp]
  · simp [proj_basis hp, hrs, Ne.symm hrs]

lemma derivative_along {f : (Fin M → ℝ) → ℝ} {v : Fin M → ℝ}
    {a : ℝ → ℝ} {z : ℝ} (hf : DifferentiableAt ℝ f x)
    (ha : HasDerivAt a z 0) (he : ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = a t) :
    fderiv ℝ f x v = z := by
  exact (hf.hasFDerivAt.hasLineDerivAt v).unique (ha.congr_of_eventuallyEq he)

lemma product_flux_derivative (hp : ∀ r y i, p r y i = y (e (i,r))) (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hx : ∀ r, p r x ∈ U) (i : Fin m) (r s : Fin d)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    fderiv ℝ (fun y => Real.sqrt (inducedMetric G y).det *
      ∑ j, (inducedMetric G y)⁻¹ (e (i,r)) j *
        fderiv ℝ (φ ∘ p s) y (Pi.single j 1)) x (Pi.single (e (i,r)) 1) =
    if r = s then (∏ t ∈ Finset.univ.erase s, Real.sqrt (inducedMetric F (p t x)).det) *
      fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
          ∑ j, (inducedMetric F z)⁻¹ i j * fderiv ℝ φ z (Pi.single j 1)) (p s x) (Pi.single i 1) else 0 := by
  have hf : ∀ t, ContDiffAt ℝ (⊤ : ℕ∞) F (p t x) :=
    fun t => hF.contDiffAt (hU.mem_nhds (hx t))
  have hd := fun t => hD (p t x) (hx t)
  have ha := hφ.contDiffAt (hU.mem_nhds (hx s))
  have ht : ∀ᶠ y in 𝓝 x, ∀ t, p t y ∈ U := by
    apply eventually_all.mpr
    intro t
    exact (p t).continuous.continuousAt (hU.mem_nhds (hx t))
  have hgood : ∀ᶠ u : ℝ in 𝓝 0, ∀ t, p t (x + u • Pi.single (e (i,r)) 1) ∈ U := by
    have hl : Tendsto (fun u : ℝ => x + u • Pi.single (e (i,r)) 1) (𝓝 0) (𝓝 x) := by
      simpa using (show ContinuousAt (fun u : ℝ => x + u • Pi.single (e (i,r)) 1) 0 from
        by fun_prop).tendsto
    exact hl.eventually ht
  have hflux := (smooth_flux (product_smooth hg hf) (product_det_ne hp hg hf hd)
    (ha.comp x (p s).contDiff.contDiffAt) (e (i,r))).differentiableAt (by simp)
  by_cases hrs : r = s
  · subst r
    rw [if_pos rfl]
    have hline := ((smooth_flux (hf s) (hd s) ha i).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt
      (Pi.single i 1)
    unfold HasLineDerivAt at hline
    refine derivative_along hflux (hline.const_mul (∏ t ∈ Finset.univ.erase s, Real.sqrt (inducedMetric F (p t x)).det)) ?_
    filter_upwards [hgood] with u hu
    rw [product_flux hp hg (fun t => hF.contDiffAt (hU.mem_nhds (hu t)))
      (fun t => hD _ (hu t)) i s s ((hφ.contDiffAt (hU.mem_nhds (hu s))).differentiableAt (by simp)),
      if_pos rfl]
    have he : ∀ t ∈ Finset.univ.erase s, p t (x + u • Pi.single (e (i,s)) 1) = p t x := by
      intro t ht'
      simp [proj_basis hp, (Finset.mem_erase.mp ht').1]
    congr 1
    · exact Finset.prod_congr rfl fun t ht' => by rw [he t ht']
    · simp [proj_basis hp]
  · rw [if_neg hrs]
    refine derivative_along hflux (hasDerivAt_const (0 : ℝ) (0 : ℝ)) ?_
    filter_upwards [hgood] with u hu
    rw [product_flux hp hg (fun t => hF.contDiffAt (hU.mem_nhds (hu t)))
      (fun t => hD _ (hu t)) i r s ((hφ.contDiffAt (hU.mem_nhds (hu s))).differentiableAt (by simp)),
      if_neg hrs]
end

section
variable {m n d M N : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)} {G : (Fin M → ℝ) → (Fin N → ℝ)}
    {x : Fin M → ℝ}
    {e : (Fin m × Fin d) ≃ Fin M} {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}
    {φ : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}

lemma product_laplace (hp : ∀ r y i, p r y i = y (e (i,r)))
    (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hx : ∀ r, p r x ∈ U) (s : Fin d)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    laplaceBeltrami G (φ ∘ p s) x = laplaceBeltrami F φ (p s x) := by
  have hf : ∀ t, ContDiffAt ℝ (⊤ : ℕ∞) F (p t x) :=
    fun t => hF.contDiffAt (hU.mem_nhds (hx t))
  have hv := fun t => volume_ne (hD (p t x) (hx t))
  have hc : (∏ t ∈ Finset.univ.erase s, Real.sqrt (inducedMetric F (p t x)).det) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hv t)
  unfold laplaceBeltrami
  rw [product_volume hp hg hf, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [product_flux_derivative hp hg hU hF hD hx _ _ s hφ, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.mul_sum]
  rw [← Finset.prod_erase_mul _ (fun t => Real.sqrt (inducedMetric F (p t x)).det)
    (Finset.mem_univ s)]
  field_simp

lemma product_tension (hp : ∀ r y i, p r y i = y (e (i,r)))
    (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hx : ∀ r, p r x ∈ U) (s : Fin d) (k : Fin n) :
    laplaceBeltramiVec G G x (b (k,s)) = laplaceBeltramiVec F F (p s x) k := by
  have he : (fun y => G y (b (k,s))) = (fun z => F z k) ∘ p s :=
    funext fun y => hg y s k
  unfold laplaceBeltramiVec
  rw [he, product_laplace hp hg hU hF hD hx s (contDiffOn_pi.mp hF k)]

lemma near_product (hU : IsOpen U) (hx : ∀ r, p r x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ t, p t y ∈ U :=
  eventually_all.mpr fun t => (p t).continuous.continuousAt (hU.mem_nhds (hx t))

lemma product_biharmonic (hp : ∀ r y i, p r y i = y (e (i,r)))
    (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hx : ∀ r, p r x ∈ U)
    (hB : ∀ z ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) z = 0) :
    laplaceBeltramiVec G (laplaceBeltramiVec G G) x = 0 := by
  ext l
  obtain ⟨⟨k, s⟩, rfl⟩ := b.surjective l
  have he : (fun y => laplaceBeltramiVec G G y (b (k,s))) =ᶠ[𝓝 x]
      (fun z => laplaceBeltramiVec F F z k) ∘ p s :=
    (near_product hU hx).mono fun _ hy => product_tension hp hg hU hF hD hy s k
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (laplaceBeltramiVec F F) U :=
    fun z hz => (smooth_tension (hF.contDiffAt (hU.mem_nhds hz)) (hD z hz)).contDiffWithinAt
  change laplaceBeltrami G (fun y => laplaceBeltramiVec G G y (b (k,s))) x = 0
  rw [laplace_local he, product_laplace hp hg hU hF hD hx s (contDiffOn_pi.mp hs k)]
  exact congrFun (hB _ (hx s)) k

lemma product_tension_deriv (hp : ∀ r y i, p r y i = y (e (i,r)))
    (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hx : ∀ r, p r x ∈ U)
    (v : Fin M → ℝ) (s : Fin d) (k : Fin n) :
    fderiv ℝ (laplaceBeltramiVec G G) x v (b (k,s)) =
      fderiv ℝ (laplaceBeltramiVec F F) (p s x) (p s v) k := by
  let T := fun (y : Fin M → ℝ) (l : Fin N) =>
    laplaceBeltramiVec F F (p (b.symm l).2 y) (b.symm l).1
  have hT : ∀ y r k, T y (b (k,r)) = laplaceBeltramiVec F F (p r y) k := by
    intro y r k
    simp [T]
  have he : laplaceBeltramiVec G G =ᶠ[𝓝 x] T := by
    filter_upwards [near_product hU hx] with y hy
    ext l
    obtain ⟨⟨a, r⟩, rfl⟩ := b.surjective l
    rw [hT, product_tension hp hg hU hF hD hy]
  rw [he.fderiv_eq]
  exact product_differential hT (fun r =>
    smooth_tension (hF.contDiffAt (hU.mem_nhds (hx r))) (hD _ (hx r))) v s k
end

section
variable {m n d M N : ℕ}
    {D R : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)} {T : Fin n → ℝ}
    {A B : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)} {Z : Fin N → ℝ}
    {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}

lemma dot_blocks (b : (Fin n × Fin d) ≃ Fin N) (u v : Fin N → ℝ) :
    u ⬝ᵥ v = ∑ s, (fun k => u (b (k,s))) ⬝ᵥ (fun k => v (b (k,s))) := by
  unfold dotProduct
  rw [← Equiv.sum_comp b, Fintype.sum_prod_type_right]

lemma copies_dot (ha : ∀ w s k, A w (b (k,s)) = D (p s w) k)
    (hb : ∀ w s k, B w (b (k,s)) = R (p s w) k) (u v : Fin M → ℝ) :
    A u ⬝ᵥ B v = ∑ s, D (p s u) ⬝ᵥ R (p s v) := by
  rw [dot_blocks b]
  simp only [ha, hb]
end

section
variable {m n d M N : ℕ}
    {D R : Fin d → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)} {T : Fin d → Fin n → ℝ}
    {A B : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)} {Z : Fin N → ℝ}
    {e : (Fin m × Fin d) ≃ Fin M} {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}

lemma projected_ball (hp : ∀ r y i, p r y i = y (e (i,r)))
    {x y : Fin M → ℝ} {δ : ℝ} (h : y ∈ Metric.ball x δ) (s : Fin d) :
    p s y ∈ Metric.ball (p s x) δ := by
  rw [Metric.mem_ball, dist_eq_norm] at h ⊢
  have ha := (norm_nonneg _).trans_lt h
  rw [pi_norm_lt_iff ha] at h ⊢
  intro i
  rw [Pi.sub_apply, hp, hp]
  exact h (e (i,s))

lemma block_control {a : ℕ} (hm : M = m * d)
    (hp : ∀ r y i, p r y i = y (e (i,r)))
    (ha : ∀ w s k, A w (b (k,s)) = D s (p s w) k)
    (hb : ∀ w s k, B w (b (k,s)) = R s (p s w) k)
    (hz : ∀ s k, Z (b (k,s)) = T s k)
    (hc : ∀ s, (m : ℝ) ≤ (a : ℝ) * (T s ⬝ᵥ T s) ∧
      (T s ⬝ᵥ T s) ≤ (a : ℝ) * m ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (D s w ⬝ᵥ D s w) ∧
        (D s w ⬝ᵥ D s w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (R s w ⬝ᵥ R s w) ≤ (a : ℝ) * (w ⬝ᵥ w)) :
    (M : ℝ) ≤ (a : ℝ) * (Z ⬝ᵥ Z) ∧
    (Z ⬝ᵥ Z) ≤ (a : ℝ) * M ∧
    ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (A w ⬝ᵥ A w) ∧
      (A w ⬝ᵥ A w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
      (B w ⬝ᵥ B w) ≤ (a : ℝ) * (w ⬝ᵥ w) := by
  have hs : (M : ℝ) = ∑ _ : Fin d, (m : ℝ) := by simp [hm, mul_comm]
  have ht : Z ⬝ᵥ Z = ∑ s, T s ⬝ᵥ T s := by rw [dot_blocks b]; simp only [hz]
  rw [hs, ht, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun s _ => (hc s).1,
    Finset.sum_le_sum fun s _ => (hc s).2.1, ?_⟩
  intro w
  have h1 : w ⬝ᵥ w = ∑ s, p s w ⬝ᵥ p s w := by
    rw [dot_blocks e]
    simp only [dotProduct, hp]
  have h2 : A w ⬝ᵥ A w = ∑ s, D s (p s w) ⬝ᵥ D s (p s w) := by
    rw [dot_blocks b]; simp only [ha]
  have h3 : B w ⬝ᵥ B w = ∑ s, R s (p s w) ⬝ᵥ R s (p s w) := by
    rw [dot_blocks b]; simp only [hb]
  simp only [h1, h2, h3, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun s _ => ((hc s).2.2 _).1,
    Finset.sum_le_sum fun s _ => ((hc s).2.2 _).2.1,
    Finset.sum_le_sum fun s _ => ((hc s).2.2 _).2.2⟩

lemma block_sign (ha : ∀ w s k, A w (b (k,s)) = D s (p s w) k)
    (hb : ∀ w s k, B w (b (k,s)) = R s (p s w) k)
    (hc : ∀ s w, D s w ⬝ᵥ R s w ≤ 0) (u : Fin M → ℝ) :
    A u ⬝ᵥ B u ≤ 0 := by
  rw [dot_blocks b]
  simp only [ha, hb]
  exact Finset.sum_nonpos (fun s _ => hc s _)
end

section
variable {m n d M N : ℕ}
    {D R : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)} {T : Fin n → ℝ}
    {A B : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)} {Z : Fin N → ℝ}
    {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}
    {I : Fin d → (Fin m → ℝ) → Fin M → ℝ}

lemma lift_pair (ha : ∀ w s k, A w (b (k,s)) = D (p s w) k)
    (hb : ∀ w s k, B w (b (k,s)) = R (p s w) k)
    (hi : ∀ s t v, p s (I t v) = if s = t then v else 0)
    (u : Fin M → ℝ) (v : Fin m → ℝ) (t : Fin d) :
    A u ⬝ᵥ B (I t v) = D (p t u) ⬝ᵥ R v := by
  rw [copies_dot ha hb]
  simp [hi, apply_ite]

lemma lift_eigen (ha : ∀ w s k, A w (b (k,s)) = D (p s w) k)
    (hb : ∀ w s k, B w (b (k,s)) = R (p s w) k)
    (hi : ∀ s t v, p s (I t v) = if s = t then v else 0)
    {v : Fin m → ℝ} {c : ℝ} (he : ∀ w, D w ⬝ᵥ R v = c * (D w ⬝ᵥ D v))
    (t : Fin d) (u : Fin M → ℝ) :
    A u ⬝ᵥ B (I t v) = c * (A u ⬝ᵥ A (I t v)) := by
  rw [lift_pair ha hb hi, lift_pair ha ha hi, he]

lemma lift_ortho (ha : ∀ w s k, A w (b (k,s)) = D (p s w) k)
    (hi : ∀ s t v, p s (I t v) = if s = t then v else 0)
    {v : Fin m → ℝ} (hv : D v ⬝ᵥ D v = 1) (s t : Fin d) :
    A (I s v) ⬝ᵥ A (I t v) = if s = t then 1 else 0 := by
  rw [lift_pair ha ha hi, hi]
  by_cases h : s = t
  · simp [h, hv]
  · simp [h, Ne.symm h]

lemma lift_radial (hb : ∀ w s k, B w (b (k,s)) = R (p s w) k)
    (hz : ∀ s k, Z (b (k,s)) = T k)
    (hi : ∀ s t v, p s (I t v) = if s = t then v else 0)
    (v : Fin m → ℝ) (t : Fin d) :
    B (I t v) ⬝ᵥ Z = R v ⬝ᵥ T := by
  rw [dot_blocks b]
  simp [hb, hi, hz, apply_ite, ite_apply, dotProduct, ite_mul]
end

/- Taking differences between disjoint pairs of factors kills the
   radial component globally while retaining its independent copies
   in the normal space orthogonal to the total tension. -/
section
variable {r N : ℕ}

lemma paired_gram {u v : Fin (r+r) → Fin N → ℝ} {q : ℝ}
    (h : ∀ s t, u s ⬝ᵥ v t = if s = t then q else 0) (i j : Fin r) :
    (u (Fin.castAdd r i) - u (Fin.natAdd r i)) ⬝ᵥ
      (v (Fin.castAdd r j) - v (Fin.natAdd r j)) = if i = j then 2 * q else 0 := by
  have hn (a b : Fin r) : Fin.castAdd r a ≠ Fin.natAdd r b := by
    simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have ht : Fin.natAdd r i = Fin.natAdd r j ↔ i = j := by simp [Fin.ext_iff]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h, h, h, h, if_neg (hn i j),
    if_neg (Ne.symm (hn j i))]
  simp only [ht, Fin.castAdd_inj]
  split <;> ring
end

section
variable {m n r M N : ℕ}
    {D R : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)} {T : Fin n → ℝ}
    {A B : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)} {Z : Fin N → ℝ}
    {b : (Fin n × Fin (r+r)) ≃ Fin N}
    {p : Fin (r+r) → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}
    {I : Fin (r+r) → (Fin m → ℝ) → Fin M → ℝ}

lemma balanced_gram (ha : ∀ w s k, A w (b (k,s)) = D (p s w) k)
    (hi : ∀ s t v, p s (I t v) = if s = t then v else 0)
    {v : Fin m → ℝ} {X : Fin r → Fin M → ℝ}
    (hX : ∀ i : Fin r, X i = (Real.sqrt 2)⁻¹ • (I (Fin.castAdd r i) v - I (Fin.natAdd r i) v))
    (i j : Fin r) :
    A (X i) ⬝ᵥ A (X j) = if i = j then D v ⬝ᵥ D v else 0 := by
  have h (s t : Fin (r+r)) :
      A (I s v) ⬝ᵥ A (I t v) = if s = t then D v ⬝ᵥ D v else 0 := by
    rw [lift_pair ha ha hi, hi]
    by_cases he : s = t
    · simp [he]
    · simp [he, Ne.symm he]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)]
  rw [hX, hX, map_smul, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    map_sub, map_sub, paired_gram (u := fun s => A (I s v)) (v := fun s => A (I s v)) h i j]
  split
  · rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  · simp

lemma balanced_eigenspace (ha : ∀ w s k, A w (b (k,s)) = D (p s w) k)
    (hb : ∀ w s k, B w (b (k,s)) = R (p s w) k)
    (hz : ∀ s k, Z (b (k,s)) = T k)
    (hi : ∀ s t v, p s (I t v) = if s = t then v else 0)
    {v : Fin m → ℝ} {c : ℝ} (he : ∀ w, D w ⬝ᵥ R v = c * (D w ⬝ᵥ D v))
    (hv : D v ⬝ᵥ D v = 1) :
    ∃ (X : Fin r → Fin M → ℝ),
      (∀ i w, A w ⬝ᵥ B (X i) = c * (A w ⬝ᵥ A (X i))) ∧
      (∀ i j, A (X i) ⬝ᵥ A (X j) = if i = j then 1 else 0) ∧
      (∀ i, B (X i) ⬝ᵥ Z = 0) ∧
      (∀ i j, (B (X i) - c • A (X i)) ⬝ᵥ
        (B (X j) - c • A (X j)) = if i = j then (R v - c • D v) ⬝ᵥ (R v - c • D v) else 0) := by
  let X := fun i : Fin r => (Real.sqrt 2)⁻¹ • (I (Fin.castAdd r i) v - I (Fin.natAdd r i) v)
  have hX : ∀ i, X i = (Real.sqrt 2)⁻¹ • (I (Fin.castAdd r i) v - I (Fin.natAdd r i) v) :=
    fun _ => rfl
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i w
    rw [hX, map_smul, map_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      map_sub, map_sub, dotProduct_sub, dotProduct_sub, lift_eigen ha hb hi he,
      lift_eigen ha hb hi he, ← mul_sub, mul_left_comm]
  · intro i j
    rw [balanced_gram ha hi hX, hv]
  · intro i
    rw [hX, map_smul, smul_dotProduct, map_sub, sub_dotProduct, lift_radial hb hz hi,
      lift_radial hb hz hi, sub_self, smul_zero]
  · have hl : ∀ w s k, (B - c • A) w (b (k,s)) = (R - c • D) (p s w) k := by
      intros
      simp [ha, hb]
    exact balanced_gram hl hi hX
end

section
variable {m n d M N : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)} {G : (Fin M → ℝ) → (Fin N → ℝ)}
    {x : Fin m → ℝ} {z : Fin M → ℝ} {a : ℕ} {U : Set (Fin m → ℝ)}
    {e : (Fin m × Fin d) ≃ Fin M} {b : (Fin n × Fin d) ≃ Fin N}
    {p : Fin d → (Fin M → ℝ) →L[ℝ] (Fin m → ℝ)}

lemma product_chart (hm : M = m * d) (hp : ∀ r y i, p r y i = y (e (i,r)))
    (hg : ∀ y r k, G y (b (k,r)) = F (p r y) k)
    (hz : ∀ s, p s z = x)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ z ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) z = 0) (hu : x ∈ U)
    (hc : ∀ y ∈ Metric.ball x (a : ℝ)⁻¹,
      y ∈ U ∧ (m : ℝ) ≤ (a : ℝ) * (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ∧
      (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ≤ (a : ℝ) * m ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ∧
        (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (fderiv ℝ (laplaceBeltramiVec F F) y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w) ≤ (a : ℝ) * (w ⬝ᵥ w)) :
    let V := Metric.ball z (a : ℝ)⁻¹
    ContDiffOn ℝ (⊤ : ℕ∞) G V ∧
    (∀ y ∈ V, (inducedMetric G y).det ≠ 0) ∧
    (∀ y ∈ V, laplaceBeltramiVec G (laplaceBeltramiVec G G) y = 0) ∧
    (∀ y ∈ V, (M : ℝ) ≤ (a : ℝ) * (laplaceBeltramiVec G G y ⬝ᵥ laplaceBeltramiVec G G y) ∧
      (laplaceBeltramiVec G G y ⬝ᵥ laplaceBeltramiVec G G y) ≤ (a : ℝ) * M ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (fderiv ℝ G y w ⬝ᵥ fderiv ℝ G y w) ∧
        (fderiv ℝ G y w ⬝ᵥ fderiv ℝ G y w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (fderiv ℝ (laplaceBeltramiVec G G) y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec G G) y w) ≤ (a : ℝ) * (w ⬝ᵥ w)) ∧
    ((∀ y ∈ U, ∀ w, fderiv ℝ F y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w ≤ 0) →
      (∀ y ∈ V, ∀ w, fderiv ℝ G y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec G G) y w ≤ 0)) ∧
    (∀ w s k, fderiv ℝ G z w (b (k,s)) = fderiv ℝ F x (p s w) k) ∧
    (∀ w s k, fderiv ℝ (laplaceBeltramiVec G G) z w (b (k,s)) =
      fderiv ℝ (laplaceBeltramiVec F F) x (p s w) k) ∧
    (∀ s k, laplaceBeltramiVec G G z (b (k,s)) = laplaceBeltramiVec F F x k) := by
  let V := Metric.ball z (a : ℝ)⁻¹
  have hmem {y} (hy : y ∈ V) (s : Fin d) : p s y ∈ Metric.ball x (a : ℝ)⁻¹ := by
    rw [← hz s]
    exact projected_ball hp hy s
  have hsub {y} (hy : y ∈ V) (s : Fin d) := (hc _ (hmem hy s)).1
  have smooth {y} (hy : y ∈ V) (s : Fin d) := hF.contDiffAt (hU.mem_nhds (hsub hy s))
  have hzx (s : Fin d) : p s z ∈ U := by rwa [hz]
  refine ⟨fun _ hy => (product_smooth hg (smooth hy)).contDiffWithinAt,
    fun _ hy => product_det_ne hp hg (smooth hy) (fun s => hD _ (hsub hy s)),
    fun _ hy => product_biharmonic hp hg hU hF hD (hsub hy) hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact block_control (D := fun s => fderiv ℝ F (p s y))
      (R := fun s => fderiv ℝ (laplaceBeltramiVec F F) (p s y))
      (T := fun s => laplaceBeltramiVec F F (p s y)) hm hp
      (product_differential hg (smooth hy))
      (product_tension_deriv hp hg hU hF hD (hsub hy))
      (product_tension hp hg hU hF hD (hsub hy)) (fun s => (hc _ (hmem hy s)).2)
  · intro hn y hy
    exact block_sign (D := fun s => fderiv ℝ F (p s y))
      (R := fun s => fderiv ℝ (laplaceBeltramiVec F F) (p s y))
      (product_differential hg (smooth hy))
      (product_tension_deriv hp hg hU hF hD (hsub hy)) (fun s => hn _ (hsub hy s))
  · intro w s k
    rw [product_differential hg (fun t => hF.contDiffAt (hU.mem_nhds (hzx t))), hz]
  · intro w s k
    rw [product_tension_deriv hp hg hU hF hD hzx, hz]
  · intro s k
    rw [product_tension hp hg hU hF hD hzx, hz]
end

section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {a : ℕ}

lemma controlled_power (d : ℕ)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ z ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) z = 0) (hu : x ∈ U)
    (hc : ∀ y ∈ Metric.ball x (a : ℝ)⁻¹,
      y ∈ U ∧ (m : ℝ) ≤ (a : ℝ) * (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ∧
      (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ≤ (a : ℝ) * m ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ∧
        (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (fderiv ℝ (laplaceBeltramiVec F F) y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w) ≤ (a : ℝ) * (w ⬝ᵥ w)) :
    ∃ (z : Fin (m*d) → ℝ) (G : (Fin (m*d) → ℝ) → (Fin (n*d) → ℝ))
      (b : (Fin n × Fin d) ≃ Fin (n*d))
      (p : Fin d → (Fin (m*d) → ℝ) →L[ℝ] (Fin m → ℝ))
      (I : Fin d → (Fin m → ℝ) → Fin (m*d) → ℝ),
    (∀ s t v, p s (I t v) = if s = t then v else 0) ∧
    let V := Metric.ball z (a : ℝ)⁻¹
    ContDiffOn ℝ (⊤ : ℕ∞) G V ∧
    (∀ y ∈ V, (inducedMetric G y).det ≠ 0) ∧
    (∀ y ∈ V, laplaceBeltramiVec G (laplaceBeltramiVec G G) y = 0) ∧
    (∀ y ∈ V, ((m*d : ℕ) : ℝ) ≤ (a : ℝ) * (laplaceBeltramiVec G G y ⬝ᵥ laplaceBeltramiVec G G y) ∧
      (laplaceBeltramiVec G G y ⬝ᵥ laplaceBeltramiVec G G y) ≤ (a : ℝ) * (m*d : ℕ) ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (fderiv ℝ G y w ⬝ᵥ fderiv ℝ G y w) ∧
        (fderiv ℝ G y w ⬝ᵥ fderiv ℝ G y w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (fderiv ℝ (laplaceBeltramiVec G G) y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec G G) y w) ≤ (a : ℝ) * (w ⬝ᵥ w)) ∧
    ((∀ y ∈ U, ∀ w, fderiv ℝ F y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w ≤ 0) →
      (∀ y ∈ V, ∀ w, fderiv ℝ G y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec G G) y w ≤ 0)) ∧
    (∀ w s k, fderiv ℝ G z w (b (k,s)) = fderiv ℝ F x (p s w) k) ∧
    (∀ w s k, fderiv ℝ (laplaceBeltramiVec G G) z w (b (k,s)) =
      fderiv ℝ (laplaceBeltramiVec F F) x (p s w) k) ∧
    (∀ s k, laplaceBeltramiVec G G z (b (k,s)) = laplaceBeltramiVec F F x k) := by
  let e : (Fin m × Fin d) ≃ Fin (m*d) := finProdFinEquiv
  let b : (Fin n × Fin d) ≃ Fin (n*d) := finProdFinEquiv
  let p : Fin d → (Fin (m*d) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    fun s => ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e (i,s))
  have hp : ∀ s y i, p s y i = y (e (i,s)) := fun _ _ _ => rfl
  let G := fun (y : Fin (m*d) → ℝ) (l : Fin (n*d)) => F (p (b.symm l).2 y) (b.symm l).1
  have hg : ∀ y s k, G y (b (k,s)) = F (p s y) k := by simp [G]
  let z := fun l => x (e.symm l).1
  have hz : ∀ s, p s z = x := by intro s; ext i; simp [hp, z]
  let I := fun (t : Fin d) (v : Fin m → ℝ) (l : Fin (m*d)) =>
    if (e.symm l).2 = t then v (e.symm l).1 else 0
  refine ⟨z, G, b, p, I, ?_, product_chart rfl hp hg hz hU hF hD hB hu hc⟩
  intro s t v
  ext i
  simp [hp, I, ite_apply]

lemma choose_control (hm : 1 ≤ m) (hn : m + 2 ≤ n)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U)
    (hT : laplaceBeltramiVec F F x ≠ 0) {q : ℝ} (hq : 0 < q) :
    ∃ a : ℕ, 1 ≤ a ∧ m + m < a ∧ n ≤ a * m ∧ 1 ≤ (a : ℝ) * q ∧
      ∀ y ∈ Metric.ball x (a : ℝ)⁻¹,
      y ∈ U ∧ (m : ℝ) ≤ (a : ℝ) * (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ∧
      (laplaceBeltramiVec F F y ⬝ᵥ laplaceBeltramiVec F F y) ≤ (a : ℝ) * m ∧
      ∀ w, (w ⬝ᵥ w) ≤ (a : ℝ) * (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ∧
        (fderiv ℝ F y w ⬝ᵥ fderiv ℝ F y w) ≤ (a : ℝ) * (w ⬝ᵥ w) ∧
        (fderiv ℝ (laplaceBeltramiVec F F) y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w) ≤ (a : ℝ) * (w ⬝ᵥ w) := by
  have hz : ∀ᶠ a : ℕ in atTop, 1 ≤ (a : ℝ) * q := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1 / q))] with a ha
    exact (div_le_iff₀ hq).mp ha
  obtain ⟨a, ha, h1, h2⟩ := ((eventually_ge_atTop (m + m + n)).and
    (hz.and (local_cube hm hU hF hD hu hT))).exists
  have hn' : n ≤ a * m := le_trans (by omega : n ≤ a) (Nat.le_mul_of_pos_right a hm)
  exact ⟨a, by omega, by omega, hn', h1, h2⟩

lemma power_dimensions {d L : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n)
    (hna : n ≤ a * m) (hd : 1 ≤ d) (hL : L ≤ d) :
    1 ≤ m * d ∧ L ≤ m * d ∧ m * d + 2 ≤ n * d ∧ n * d ≤ a * (m * d) := by
  have hle : d ≤ m * d := Nat.le_mul_of_pos_left d hm
  have hs := Nat.mul_le_mul_right d hn
  have hb := Nat.mul_le_mul_right d hna
  rw [Nat.add_mul] at hs
  rw [Nat.mul_assoc] at hb
  exact ⟨hd.trans hle, hL.trans hle, by omega, hb⟩
end

section
variable {m n : ℕ} {x : Fin m → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

lemma zero_shape (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hu : x ∈ U)
    (hT : laplaceBeltramiVec F F x = 0) (v : Fin m → ℝ) :
    fderiv ℝ F x v ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x v = 0 := by
  have h (i j : Fin m) :
      (0 : Matrix (Fin m) (Fin m) ℝ) i j =
        fderiv ℝ F x (Pi.single i 1) ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single j 1) := by
    simpa only [hT, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Matrix.zero_apply] using (shape_entry hU hF hD hu i j).symm
  rw [mixed_matrix _ _ _ h]
  simp

/- A single positive eigenvalue gives one independent direction per
   factor. Thus the first estimate forces the sign on the entire chart. -/
lemma estimate_sign (h : H1) (hm : 1 ≤ m) (hn : m + 2 ≤ n)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ z ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) z = 0) :
    (∀ y ∈ U, ∀ w, fderiv ℝ F y w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y w ≤ 0) := by
  intro x hu
  by_cases hT : laplaceBeltramiVec F F x = 0
  · exact fun w => (zero_shape hU hF hD hu hT w).le
  obtain ⟨V, c, hv, ho⟩ := shape_spectrum hU hF hD hu
  apply spectrum_sign hv ho
  intro i
  by_contra! hc
  obtain ⟨a, ha, hma, hna, hca, hctrl⟩ := choose_control hm hn hU hF hD hu hT hc
  obtain ⟨L, hL⟩ := h a ha
  let d := L + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  obtain ⟨hM, hLM, hN, haM⟩ := power_dimensions hm hn hna hd (Nat.le_succ L)
  obtain ⟨z, G, b, p, I, hi, hsm, hdet, hbi, hbd, hsg, hA, hR, hZ⟩ :=
    controlled_power d hU hF hD hB hu hctrl
  have hvv : fderiv ℝ F x (V i) ⬝ᵥ fderiv ℝ F x (V i) = 1 := by rw [ho, if_pos rfl]
  have hbad := hL _ _ hM hLM hN haM z G hsm hdet hbi hbd (c i) hca d (fun s => I s (V i))
    (lift_eigen hA hR hi (hv i)) (lift_ortho hA hi hvv)
  exact (Nat.mul_lt_mul_of_pos_right (by omega : m < a) hd).not_ge hbad
end

/- From a direction changing the length of T, form many level directions
   with equal, mutually orthogonal nonzero transverse derivatives. -/
theorem main : H1 → H2 → type_of% @OMA.S_chen_biharmonic_submanifold_conjecture.main := by
  intro h1 h2 m n hm hn U F hU hF hD hB
  have hsign := estimate_sign h1 hm hn hU hF hD hB
  by_contra hne
  obtain ⟨x, hu, w, hw⟩ := radial_witness hU hF hD hB hne
  let T := laplaceBeltramiVec F F x
  let D := fderiv ℝ F x
  let R := fderiv ℝ (laplaceBeltramiVec F F) x
  have hrad : ∃ v, R v ⬝ᵥ T ≠ 0 := ⟨w, hw⟩
  have ht : T ≠ 0 := by
    intro he
    obtain ⟨v, hv⟩ := hrad
    exact hv (by rw [he, dotProduct_zero])
  obtain ⟨V, c, hv, ho⟩ := shape_spectrum hU hF hD hu
  obtain ⟨i, hi⟩ := radial_axis V hrad
  have hvv : D (V i) ⬝ᵥ D (V i) = 1 := (ho i i).trans (if_pos rfl)
  have hc : c i ≤ 0 := by
    have hs := hsign x hu (V i)
    rw [hv, ho, if_pos rfl, mul_one] at hs
    exact hs
  let W := R (V i) - c i • D (V i)
  have hq : 0 < W ⬝ᵥ W := by
    apply qpositive
    intro he
    have hn' : D (V i) ⬝ᵥ T = 0 := tension_normal hU hF hD hu _
    apply hi
    rw [sub_eq_zero.mp he, smul_dotProduct, hn', smul_zero]
  obtain ⟨a, ha, hma, hna, hqa, hctrl⟩ := choose_control hm hn hU hF hD hu ht hq
  obtain ⟨L, hL⟩ := h2 a ha
  let r := L + 1
  have hr : 1 ≤ r := Nat.succ_pos _
  have hd : 1 ≤ r + r := by omega
  obtain ⟨hM, hLM, hN, haM⟩ := power_dimensions hm hn hna hd (by omega : L ≤ r+r)
  obtain ⟨z, G, b, p, I, hI, hsm, hdet, hbi, hbd, hsg, hA, hR, hZ⟩ :=
    controlled_power (r+r) hU hF hD hB hu hctrl
  obtain ⟨X, he, heo, htang, hp⟩ := balanced_eigenspace hA hR hZ hI (hv i) hvv
  have hreg : ∃ u, fderiv ℝ (laplaceBeltramiVec G G) z u ⬝ᵥ laplaceBeltramiVec G G z ≠ 0 := by
    refine ⟨I ⟨0, hd⟩ (V i), ?_⟩
    rw [lift_radial hR hZ hI]
    exact hi
  have hbad := hL _ _ hM hLM hN haM z G hsm hdet hbi hbd (hsg hsign) hreg
    (c i) (W ⬝ᵥ W) hc hqa r X he heo htang hp
  rw [Nat.mul_add m r r, ← Nat.add_mul] at hbad
  exact (Nat.mul_lt_mul_of_pos_right hma hr).not_ge hbad

end OMA.R_chen_biharmonic_submanifold_conjecture_R1
