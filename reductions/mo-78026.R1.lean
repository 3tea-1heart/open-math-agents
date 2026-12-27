import OMAStatements.S_mo_78026
/-!
Adapted under Apache License 2.0 from:
1. OpenAI, openai/math (https://github.com/openai/math,
   commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
   paths lean/OAI/Geometry/SurfaceImmersion and lean/OAI/Geometry/Immersion/ClosedSurface,
   license Apache-2.0).
2. leanprover-community/sphere-eversion
   (https://github.com/leanprover-community/sphere-eversion,
   commit 9c53f91e2a281199163ecea04dc4976cb79e2076, license Apache-2.0).
Closed atomic 21-reduction (43-file) tree proving `OMA.S_mo_78026.main` via
`OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion` (dropping the
unused `Orientable M` hypothesis and lowering `M : Type u` to `Shrink.{0} M : Type`
in `R1.main`). Modifications: Lean 4.33.1 compatibility patches, `public` modifiers
on non-theorem declarations, removal of `set_option`/`attribute`/`notation`/disallowed
attributes, `scoped[Borelize] instance` replacement, and chunking <= 400 KB/file.
-/
namespace OAI
section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public abbrev Space := EuclideanSpace ℝ (Fin 4)
public abbrev planeModel := 𝓘(ℝ, Plane)
public abbrev spaceModel := 𝓘(ℝ, Space)
variable (M : Type*) [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
public abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric planeModel ∞ Plane
    (fun p : M => TangentSpace planeModel p)
public def IsSmoothIsometricImmersion (g : SmoothMetric M) (F : M → Space) : Prop :=
  ContMDiff planeModel spaceModel ∞ F ∧
  ∀ (p : M) (v w : TangentSpace planeModel p),
    inner ℝ (mfderiv planeModel spaceModel F p v)
      (mfderiv planeModel spaceModel F p w) = g.inner p v w
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
public abbrev Base := ℝ × ℝ
public abbrev Ambient (n : ℕ) := Fin n → ℂ
public abbrev Field (n : ℕ) := Base → Ambient n
public abbrev Scalar := Base → ℂ
public def dx : Base := (1, 0)
public def dy : Base := (0, 1)
public def coordDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Base) (F : Base → E) (p : Base) : E := fderiv ℝ F p v
lemma partial_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Base → E} {p : Base} (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) (v : Base) :
    coordDeriv v (fun q => F q + G q) p = coordDeriv v F p + coordDeriv v G p := by
  simp only [coordDeriv, fderiv_fun_add hF hG, add_apply]
lemma partial_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Base → E} {p : Base} (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) (v : Base) :
    coordDeriv v (fun q => F q - G q) p = coordDeriv v F p - coordDeriv v G p := by
  simp only [coordDeriv, fderiv_fun_sub hF hG, sub_apply]
lemma partial_dot {n : ℕ} {F G : Field n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (v : Base) :
    coordDeriv v (fun q => F q ⬝ᵥ G q) p = coordDeriv v F p ⬝ᵥ G p + F p ⬝ᵥ coordDeriv v G p := by
  have hf (i : Fin n) := ((ContinuousLinearMap.proj i : Ambient n →L[ℝ] ℂ).hasFDerivAt.comp p
    hF.hasFDerivAt)
  have hg (i : Fin n) := ((ContinuousLinearMap.proj i : Ambient n →L[ℝ] ℂ).hasFDerivAt.comp p
    hG.hasFDerivAt)
  have hs := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hf i).fun_mul (hg i)).fderiv
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at hs
  unfold coordDeriv dotProduct
  rw [hs]
  simp only [sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma partial_smul {n : ℕ} {a : Scalar} {F : Field n} {p : Base}
    (ha : DifferentiableAt ℝ a p) (hF : DifferentiableAt ℝ F p) (v : Base) :
    coordDeriv v (fun q => a q • F q) p = a p • coordDeriv v F p + coordDeriv v a p • F p := by
  have hs := (ha.hasFDerivAt.fun_smul hF.hasFDerivAt).fderiv
  simp only [coordDeriv, hs, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
public def metric {n : ℕ} (G : Field n) (v w : Base) (p : Base) : ℂ :=
  coordDeriv v G p ⬝ᵥ coordDeriv w G p
public def linearizedMetric {n : ℕ} (G Z : Field n) (v w : Base) (p : Base) : ℂ :=
  coordDeriv v G p ⬝ᵥ coordDeriv w Z p + coordDeriv w G p ⬝ᵥ coordDeriv v Z p
lemma metric_add {n : ℕ} {G Z : Field n} {p : Base}
    (hG : DifferentiableAt ℝ G p) (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    metric (fun q => G q + Z q) v w p =
      metric G v w p + linearizedMetric G Z v w p + metric Z v w p := by
  simp only [metric, partial_add hG hZ, add_dotProduct, dotProduct_add, linearizedMetric]
  rw [dotProduct_comm (coordDeriv v Z p) (coordDeriv w G p)]
  ring
section Gram
variable {n : ℕ}
public def gramDet (X Y : Ambient n) : ℂ := (X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) ^ 2
public def liftX (X Y : Ambient n) (ux uy : ℂ) : ℂ :=
  ((Y ⬝ᵥ Y) * ux - (X ⬝ᵥ Y) * uy) / gramDet X Y
public def liftY (X Y : Ambient n) (ux uy : ℂ) : ℂ :=
  ((X ⬝ᵥ X) * uy - (X ⬝ᵥ Y) * ux) / gramDet X Y
public def tangentLift (X Y : Ambient n) (ux uy : ℂ) : Ambient n :=
  liftX X Y ux uy • X + liftY X Y ux uy • Y
lemma dot_tangentLift_left (X Y : Ambient n) (hD : gramDet X Y ≠ 0) (ux uy : ℂ) :
    X ⬝ᵥ tangentLift X Y ux uy = ux := by
  simp only [tangentLift, dotProduct_add, dotProduct_smul, smul_eq_mul, liftX, liftY]
  field_simp
  simp only [gramDet] at *
  ring
lemma dot_tangentLift_right (X Y : Ambient n) (hD : gramDet X Y ≠ 0) (ux uy : ℂ) :
    Y ⬝ᵥ tangentLift X Y ux uy = uy := by
  simp only [tangentLift, dotProduct_add, dotProduct_smul, smul_eq_mul, liftX, liftY,
    dotProduct_comm Y X]
  field_simp
  simp only [gramDet] at *
  ring
public def normalPart (X Y W : Ambient n) : Ambient n :=
  W - tangentLift X Y (X ⬝ᵥ W) (Y ⬝ᵥ W)
lemma dot_normalPart_left (X Y W : Ambient n) (hD : gramDet X Y ≠ 0) :
    X ⬝ᵥ normalPart X Y W = 0 := by
  simp only [normalPart, dotProduct_sub, dot_tangentLift_left X Y hD, sub_self]
lemma dot_normalPart_right (X Y W : Ambient n) (hD : gramDet X Y ≠ 0) :
    Y ⬝ᵥ normalPart X Y W = 0 := by
  simp only [normalPart, dotProduct_sub, dot_tangentLift_right X Y hD, sub_self]
lemma second_dot_split (X Y W Z : Ambient n) :
    W ⬝ᵥ Z = liftX X Y (X ⬝ᵥ W) (Y ⬝ᵥ W) * (X ⬝ᵥ Z) +
      liftY X Y (X ⬝ᵥ W) (Y ⬝ᵥ W) * (Y ⬝ᵥ Z) + normalPart X Y W ⬝ᵥ Z := by
  simp only [normalPart, tangentLift, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring
lemma dot_normal_tangentLift (X Y B : Ambient n) (hX : X ⬝ᵥ B = 0) (hY : Y ⬝ᵥ B = 0)
    (ux uy : ℂ) : B ⬝ᵥ tangentLift X Y ux uy = 0 := by
  simp only [tangentLift, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm B X, dotProduct_comm B Y, hX, hY, mul_zero, add_zero]
lemma normalPart_dot_reconstruct (X Y W Z V : Ambient n) (hD : gramDet X Y ≠ 0)
    (ux uy : ℂ) (hZ : Z = tangentLift X Y ux uy + V) :
    normalPart X Y W ⬝ᵥ Z = normalPart X Y W ⬝ᵥ V := by
  rw [hZ, dotProduct_add, dot_normal_tangentLift X Y _
    (dot_normalPart_left X Y W hD) (dot_normalPart_right X Y W hD), zero_add]
end Gram
section CoordinateCalculus
variable {n : ℕ}
lemma contDiff_coordDeriv {G : Field n} (hG : ContDiff ℝ ∞ G) (v : Base) :
    ContDiff ℝ ∞ (coordDeriv v G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma second_coordDeriv {G : Field n} {p : Base}
    (hG : DifferentiableAt ℝ (fderiv ℝ G) p) (v w : Base) :
    coordDeriv v (coordDeriv w G) p = fderiv ℝ (fderiv ℝ G) p v w := by
  have h := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  change (fderiv ℝ (fun q => (fderiv ℝ G q) w) p) v = _
  rw [h]
  simp
lemma second_coordDeriv_comm {G : Field n} (hG : ContDiff ℝ ∞ G)
    (p v w : Base) : coordDeriv v (coordDeriv w G) p = coordDeriv w (coordDeriv v G) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  rw [second_coordDeriv hd, second_coordDeriv hd]
  exact second_derivative_symmetric
    (fun q => (hG.differentiable (by simp) q).hasFDerivAt) hd.hasFDerivAt v w
public def secondForm (G : Field n) (v w : Base) (p : Base) : Ambient n :=
  normalPart (coordDeriv dx G p) (coordDeriv dy G p) (coordDeriv v (coordDeriv w G) p)
public def connectionX (G : Field n) (v w : Base) (p : Base) : ℂ :=
  liftX (coordDeriv dx G p) (coordDeriv dy G p)
    (coordDeriv dx G p ⬝ᵥ coordDeriv v (coordDeriv w G) p)
    (coordDeriv dy G p ⬝ᵥ coordDeriv v (coordDeriv w G) p)
public def connectionY (G : Field n) (v w : Base) (p : Base) : ℂ :=
  liftY (coordDeriv dx G p) (coordDeriv dy G p)
    (coordDeriv dx G p ⬝ᵥ coordDeriv v (coordDeriv w G) p)
    (coordDeriv dy G p ⬝ᵥ coordDeriv v (coordDeriv w G) p)
public def covector (G Z : Field n) (v : Base) (p : Base) : ℂ := coordDeriv v G p ⬝ᵥ Z p
lemma linearizedMetric_covector {G Z : Field n} (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    linearizedMetric G Z v w p =
      coordDeriv v (covector G Z w) p + coordDeriv w (covector G Z v) p -
        2 * (coordDeriv v (coordDeriv w G) p ⬝ᵥ Z p) := by
  unfold covector
  rw [partial_dot (((contDiff_coordDeriv hG w).differentiable (by simp)).differentiableAt) hZ,
    partial_dot (((contDiff_coordDeriv hG v).differentiable (by simp)).differentiableAt) hZ,
    second_coordDeriv_comm hG p w v]
  unfold linearizedMetric
  ring
lemma linearizedMetric_connection {G Z : Field n} (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    linearizedMetric G Z v w p =
      coordDeriv v (covector G Z w) p + coordDeriv w (covector G Z v) p -
      2 * (connectionX G v w p * covector G Z dx p +
        connectionY G v w p * covector G Z dy p) - 2 * (secondForm G v w p ⬝ᵥ Z p) := by
  rw [linearizedMetric_covector hG hZ]
  unfold connectionX connectionY secondForm covector
  rw [second_dot_split (coordDeriv dx G p) (coordDeriv dy G p)
    (coordDeriv v (coordDeriv w G) p) (Z p)]
  ring
lemma covector_reconstruct {G V : Field n} {ux uy : Scalar} {p : Base}
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hX : coordDeriv dx G p ⬝ᵥ V p = 0) (hY : coordDeriv dy G p ⬝ᵥ V p = 0) :
    let Z : Field n := fun q => tangentLift (coordDeriv dx G q) (coordDeriv dy G q) (ux q) (uy q) + V q
    covector G Z dx p = ux p ∧ covector G Z dy p = uy p := by
  simp only [covector, dotProduct_add, dot_tangentLift_left _ _ hD,
    dot_tangentLift_right _ _ hD, hX, hY, add_zero, and_self]
end CoordinateCalculus
section Phase
variable {n : ℕ}
public def unitMode (τ : ℝ) (p : Base) : ℂ :=
  Complex.exp (Complex.I / (τ : ℂ) * (p.1 : ℂ))
public def oscillate (τ : ℝ) (Z : Field n) : Field n := fun p => unitMode τ p • Z p
lemma unitMode_hasFDerivAt (τ : ℝ) (p : Base) :
    HasFDerivAt (unitMode τ)
      (unitMode τ p • ((Complex.I / (τ : ℂ)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) p := by
  exact ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.const_mul
    (Complex.I / (τ : ℂ))).cexp
lemma coordDeriv_unitMode (τ : ℝ) (p v : Base) :
    coordDeriv v (unitMode τ) p = unitMode τ p * (Complex.I / (τ : ℂ)) * (v.1 : ℂ) := by
  unfold coordDeriv
  rw [(unitMode_hasFDerivAt τ p).fderiv]
  simp [mul_assoc]
lemma coordDeriv_oscillate (τ : ℝ) {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (v : Base) :
    coordDeriv v (oscillate τ Z) p = unitMode τ p •
      (coordDeriv v Z p + ((Complex.I / (τ : ℂ)) * (v.1 : ℂ)) • Z p) := by
  change coordDeriv v (fun q => unitMode τ q • Z q) p = _
  rw [partial_smul (unitMode_hasFDerivAt τ p).differentiableAt hZ, coordDeriv_unitMode]
  simp only [smul_add, smul_smul]
  rw [mul_assoc, add_comm]
public def conjugatedMetric (τ : ℝ) (G Z : Field n) (v w : Base) (p : Base) : ℂ :=
  linearizedMetric G Z v w p + (Complex.I / (τ : ℂ)) *
    ((v.1 : ℂ) * covector G Z w p + (w.1 : ℂ) * covector G Z v p)
lemma linearizedMetric_oscillate (τ : ℝ) {G Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    linearizedMetric G (oscillate τ Z) v w p =
      unitMode τ p * conjugatedMetric τ G Z v w p := by
  unfold conjugatedMetric linearizedMetric covector
  rw [coordDeriv_oscillate τ hZ w, coordDeriv_oscillate τ hZ v]
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul]
  ring
lemma conjugatedMetric_connection (τ : ℝ) {G Z : Field n}
    (hG : ContDiff ℝ ∞ G) {p : Base} (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    conjugatedMetric τ G Z v w p =
      coordDeriv v (covector G Z w) p + coordDeriv w (covector G Z v) p -
      2 * (connectionX G v w p * covector G Z dx p +
        connectionY G v w p * covector G Z dy p) + (Complex.I / (τ : ℂ)) *
      ((v.1 : ℂ) * covector G Z w p + (w.1 : ℂ) * covector G Z v p) -
      2 * (secondForm G v w p ⬝ᵥ Z p) := by
  unfold conjugatedMetric
  rw [linearizedMetric_connection hG hZ]
  ring
end Phase
section Elimination
variable {n : ℕ}
public def reconstruct (G : Field n) (ux uy : Scalar) (V : Field n) : Field n :=
  fun p => tangentLift (coordDeriv dx G p) (coordDeriv dy G p) (ux p) (uy p) + V p
public def connectionTerm (G : Field n) (ux uy : Scalar) (v w : Base) (p : Base) : ℂ :=
  connectionX G v w p * ux p + connectionY G v w p * uy p
lemma covector_reconstruct_eventually {G V : Field n} {ux uy : Scalar} {p : Base}
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V q = 0) :
    covector G (reconstruct G ux uy V) dx =ᶠ[nhds p] ux ∧
      covector G (reconstruct G ux uy V) dy =ᶠ[nhds p] uy := by
  have hh : ∀ᶠ q in nhds p, covector G (reconstruct G ux uy V) dx q = ux q ∧
      covector G (reconstruct G ux uy V) dy q = uy q := by
    filter_upwards [hD, hX, hY] with q hDq hXq hYq
    exact covector_reconstruct hDq hXq hYq
  exact ⟨hh.mono fun _ h => h.1, hh.mono fun _ h => h.2⟩
lemma secondForm_dot_reconstruct {G V : Field n} {ux uy : Scalar} {p : Base}
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0) (v w : Base) :
    secondForm G v w p ⬝ᵥ reconstruct G ux uy V p = secondForm G v w p ⬝ᵥ V p := by
  exact normalPart_dot_reconstruct _ _ _ _ _ hD (ux p) (uy p) rfl
lemma conjugatedMetric_reconstruct_xx (τ : ℝ) {G V : Field n} {ux uy : Scalar}
    (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ (reconstruct G ux uy V) p)
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V q = 0) :
    conjugatedMetric τ G (reconstruct G ux uy V) dx dx p =
      2 * ((Complex.I / (τ : ℂ)) * ux p + coordDeriv dx ux p -
        connectionTerm G ux uy dx dx p - secondForm G dx dx p ⬝ᵥ V p) := by
  obtain ⟨hx, hy⟩ := covector_reconstruct_eventually hD hX hY (ux := ux) (uy := uy)
  rw [conjugatedMetric_connection τ hG hZ, secondForm_dot_reconstruct hD.self_of_nhds]
  simp only [coordDeriv, hx.fderiv_eq, hx.self_of_nhds,
    hy.self_of_nhds, connectionTerm]
  simp only [dx, Complex.ofReal_one, one_mul]
  ring
lemma conjugatedMetric_reconstruct_xy (τ : ℝ) {G V : Field n} {ux uy : Scalar}
    (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ (reconstruct G ux uy V) p)
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V q = 0) :
    conjugatedMetric τ G (reconstruct G ux uy V) dx dy p =
      (Complex.I / (τ : ℂ)) * uy p + coordDeriv dx uy p + coordDeriv dy ux p -
        2 * connectionTerm G ux uy dx dy p - 2 * (secondForm G dx dy p ⬝ᵥ V p) := by
  obtain ⟨hx, hy⟩ := covector_reconstruct_eventually hD hX hY (ux := ux) (uy := uy)
  rw [conjugatedMetric_connection τ hG hZ, secondForm_dot_reconstruct hD.self_of_nhds]
  simp only [coordDeriv, hx.fderiv_eq, hy.fderiv_eq, hx.self_of_nhds,
    hy.self_of_nhds, connectionTerm]
  simp only [dx, dy, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
  ring
lemma conjugatedMetric_reconstruct_yy (τ : ℝ) {G V : Field n} {ux uy : Scalar}
    (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ (reconstruct G ux uy V) p)
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V q = 0) :
    conjugatedMetric τ G (reconstruct G ux uy V) dy dy p =
      2 * (coordDeriv dy uy p - connectionTerm G ux uy dy dy p -
        secondForm G dy dy p ⬝ᵥ V p) := by
  obtain ⟨hx, hy⟩ := covector_reconstruct_eventually hD hX hY (ux := ux) (uy := uy)
  rw [conjugatedMetric_connection τ hG hZ, secondForm_dot_reconstruct hD.self_of_nhds]
  simp only [coordDeriv, hy.fderiv_eq, hx.self_of_nhds,
    hy.self_of_nhds, connectionTerm]
  simp only [dy, Complex.ofReal_zero, zero_mul, add_zero, mul_zero]
  ring
public def goodSecond (G : Field n) : Field n := secondForm G dy dy
public def secondRatio (G : Field n) (v w : Base) (p : Base) : ℂ :=
  (secondForm G v w p ⬝ᵥ goodSecond G p) / (goodSecond G p ⬝ᵥ goodSecond G p)
public def normalElimination (G V₀ : Field n) (ux uy hyy : Scalar) : Field n := fun p =>
  V₀ p + ((coordDeriv dy uy p - connectionTerm G ux uy dy dy p - hyy p / 2) /
    (goodSecond G p ⬝ᵥ goodSecond G p)) • goodSecond G p
lemma dot_normalElimination (G V₀ : Field n) (ux uy hyy : Scalar) (p v w : Base) :
    secondForm G v w p ⬝ᵥ normalElimination G V₀ ux uy hyy p =
      secondForm G v w p ⬝ᵥ V₀ p + secondRatio G v w p *
        (coordDeriv dy uy p - connectionTerm G ux uy dy dy p - hyy p / 2) := by
  simp only [normalElimination, dotProduct_add, dotProduct_smul, smul_eq_mul, secondRatio]
  ring
lemma dot_normalElimination_yy (G V₀ : Field n) (ux uy hyy : Scalar) (p : Base)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0)
    (hV : goodSecond G p ⬝ᵥ V₀ p = 0) :
    secondForm G dy dy p ⬝ᵥ normalElimination G V₀ ux uy hyy p =
      coordDeriv dy uy p - connectionTerm G ux uy dy dy p - hyy p / 2 := by
  rw [dot_normalElimination]
  change goodSecond G p ⬝ᵥ V₀ p +
    (goodSecond G p ⬝ᵥ goodSecond G p) / (goodSecond G p ⬝ᵥ goodSecond G p) * _ = _
  rw [hV, div_self hb, one_mul, zero_add]
lemma normalElimination_perp {G V₀ : Field n} {ux uy hyy : Scalar} {p : Base}
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hX : coordDeriv dx G p ⬝ᵥ V₀ p = 0)
    (hY : coordDeriv dy G p ⬝ᵥ V₀ p = 0) :
    coordDeriv dx G p ⬝ᵥ normalElimination G V₀ ux uy hyy p = 0 ∧
    coordDeriv dy G p ⬝ᵥ normalElimination G V₀ ux uy hyy p = 0 := by
  simp only [normalElimination, dotProduct_add, dotProduct_smul, smul_eq_mul, hX, hY,
    goodSecond, secondForm, dot_normalPart_left _ _ _ hD, dot_normalPart_right _ _ _ hD,
    mul_zero, zero_add, and_self]
lemma normalElimination_perp_eventually {G V₀ : Field n} {ux uy hyy : Scalar} {p : Base}
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V₀ q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V₀ q = 0) :
    (∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ normalElimination G V₀ ux uy hyy q = 0) ∧
    (∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ normalElimination G V₀ ux uy hyy q = 0) := by
  have hh : ∀ᶠ q in nhds p,
      coordDeriv dx G q ⬝ᵥ normalElimination G V₀ ux uy hyy q = 0 ∧
      coordDeriv dy G q ⬝ᵥ normalElimination G V₀ ux uy hyy q = 0 := by
    filter_upwards [hD, hX, hY] with q hd hx hy
    exact normalElimination_perp hd hx hy
  exact ⟨hh.mono fun _ h => h.1, hh.mono fun _ h => h.2⟩
public def reducedLx (G : Field n) (ux uy : Scalar) (p : Base) : ℂ :=
  coordDeriv dx ux p - connectionTerm G ux uy dx dx p -
    secondRatio G dx dx p * (coordDeriv dy uy p - connectionTerm G ux uy dy dy p)
public def reducedLy (G : Field n) (ux uy : Scalar) (p : Base) : ℂ :=
  coordDeriv dx uy p + coordDeriv dy ux p - 2 * connectionTerm G ux uy dx dy p -
    2 * secondRatio G dx dy p * (coordDeriv dy uy p - connectionTerm G ux uy dy dy p)
public def reducedKx (G V₀ : Field n) (hxx hyy : Scalar) (p : Base) : ℂ :=
  hxx p / 2 + secondForm G dx dx p ⬝ᵥ V₀ p - secondRatio G dx dx p * hyy p / 2
public def reducedKy (G V₀ : Field n) (hxy hyy : Scalar) (p : Base) : ℂ :=
  hxy p + 2 * (secondForm G dx dy p ⬝ᵥ V₀ p) - secondRatio G dx dy p * hyy p
theorem normalElimination_residual (τ : ℝ) {G V₀ : Field n} {ux uy hxx hxy hyy : Scalar}
    (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ (reconstruct G ux uy (normalElimination G V₀ ux uy hyy)) p)
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V₀ q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V₀ q = 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0)
    (hV : goodSecond G p ⬝ᵥ V₀ p = 0) :
    let Z := reconstruct G ux uy (normalElimination G V₀ ux uy hyy)
    (conjugatedMetric τ G Z dx dx p - hxx p =
      2 * ((Complex.I / (τ : ℂ)) * ux p + reducedLx G ux uy p - reducedKx G V₀ hxx hyy p)) ∧
    (conjugatedMetric τ G Z dx dy p - hxy p =
      (Complex.I / (τ : ℂ)) * uy p + reducedLy G ux uy p - reducedKy G V₀ hxy hyy p) ∧
    conjugatedMetric τ G Z dy dy p = hyy p := by
  obtain ⟨hx, hy⟩ := normalElimination_perp_eventually hD hX hY
    (ux := ux) (uy := uy) (hyy := hyy)
  constructor
  · rw [conjugatedMetric_reconstruct_xx τ hG hZ hD hx hy, dot_normalElimination]
    unfold reducedLx reducedKx
    ring
  constructor
  · rw [conjugatedMetric_reconstruct_xy τ hG hZ hD hx hy, dot_normalElimination]
    unfold reducedLy reducedKy
    ring
  · rw [conjugatedMetric_reconstruct_yy τ hG hZ hD hx hy,
      dot_normalElimination_yy G V₀ ux uy hyy p hb hV]
    ring
end Elimination
section Parametrix
variable {n : ℕ}
public def firstCovectorX (τ : ℝ) (G V₀ : Field n) (hxx hyy : Scalar) : Scalar :=
  fun p => ((τ : ℂ) / Complex.I) * reducedKx G V₀ hxx hyy p
public def firstCovectorY (τ : ℝ) (G V₀ : Field n) (hxy hyy : Scalar) : Scalar :=
  fun p => ((τ : ℂ) / Complex.I) * reducedKy G V₀ hxy hyy p
public def firstParametrix (τ : ℝ) (G V₀ : Field n) (hxx hxy hyy : Scalar) : Field n :=
  let ux := firstCovectorX τ G V₀ hxx hyy
  let uy := firstCovectorY τ G V₀ hxy hyy
  reconstruct G ux uy (normalElimination G V₀ ux uy hyy)
lemma conjugating_inverse {τ : ℝ} (hτ : τ ≠ 0) :
    (Complex.I / (τ : ℂ)) * ((τ : ℂ) / Complex.I) = 1 := by
  have htc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  field_simp
lemma firstParametrix_residual {τ : ℝ} (hτ : τ ≠ 0) {G V₀ : Field n}
    {hxx hxy hyy : Scalar} (hG : ContDiff ℝ ∞ G) {p : Base}
    (hZ : DifferentiableAt ℝ (firstParametrix τ G V₀ hxx hxy hyy) p)
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V₀ q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V₀ q = 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0)
    (hV : goodSecond G p ⬝ᵥ V₀ p = 0) :
    let ux := firstCovectorX τ G V₀ hxx hyy
    let uy := firstCovectorY τ G V₀ hxy hyy
    let Z := firstParametrix τ G V₀ hxx hxy hyy
    (conjugatedMetric τ G Z dx dx p - hxx p = 2 * reducedLx G ux uy p) ∧
    (conjugatedMetric τ G Z dx dy p - hxy p = reducedLy G ux uy p) ∧
    conjugatedMetric τ G Z dy dy p = hyy p := by
  obtain ⟨hxx', hxy', hyy'⟩ := normalElimination_residual τ hG hZ hD hX hY hb hV
    (hxx := hxx) (hxy := hxy) (hyy := hyy)
  refine ⟨hxx'.trans ?_, hxy'.trans ?_, hyy'⟩
  · simp only [firstCovectorX, ← mul_assoc, conjugating_inverse hτ, one_mul]
    ring
  · simp only [firstCovectorY, ← mul_assoc, conjugating_inverse hτ, one_mul]
    ring
end Parametrix
section SmoothFormulas
variable {n : ℕ}
lemma contDiffAt_dot {F G : Field n} {p : Base}
    (hF : ContDiffAt ℝ ∞ F p) (hG : ContDiffAt ℝ ∞ G p) :
    ContDiffAt ℝ ∞ (fun q => F q ⬝ᵥ G q) p := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hF i).mul (contDiffAt_pi.mp hG i)
lemma contDiffAt_cdiv {a b : Scalar} {p : Base}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hne : b p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => a q / b q) p := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.fun_inv hne)
lemma contDiffAt_coordDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Base → E} {p : Base} (hG : ContDiffAt ℝ ∞ G p) (v : Base) :
    ContDiffAt ℝ ∞ (coordDeriv v G) p :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
lemma contDiffAt_gramDet {X Y : Field n} {p : Base}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p) :
    ContDiffAt ℝ ∞ (fun q => gramDet (X q) (Y q)) p :=
  ((contDiffAt_dot hX hX).mul (contDiffAt_dot hY hY)).sub ((contDiffAt_dot hX hY).pow 2)
lemma contDiffAt_liftX {X Y : Field n} {ux uy : Scalar} {p : Base}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => liftX (X q) (Y q) (ux q) (uy q)) p :=
  contDiffAt_cdiv (((contDiffAt_dot hY hY).mul hx).sub ((contDiffAt_dot hX hY).mul hy))
    (contDiffAt_gramDet hX hY) hD
lemma contDiffAt_liftY {X Y : Field n} {ux uy : Scalar} {p : Base}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => liftY (X q) (Y q) (ux q) (uy q)) p :=
  contDiffAt_cdiv (((contDiffAt_dot hX hX).mul hy).sub ((contDiffAt_dot hX hY).mul hx))
    (contDiffAt_gramDet hX hY) hD
lemma contDiffAt_tangentLift {X Y : Field n} {ux uy : Scalar} {p : Base}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => tangentLift (X q) (Y q) (ux q) (uy q)) p :=
  ((contDiffAt_liftX hX hY hx hy hD).smul hX).add ((contDiffAt_liftY hX hY hx hy hD).smul hY)
lemma contDiffAt_normalPart {X Y W : Field n} {p : Base}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p) (hW : ContDiffAt ℝ ∞ W p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => normalPart (X q) (Y q) (W q)) p :=
  hW.sub (contDiffAt_tangentLift hX hY (contDiffAt_dot hX hW) (contDiffAt_dot hY hW) hD)
lemma contDiffAt_secondForm {G : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0) (v w : Base) :
    ContDiffAt ℝ ∞ (secondForm G v w) p :=
  contDiffAt_normalPart (contDiffAt_coordDeriv hG dx) (contDiffAt_coordDeriv hG dy)
    (contDiffAt_coordDeriv (contDiffAt_coordDeriv hG w) v) hD
lemma contDiffAt_connectionX {G : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0) (v w : Base) :
    ContDiffAt ℝ ∞ (connectionX G v w) p := by
  have hX := contDiffAt_coordDeriv hG dx
  have hY := contDiffAt_coordDeriv hG dy
  have hSec := contDiffAt_coordDeriv (contDiffAt_coordDeriv hG w) v
  exact contDiffAt_liftX hX hY (contDiffAt_dot hX hSec) (contDiffAt_dot hY hSec) hD
lemma contDiffAt_connectionY {G : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0) (v w : Base) :
    ContDiffAt ℝ ∞ (connectionY G v w) p := by
  have hX := contDiffAt_coordDeriv hG dx
  have hY := contDiffAt_coordDeriv hG dy
  have hSec := contDiffAt_coordDeriv (contDiffAt_coordDeriv hG w) v
  exact contDiffAt_liftY hX hY (contDiffAt_dot hX hSec) (contDiffAt_dot hY hSec) hD
lemma contDiffAt_connectionTerm {G : Field n} {ux uy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0) (v w : Base) :
    ContDiffAt ℝ ∞ (connectionTerm G ux uy v w) p :=
  ((contDiffAt_connectionX hG hD v w).mul hx).add ((contDiffAt_connectionY hG hD v w).mul hy)
lemma contDiffAt_secondRatio {G : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) (v w : Base) :
    ContDiffAt ℝ ∞ (secondRatio G v w) p :=
  contDiffAt_cdiv (contDiffAt_dot (contDiffAt_secondForm hG hD v w)
    (contDiffAt_secondForm hG hD dy dy))
    (contDiffAt_dot (contDiffAt_secondForm hG hD dy dy) (contDiffAt_secondForm hG hD dy dy)) hb
lemma contDiffAt_reconstruct {G V : Field n} {ux uy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0) :
    ContDiffAt ℝ ∞ (reconstruct G ux uy V) p :=
  (contDiffAt_tangentLift (contDiffAt_coordDeriv hG dx) (contDiffAt_coordDeriv hG dy) hx hy hD).add hV
lemma contDiffAt_normalElimination {G V : Field n} {ux uy hyy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p) (hyy' : ContDiffAt ℝ ∞ hyy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (normalElimination G V ux uy hyy) p := by
  have hB := contDiffAt_secondForm hG hD dy dy
  exact hV.add ((contDiffAt_cdiv
    (((contDiffAt_coordDeriv hy dy).sub (contDiffAt_connectionTerm hG hx hy hD dy dy)).sub
      (hyy'.div_const 2)) (contDiffAt_dot hB hB) hb).smul hB)
lemma contDiffAt_reducedKx {G V : Field n} {hxx hyy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p)
    (hxx' : ContDiffAt ℝ ∞ hxx p) (hyy' : ContDiffAt ℝ ∞ hyy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (reducedKx G V hxx hyy) p :=
  ((hxx'.div_const 2).add (contDiffAt_dot (contDiffAt_secondForm hG hD dx dx) hV)).sub
    (((contDiffAt_secondRatio hG hD hb dx dx).mul hyy').div_const 2)
lemma contDiffAt_reducedKy {G V : Field n} {hxy hyy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p)
    (hxy' : ContDiffAt ℝ ∞ hxy p) (hyy' : ContDiffAt ℝ ∞ hyy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (reducedKy G V hxy hyy) p :=
  (hxy'.add (contDiffAt_const.mul (contDiffAt_dot (contDiffAt_secondForm hG hD dx dy) hV))).sub
    ((contDiffAt_secondRatio hG hD hb dx dy).mul hyy')
lemma contDiffAt_firstParametrix (τ : ℝ) {G V : Field n} {hxx hxy hyy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p)
    (hxx' : ContDiffAt ℝ ∞ hxx p) (hxy' : ContDiffAt ℝ ∞ hxy p)
    (hyy' : ContDiffAt ℝ ∞ hyy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (firstParametrix τ G V hxx hxy hyy) p := by
  have hx : ContDiffAt ℝ ∞ (firstCovectorX τ G V hxx hyy) p :=
    contDiffAt_const.mul (contDiffAt_reducedKx hG hV hxx' hyy' hD hb)
  have hy : ContDiffAt ℝ ∞ (firstCovectorY τ G V hxy hyy) p :=
    contDiffAt_const.mul (contDiffAt_reducedKy hG hV hxy' hyy' hD hb)
  exact contDiffAt_reconstruct hG
    (contDiffAt_normalElimination hG hV hx hy hyy' hD hb) hx hy hD
end SmoothFormulas
section LinearStructure
variable {n : ℕ}
lemma partial_const_mul {a : ℂ} {f : Scalar} {p : Base}
    (hf : DifferentiableAt ℝ f p) (v : Base) :
    coordDeriv v (fun q => a * f q) p = a * coordDeriv v f p := by
  have hh := (hf.hasFDerivAt.const_mul a).fderiv
  simp only [coordDeriv, hh, smul_apply, smul_eq_mul]
lemma tangentLift_mul (X Y : Ambient n) (a ux uy : ℂ) :
    tangentLift X Y (a * ux) (a * uy) = a • tangentLift X Y ux uy := by
  have hx : liftX X Y (a * ux) (a * uy) = a * liftX X Y ux uy := by
    unfold liftX
    ring
  have hy : liftY X Y (a * ux) (a * uy) = a * liftY X Y ux uy := by
    unfold liftY
    ring
  simp only [tangentLift, hx, hy, smul_add, smul_smul]
lemma connectionTerm_mul (G : Field n) (ux uy : Scalar) (p v w : Base) (a : ℂ) :
    connectionTerm G (fun q => a * ux q) (fun q => a * uy q) v w p =
      a * connectionTerm G ux uy v w p := by
  unfold connectionTerm
  ring
lemma reducedLx_mul (G : Field n) {ux uy : Scalar} {p : Base}
    (hx : DifferentiableAt ℝ ux p) (hy : DifferentiableAt ℝ uy p) (a : ℂ) :
    reducedLx G (fun q => a * ux q) (fun q => a * uy q) p = a * reducedLx G ux uy p := by
  unfold reducedLx
  rw [partial_const_mul hx, partial_const_mul hy, connectionTerm_mul, connectionTerm_mul]
  ring
lemma reducedLy_mul (G : Field n) {ux uy : Scalar} {p : Base}
    (hx : DifferentiableAt ℝ ux p) (hy : DifferentiableAt ℝ uy p) (a : ℂ) :
    reducedLy G (fun q => a * ux q) (fun q => a * uy q) p = a * reducedLy G ux uy p := by
  unfold reducedLy
  rw [partial_const_mul hx, partial_const_mul hy, partial_const_mul hy,
    connectionTerm_mul, connectionTerm_mul]
  ring
lemma conjugatedMetric_sub (τ : ℝ) (G : Field n) {Z W : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (hW : DifferentiableAt ℝ W p) (v w : Base) :
    conjugatedMetric τ G (fun q => Z q - W q) v w p =
      conjugatedMetric τ G Z v w p - conjugatedMetric τ G W v w p := by
  unfold conjugatedMetric linearizedMetric covector
  rw [partial_sub hZ hW, partial_sub hZ hW]
  simp only [dotProduct_sub]
  ring
lemma contDiffAt_conjugatedMetric (τ : ℝ) {G Z : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hZ : ContDiffAt ℝ ∞ Z p) (v w : Base) :
    ContDiffAt ℝ ∞ (conjugatedMetric τ G Z v w) p := by
  have hX := contDiffAt_coordDeriv hG v
  have hY := contDiffAt_coordDeriv hG w
  have hZv := contDiffAt_coordDeriv hZ v
  have hZw := contDiffAt_coordDeriv hZ w
  exact ((contDiffAt_dot hX hZw).add (contDiffAt_dot hY hZv)).add
    (contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_dot hY hZ)).add
      (contDiffAt_const.mul (contDiffAt_dot hX hZ))))
public abbrev Tensor := Base → Fin 3 → ℂ
public def tensorOf (hxx hxy hyy : Scalar) : Tensor := fun p => ![hxx p, hxy p, hyy p]
public def component (h : Tensor) (i : Fin 3) : Scalar := fun p => h p i
public def conjugatedD (τ : ℝ) (G Z : Field n) : Tensor :=
  tensorOf (conjugatedMetric τ G Z dx dx) (conjugatedMetric τ G Z dx dy)
    (conjugatedMetric τ G Z dy dy)
public def initialAmplitude (τ : ℝ) (G V : Field n) (h : Tensor) : Field n :=
  firstParametrix τ G V (component h 0) (component h 1) (component h 2)
public def zeroParametrix (τ : ℝ) (G : Field n) (h : Tensor) : Field n :=
  initialAmplitude τ G (fun _ => 0) h
public def residual (τ : ℝ) (G : Field n) (h : Tensor) (Z : Field n) : Tensor :=
  fun p => conjugatedD τ G Z p - h p
public def modeApprox (τ : ℝ) (G V : Field n) (h : Tensor) : ℕ → Field n
  | 0 => initialAmplitude τ G V h
  | j + 1 => fun p => modeApprox τ G V h j p -
      zeroParametrix τ G (residual τ G h (modeApprox τ G V h j)) p
lemma contDiffAt_initialAmplitude (τ : ℝ) {G V : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (initialAmplitude τ G V h) p :=
  contDiffAt_firstParametrix τ hG hV (contDiffAt_pi.mp hh 0) (contDiffAt_pi.mp hh 1)
    (contDiffAt_pi.mp hh 2) hD hb
lemma contDiffAt_zeroParametrix (τ : ℝ) {G : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (zeroParametrix τ G h) p :=
  contDiffAt_initialAmplitude τ hG contDiffAt_const hh hD hb
lemma contDiffAt_conjugatedD (τ : ℝ) {G Z : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hZ : ContDiffAt ℝ ∞ Z p) :
    ContDiffAt ℝ ∞ (conjugatedD τ G Z) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_conjugatedMetric τ hG hZ dx dx
  · exact contDiffAt_conjugatedMetric τ hG hZ dx dy
  · exact contDiffAt_conjugatedMetric τ hG hZ dy dy
lemma contDiffAt_residual (τ : ℝ) {G Z : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hZ : ContDiffAt ℝ ∞ Z p) (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (residual τ G h Z) p :=
  (contDiffAt_conjugatedD τ hG hZ).sub hh
lemma contDiffAt_modeApprox (τ : ℝ) {G V : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) (j : ℕ) :
    ContDiffAt ℝ ∞ (modeApprox τ G V h j) p := by
  induction j with
  | zero => exact contDiffAt_initialAmplitude τ hG hV hh hD hb
  | succ j ih => exact ih.sub (contDiffAt_zeroParametrix τ hG (contDiffAt_residual τ hG ih hh) hD hb)
lemma conjugatedD_sub (τ : ℝ) (G : Field n) {Z W : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (hW : DifferentiableAt ℝ W p) :
    conjugatedD τ G (fun q => Z q - W q) p = conjugatedD τ G Z p - conjugatedD τ G W p := by
  ext i
  fin_cases i <;> simp [conjugatedD, tensorOf, conjugatedMetric_sub τ G hZ hW]
theorem residual_modeApprox_succ (τ : ℝ) {G V : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) (j : ℕ) :
    residual τ G h (modeApprox τ G V h (j + 1)) p =
      - residual τ G (residual τ G h (modeApprox τ G V h j))
        (zeroParametrix τ G (residual τ G h (modeApprox τ G V h j))) p := by
  have hZ := contDiffAt_modeApprox τ hG hV hh hD hb j
  have hW := contDiffAt_zeroParametrix τ hG (contDiffAt_residual τ hG hZ hh) hD hb
  simp only [modeApprox, residual,
    conjugatedD_sub τ G (hZ.differentiableAt (by simp)) (hW.differentiableAt (by simp))]
  abel
public def errorGenerator (G V : Field n) (h : Tensor) : Tensor :=
  let kx := reducedKx G V (component h 0) (component h 2)
  let ky := reducedKy G V (component h 1) (component h 2)
  tensorOf (fun p => 2 * reducedLx G kx ky p) (reducedLy G kx ky) (fun _ => 0)
lemma contDiffAt_reducedLx {G : Field n} {ux uy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (reducedLx G ux uy) p := by
  exact ((contDiffAt_coordDeriv hx dx).sub (contDiffAt_connectionTerm hG hx hy hD dx dx)).sub
    ((contDiffAt_secondRatio hG hD hb dx dx).mul
      ((contDiffAt_coordDeriv hy dy).sub (contDiffAt_connectionTerm hG hx hy hD dy dy)))
lemma contDiffAt_reducedLy {G : Field n} {ux uy : Scalar} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (reducedLy G ux uy) p := by
  exact (((contDiffAt_coordDeriv hy dx).add (contDiffAt_coordDeriv hx dy)).sub
    (contDiffAt_const.mul (contDiffAt_connectionTerm hG hx hy hD dx dy))).sub
    ((contDiffAt_const.mul (contDiffAt_secondRatio hG hD hb dx dy)).mul
      ((contDiffAt_coordDeriv hy dy).sub (contDiffAt_connectionTerm hG hx hy hD dy dy)))
lemma contDiffAt_errorGenerator {G V : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    ContDiffAt ℝ ∞ (errorGenerator G V h) p := by
  have hx := contDiffAt_reducedKx hG hV (contDiffAt_pi.mp hh 0) (contDiffAt_pi.mp hh 2) hD hb
  have hy := contDiffAt_reducedKy hG hV (contDiffAt_pi.mp hh 1) (contDiffAt_pi.mp hh 2) hD hb
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_const.mul (contDiffAt_reducedLx hG hx hy hD hb)
  · exact contDiffAt_reducedLy hG hx hy hD hb
  · exact contDiffAt_const
theorem residual_initialAmplitude {τ : ℝ} (hτ : τ ≠ 0) {G V : Field n}
    {h : Tensor} (hG : ContDiff ℝ ∞ G) {p : Base}
    (hVsm : ContDiffAt ℝ ∞ V p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V q = 0)
    (hY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V q = 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0)
    (hV : goodSecond G p ⬝ᵥ V p = 0) :
    residual τ G h (initialAmplitude τ G V h) p =
      ((τ : ℂ) / Complex.I) • errorGenerator G V h p := by
  have hs := contDiffAt_initialAmplitude τ hG.contDiffAt hVsm hh hD.self_of_nhds hb
  have hx := contDiffAt_reducedKx hG.contDiffAt hVsm (contDiffAt_pi.mp hh 0)
    (contDiffAt_pi.mp hh 2) hD.self_of_nhds hb
  have hy := contDiffAt_reducedKy hG.contDiffAt hVsm (contDiffAt_pi.mp hh 1)
    (contDiffAt_pi.mp hh 2) hD.self_of_nhds hb
  obtain ⟨hxx, hxy, hyy⟩ := firstParametrix_residual hτ hG
    (hs.differentiableAt (by simp)) hD hX hY hb hV
  have hlx := reducedLx_mul G (hx.differentiableAt (by simp))
    (hy.differentiableAt (by simp)) ((τ : ℂ) / Complex.I)
  have hly := reducedLy_mul G (hx.differentiableAt (by simp))
    (hy.differentiableAt (by simp)) ((τ : ℂ) / Complex.I)
  unfold firstCovectorX firstCovectorY component at hxx hxy
  rw [hlx] at hxx
  rw [hly] at hxy
  unfold component at hyy
  unfold residual conjugatedD initialAmplitude errorGenerator component
  ext i
  fin_cases i
  · simpa [residual, conjugatedD, tensorOf, initialAmplitude, errorGenerator,
      mul_assoc, mul_left_comm] using hxx
  · simpa [residual, conjugatedD, tensorOf, initialAmplitude, errorGenerator] using hxy
  · simp [tensorOf, hyy]
lemma reducedKx_zero_mul (G : Field n) (hxx hyy : Scalar) (a : ℂ) :
    reducedKx G (fun _ => 0) (fun q => a * hxx q) (fun q => a * hyy q) =
      fun q => a * reducedKx G (fun _ => 0) hxx hyy q := by
  funext q
  simp only [reducedKx, dotProduct_zero]
  ring
lemma reducedKy_zero_mul (G : Field n) (hxy hyy : Scalar) (a : ℂ) :
    reducedKy G (fun _ => 0) (fun q => a * hxy q) (fun q => a * hyy q) =
      fun q => a * reducedKy G (fun _ => 0) hxy hyy q := by
  funext q
  simp only [reducedKy, dotProduct_zero]
  ring
lemma errorGenerator_zero_mul (G : Field n) {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) (a : ℂ) :
    errorGenerator G (fun _ => 0) (fun q => a • h q) p =
      a • errorGenerator G (fun _ => 0) h p := by
  have hx := contDiffAt_reducedKx (V := fun _ => 0) hG contDiffAt_const (contDiffAt_pi.mp hh 0)
    (contDiffAt_pi.mp hh 2) hD hb
  have hy := contDiffAt_reducedKy (V := fun _ => 0) hG contDiffAt_const (contDiffAt_pi.mp hh 1)
    (contDiffAt_pi.mp hh 2) hD hb
  have hcx (i : Fin 3) : component (fun q => a • h q) i = fun q => a * component h i q := rfl
  simp only [errorGenerator, hcx, reducedKx_zero_mul, reducedKy_zero_mul]
  ext i
  fin_cases i
  · simp [tensorOf]
    unfold component
    rw [reducedLx_mul G (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)) a]
    ring
  · simp [tensorOf]
    exact reducedLy_mul G (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)) a
  · simp [tensorOf]
lemma reducedLx_congr (G : Field n) {ux uy vx vy : Scalar} {p : Base}
    (hx : ux =ᶠ[nhds p] vx) (hy : uy =ᶠ[nhds p] vy) :
    reducedLx G ux uy p = reducedLx G vx vy p := by
  simp only [reducedLx, coordDeriv, hx.fderiv_eq, hy.fderiv_eq, connectionTerm,
    hx.self_of_nhds, hy.self_of_nhds]
lemma reducedLy_congr (G : Field n) {ux uy vx vy : Scalar} {p : Base}
    (hx : ux =ᶠ[nhds p] vx) (hy : uy =ᶠ[nhds p] vy) :
    reducedLy G ux uy p = reducedLy G vx vy p := by
  simp only [reducedLy, coordDeriv, hx.fderiv_eq, hy.fderiv_eq, connectionTerm,
    hx.self_of_nhds, hy.self_of_nhds]
lemma errorGenerator_congr (G V : Field n) {h k : Tensor} {p : Base}
    (he : h =ᶠ[nhds p] k) : errorGenerator G V h p = errorGenerator G V k p := by
  have hx : reducedKx G V (component h 0) (component h 2) =ᶠ[nhds p]
      reducedKx G V (component k 0) (component k 2) := by
    filter_upwards [he] with q hq
    simp only [reducedKx, component, hq]
  have hy : reducedKy G V (component h 1) (component h 2) =ᶠ[nhds p]
      reducedKy G V (component k 1) (component k 2) := by
    filter_upwards [he] with q hq
    simp only [reducedKy, component, hq]
  unfold errorGenerator tensorOf
  dsimp only
  rw [reducedLx_congr G hx hy, reducedLy_congr G hx hy]
public def errorHierarchy (G V : Field n) (h : Tensor) : ℕ → Tensor
  | 0 => errorGenerator G V h
  | j + 1 => errorGenerator G (fun _ => 0) (errorHierarchy G V h j)
lemma contDiffAt_errorHierarchy {G V : Field n} {h : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hh : ContDiffAt ℝ ∞ h p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) (j : ℕ) :
    ContDiffAt ℝ ∞ (errorHierarchy G V h j) p := by
  induction j with
  | zero => exact contDiffAt_errorGenerator hG hV hh hD hb
  | succ j ih => exact contDiffAt_errorGenerator hG contDiffAt_const ih hD hb
theorem residual_modeApprox_power {τ : ℝ} (hτ : τ ≠ 0) {G V : Field n}
    {h : Tensor} (hG : ContDiff ℝ ∞ G) {U : Set Base} (hU : IsOpen U)
    (hVsm : ContDiffOn ℝ ∞ V U) (hh : ContDiffOn ℝ ∞ h U)
    (hD : ∀ q ∈ U, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0)
    (hX : ∀ q ∈ U, coordDeriv dx G q ⬝ᵥ V q = 0)
    (hY : ∀ q ∈ U, coordDeriv dy G q ⬝ᵥ V q = 0)
    (hb : ∀ q ∈ U, goodSecond G q ⬝ᵥ goodSecond G q ≠ 0)
    (hV : ∀ q ∈ U, goodSecond G q ⬝ᵥ V q = 0) (j : ℕ) :
    ∀ p ∈ U, residual τ G h (modeApprox τ G V h j) p =
      ((-((τ : ℂ) / Complex.I)) ^ j * ((τ : ℂ) / Complex.I)) • errorHierarchy G V h j p := by
  have hDe (p : Base) (hp : p ∈ U) : ∀ᶠ q in nhds p, gramDet (coordDeriv dx G q) (coordDeriv dy G q) ≠ 0 :=
    by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hD q hq
  have hXe (p : Base) (hp : p ∈ U) : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ V q = 0 :=
    by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hX q hq
  have hYe (p : Base) (hp : p ∈ U) : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ V q = 0 :=
    by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hY q hq
  have hvAt (p : Base) (hp : p ∈ U) : ContDiffAt ℝ ∞ V p := (hVsm p hp).contDiffAt (hU.mem_nhds hp)
  have hhAt (p : Base) (hp : p ∈ U) : ContDiffAt ℝ ∞ h p := (hh p hp).contDiffAt (hU.mem_nhds hp)
  induction j with
  | zero =>
    intro p hp
    simpa only [modeApprox, errorHierarchy, pow_zero, one_mul] using
      residual_initialAmplitude hτ hG (hvAt p hp) (hhAt p hp) (hDe p hp)
        (hXe p hp) (hYe p hp) (hb p hp) (hV p hp)
  | succ j ih =>
    intro p hp
    let a : ℂ := (-((τ : ℂ) / Complex.I)) ^ j * ((τ : ℂ) / Complex.I)
    have hre : residual τ G h (modeApprox τ G V h j) =ᶠ[nhds p]
        fun q => a • errorHierarchy G V h j q := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih q hq
    have hs := contDiffAt_modeApprox τ hG.contDiffAt (hvAt p hp) (hhAt p hp) (hD p hp) (hb p hp) j
    have hr := contDiffAt_residual τ hG.contDiffAt hs (hhAt p hp)
    have hzeroX : ∀ᶠ q in nhds p, coordDeriv dx G q ⬝ᵥ (0 : Ambient n) = 0 :=
      Filter.Eventually.of_forall fun q => dotProduct_zero _
    have hzeroY : ∀ᶠ q in nhds p, coordDeriv dy G q ⬝ᵥ (0 : Ambient n) = 0 :=
      Filter.Eventually.of_forall fun q => dotProduct_zero _
    rw [residual_modeApprox_succ τ hG.contDiffAt (hvAt p hp) (hhAt p hp) (hD p hp) (hb p hp)]
    rw [show zeroParametrix τ G (residual τ G h (modeApprox τ G V h j)) =
      initialAmplitude τ G (fun _ => 0) (residual τ G h (modeApprox τ G V h j)) from rfl]
    rw [residual_initialAmplitude hτ hG contDiffAt_const hr (hDe p hp)
      hzeroX hzeroY (hb p hp) (dotProduct_zero _)]
    rw [errorGenerator_congr G (fun _ => 0) hre]
    rw [errorGenerator_zero_mul G hG.contDiffAt
      (contDiffAt_errorHierarchy hG.contDiffAt (hvAt p hp) (hhAt p hp) (hD p hp) (hb p hp) j)
      (hD p hp) (hb p hp) a]
    simp only [smul_smul, ← neg_smul, errorHierarchy]
    congr 1
    dsimp [a]
    ring
public def freeCorrection (G V : Field n) : Field n :=
  let kx := reducedKx G V (fun _ => 0) (fun _ => 0)
  let ky := reducedKy G V (fun _ => 0) (fun _ => 0)
  fun p => tangentLift (coordDeriv dx G p) (coordDeriv dy G p) (kx p) (ky p) +
    ((coordDeriv dy ky p - connectionTerm G kx ky dy dy p) /
      (goodSecond G p ⬝ᵥ goodSecond G p)) • goodSecond G p
lemma initialAmplitude_free (τ : ℝ) {G V : Field n} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    initialAmplitude τ G V (fun _ => 0) p =
      V p + ((τ : ℂ) / Complex.I) • freeCorrection G V p := by
  have hy : ContDiffAt ℝ ∞ (reducedKy G V (fun _ => 0) (fun _ => 0)) p :=
    contDiffAt_reducedKy hG hV contDiffAt_const contDiffAt_const hD hb
  unfold initialAmplitude firstParametrix firstCovectorX firstCovectorY
    reconstruct normalElimination freeCorrection component
  dsimp only [Pi.zero_apply]
  rw [partial_const_mul (hy.differentiableAt (by simp)), connectionTerm_mul, tangentLift_mul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma initialAmplitude_congr (τ : ℝ) (G : Field n) {V W : Field n} {h k : Tensor} {p : Base}
    (hv : V =ᶠ[nhds p] W) (hh : h =ᶠ[nhds p] k) :
    initialAmplitude τ G V h p = initialAmplitude τ G W k p := by
  have hx : firstCovectorX τ G V (component h 0) (component h 2) =ᶠ[nhds p]
      firstCovectorX τ G W (component k 0) (component k 2) := by
    filter_upwards [hv, hh] with q hvq hhq
    simp only [firstCovectorX, reducedKx, component, hvq, hhq]
  have hy : firstCovectorY τ G V (component h 1) (component h 2) =ᶠ[nhds p]
      firstCovectorY τ G W (component k 1) (component k 2) := by
    filter_upwards [hv, hh] with q hvq hhq
    simp only [firstCovectorY, reducedKy, component, hvq, hhq]
  unfold initialAmplitude firstParametrix reconstruct normalElimination
  simp only [coordDeriv, hx.self_of_nhds, hy.self_of_nhds, hy.fderiv_eq,
    connectionTerm, hv.self_of_nhds, component, hh.self_of_nhds]
lemma initialAmplitude_zero (τ : ℝ) (G : Field n) :
    initialAmplitude τ G (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  unfold initialAmplitude firstParametrix reconstruct normalElimination
    firstCovectorX firstCovectorY reducedKx reducedKy connectionTerm
    tangentLift liftX liftY component coordDeriv
  simp
lemma conjugatedD_congr (τ : ℝ) (G : Field n) {Z W : Field n} {p : Base}
    (he : Z =ᶠ[nhds p] W) : conjugatedD τ G Z p = conjugatedD τ G W p := by
  unfold conjugatedD tensorOf conjugatedMetric linearizedMetric covector
  simp only [coordDeriv, he.fderiv_eq, he.self_of_nhds]
lemma conjugatedD_zero (τ : ℝ) (G : Field n) :
    conjugatedD τ G (fun _ => 0) = fun _ => 0 := by
  unfold conjugatedD tensorOf conjugatedMetric linearizedMetric covector coordDeriv
  simp
  ext p i
  fin_cases i <;> simp
theorem modeApprox_vanishes (τ : ℝ) (G V : Field n) (h : Tensor)
    {U : Set Base} (hU : IsOpen U) (hV : ∀ p ∈ U, V p = 0) (hh : ∀ p ∈ U, h p = 0)
    (j : ℕ) : ∀ p ∈ U, modeApprox τ G V h j p = 0 := by
  have hVe (p : Base) (hp : p ∈ U) : V =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hV q hq
  have hhe (p : Base) (hp : p ∈ U) : h =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hh q hq
  induction j with
  | zero =>
    intro p hp
    change initialAmplitude τ G V h p = 0
    rw [initialAmplitude_congr τ G (hVe p hp) (hhe p hp), initialAmplitude_zero]
  | succ j ih =>
    have hr : ∀ p ∈ U, residual τ G h (modeApprox τ G V h j) p = 0 := by
      intro p hp
      have he : modeApprox τ G V h j =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih q hq
      rw [residual, conjugatedD_congr τ G he, conjugatedD_zero, hh p hp, sub_self]
    intro p hp
    have hre : residual τ G h (modeApprox τ G V h j) =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hr q hq
    change modeApprox τ G V h j p - zeroParametrix τ G (residual τ G h (modeApprox τ G V h j)) p = 0
    rw [ih p hp, zeroParametrix,
      initialAmplitude_congr τ G (Filter.Eventually.of_forall fun _ => rfl) hre, initialAmplitude_zero, sub_self]
end LinearStructure
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def WeightedBound (U : Set E) (s : ℝ) (m : ℕ) (C : ℝ) (f : E → F) : Prop :=
  ∀ j ≤ m, ∀ x ∈ U, s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C
lemma WeightedBound.mono_order {U : Set E} {s C : ℝ} {m r : ℕ} {f : E → F}
    (h : WeightedBound U s m C f) (hr : r ≤ m) : WeightedBound U s r C f :=
  fun j hj => h j (hj.trans hr)
lemma WeightedBound.mono_const {U : Set E} {s C D : ℝ} {m : ℕ} {f : E → F}
    (h : WeightedBound U s m C f) (hCD : C ≤ D) : WeightedBound U s m D f :=
  fun j hj x hx => (h j hj x hx).trans hCD
lemma WeightedBound.norm_le {U : Set E} {s C : ℝ} {m : ℕ} {f : E → F}
    (h : WeightedBound U s m C f) {x : E} (hx : x ∈ U) : ‖f x‖ ≤ C := by
  simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] using h 0 (Nat.zero_le m) x hx
lemma WeightedBound.deriv_le {U : Set E} {s C : ℝ} {m : ℕ} {f : E → F}
    (h : WeightedBound U s m C f) (hs : 0 < s) {j : ℕ} (hj : j ≤ m) {x : E} (hx : x ∈ U) :
    ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C / s ^ j := by
  apply (le_div_iff₀ (pow_pos hs j)).2
  simpa only [mul_comm] using h j hj x hx
lemma WeightedBound.shrink_scale {U : Set E} {s t C : ℝ} {m : ℕ} {f : E → F}
    (h : WeightedBound U s m C f) (ht : 0 ≤ t) (hts : t ≤ s) : WeightedBound U t m C f := by
  intro j hj x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts j) (norm_nonneg _)).trans (h j hj x hx)
lemma WeightedBound.add {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ} {f g : E → F}
    (hs : 0 ≤ s) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (C + D) (fun x => f x + g x) := by
  intro j hj x hx
  rw [fun_iteratedFDerivWithin_add_apply ((hf.of_le (m := (j : ℕ∞ω)) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffWithinAt hx)
    ((hg.of_le (m := (j : ℕ∞ω)) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffWithinAt hx) hU hx]
  calc
    _ ≤ s ^ j * (‖iteratedFDerivWithin ℝ j f U x‖ + ‖iteratedFDerivWithin ℝ j g U x‖) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add (hbf j hj x hx) (hbg j hj x hx)
lemma WeightedBound.linear {U : Set E} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ} {f : E → F}
    (hs : 0 ≤ s) (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) (L : F →L[ℝ] G) :
    WeightedBound U s m (‖L‖ * C) (L ∘ f) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (‖L‖ * ‖iteratedFDerivWithin ℝ j f U x‖) := by
      gcongr
      exact L.norm_iteratedFDerivWithin_comp_left (n := j) (N := ∞) (hf.contDiffWithinAt hx) hU hx (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ = ‖L‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖) := by ring
    _ ≤ ‖L‖ * C := mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg _)
lemma WeightedBound.fderivWithin {U : Set E} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ} {f : E → F}
    (hs : 0 < s) (hb : WeightedBound U s (m + 1) C f) :
    WeightedBound U s m (C / s) (fderivWithin ℝ f U) := by
  intro j hj x hx
  rw [norm_iteratedFDerivWithin_fderivWithin hU hx]
  apply (le_div_iff₀ hs).2
  have hh := hb (j + 1) (Nat.add_le_add_right hj 1) x hx
  rw [pow_succ] at hh
  nlinarith
lemma sum_choose_real (j : ℕ) : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
  simpa only [one_pow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using (add_pow (1 : ℝ) 1 j).symm
lemma weighted_binomial_bound {s C D : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (j : ℕ) (a b : ℕ → ℝ) (_ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (haB : ∀ i ≤ j, s ^ i * a i ≤ C) (hbB : ∀ i ≤ j, s ^ i * b i ≤ D) :
    s ^ j * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i * b (j - i)) ≤
      2 ^ j * C * D := by
  calc
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (s ^ i * a i) *
        (s ^ (j - i) * b (j - i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have he : s ^ j = s ^ i * s ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
      rw [he]
      ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hh := mul_le_mul (haB i hij) (hbB (j - i) (Nat.sub_le j i))
        (mul_nonneg (pow_nonneg hs _) (hb _)) hC
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (j.choose i))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, sum_choose_real]
lemma WeightedBound.bilinear {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ}
    {f : E → F} {g : E → G} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g)
    (B : F →L[ℝ] G →L[ℝ] H) :
    WeightedBound U s m (‖B‖ * (2 ^ m * C * D)) (fun x => B (f x) (g x)) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖) := by
      gcongr
      exact B.norm_iteratedFDerivWithin_le_of_bilinear (n := j) (N := ∞) hf hg hU hx (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ = ‖B‖ * (s ^ j * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖)) := by ring
    _ ≤ ‖B‖ * (2 ^ j * C * D) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      exact weighted_binomial_bound hs hC hD j _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun i hi => hbf i (hi.trans hj) x hx) (fun i hi => hbg i (hi.trans hj) x hx)
    _ ≤ _ := by gcongr; norm_num
lemma WeightedBound.const_smul {U : Set E} (hU : UniqueDiffOn ℝ U) {s C : ℝ}
    {m : ℕ} {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) (a : ℝ) :
    WeightedBound U s m (|a| * C) (fun x => a • f x) := by
  intro j hj x hx
  change s ^ j * ‖iteratedFDerivWithin ℝ j (a • f) U x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hf.of_le (m := (j : ℕ∞ω)) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffWithinAt hx)
    hU hx, norm_smul, Real.norm_eq_abs]
  calc
    _ = |a| * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb j hj x hx) (abs_nonneg _)
lemma WeightedBound.neg {U : Set E} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ} {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) :
    WeightedBound U s m C (fun x => -f x) := by
  simpa using hb.const_smul hU hf (-1)
lemma WeightedBound.sub {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ} {f g : E → F}
    (hs : 0 ≤ s) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (C + D) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hbf.add hU hs hf hg.neg (hbg.neg hU hg)
lemma WeightedBound.clm_apply {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ}
    {f : E → F →L[ℝ] G} {g : E → F} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (2 ^ m * C * D) (fun x => f x (g x)) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖) := by
      gcongr
      exact norm_iteratedFDerivWithin_clm_apply (n := j) (N := ∞) hf hg hU hx
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ ≤ 2 ^ j * C * D := weighted_binomial_bound hs hC hD j _ _
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun i hi => hbf i (hi.trans hj) x hx) (fun i hi => hbg i (hi.trans hj) x hx)
    _ ≤ _ := by gcongr; norm_num
lemma WeightedBound.clm_apply_const {U : Set E} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ}
    {f : E → F →L[ℝ] G} (hs : 0 ≤ s) (hf : ContDiffOn ℝ ∞ f U)
    (hb : WeightedBound U s m C f) (v : F) :
    WeightedBound U s m (‖v‖ * C) (fun x => f x v) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (‖v‖ * ‖iteratedFDerivWithin ℝ j f U x‖) := by
      gcongr
      exact norm_iteratedFDerivWithin_clm_apply_const (n := j) (N := ∞)
        (hf.contDiffWithinAt hx) hU hx (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ = ‖v‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg v)
public def firstOrder (U : Set E) (A : E → F →L[ℝ] G) (B : E → (E →L[ℝ] F) →L[ℝ] G)
    (f : E → F) (x : E) : G := A x (f x) + B x (fderivWithin ℝ f U x)
lemma WeightedBound.firstOrder {U : Set E} (hU : UniqueDiffOn ℝ U) {s K C : ℝ} {m : ℕ}
    {A : E → F →L[ℝ] G} {B : E → (E →L[ℝ] F) →L[ℝ] G} {f : E → F}
    (hs : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (hbA : WeightedBound U s m K A) (hbB : WeightedBound U s m K B)
    (hbf : WeightedBound U s (m + 1) C f) :
    WeightedBound U s m (2 ^ (m + 1) * K * C / s) (firstOrder U A B f) := by
  have hd : ContDiffOn ℝ ∞ (_root_.fderivWithin ℝ f U) U := hf.fderivWithin hU (by exact le_rfl)
  have ha := (hbA.clm_apply hU hs.le hK hC hA hf (hbf.mono_order (Nat.le_succ m)))
  have hb := hbB.clm_apply hU hs.le hK (div_nonneg hC hs.le) hB hd (hbf.fderivWithin hU hs)
  have hh := ha.add hU hs.le (hA.clm_apply hf) (hB.clm_apply hd) hb
  apply hh.mono_const
  have hh1 : 2 ^ m * K * C ≤ 2 ^ m * K * C / s := (le_div_iff₀ hs).2
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by positivity) hK) hC) hs1)
  calc
    _ ≤ 2 ^ m * K * C / s + 2 ^ m * K * (C / s) := add_le_add hh1 le_rfl
    _ = _ := by rw [pow_succ]; ring
lemma WeightedBound.comp {U : Set E} {V : Set F} (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V)
    {s C D : ℝ} {m : ℕ} {f : E → F} {g : F → G} (hs : 0 < s) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V) (hUV : MapsTo f U V)
    (hbf : WeightedBound U s m C f)
    (hbg : ∀ j ≤ m, ∀ x ∈ U, ‖iteratedFDerivWithin ℝ j g V (f x)‖ ≤ D) :
    WeightedBound U s m ((m.factorial : ℝ) * D * C ^ m) (g ∘ f) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  intro j hj x hx
  have hi (i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ (C / s) ^ i := by
    have hp : C ≤ C ^ i := by
      simpa only [pow_one] using pow_le_pow_right₀ hC hi1
    calc
      _ ≤ C / s ^ i := hbf.deriv_le hs (hij.trans hj) hx
      _ ≤ C ^ i / s ^ i := div_le_div_of_nonneg_right hp (pow_nonneg hs.le _)
      _ = _ := (div_pow C s i).symm
  have hn : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hh := norm_iteratedFDerivWithin_comp_le hg hf hn hV hU hUV hx
    (fun i hij => hbg i (hij.trans hj) x hx) hi
  calc
    _ ≤ s ^ j * ((j.factorial : ℝ) * D * (C / s) ^ j) :=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _ = (j.factorial : ℝ) * D * C ^ j := by
      rw [div_pow]
      field_simp
    _ ≤ _ := by
      gcongr
lemma compact_coefficient_bound {V K : Set F} (hV : UniqueDiffOn ℝ V) (hK : IsCompact K)
    (hKV : K ⊆ V) {g : F → G} (hg : ContDiffOn ℝ ∞ g V) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ m, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ j g V y‖ ≤ D := by
  have hb (j : ℕ) : ∃ C, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ j g V y‖ ≤ C :=
    hK.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) hV).mono hKV)
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := hb 0
    refine ⟨max 1 C, le_max_left _ _, ?_⟩
    intro j hj y hy
    have : j = 0 := by omega
    subst j
    exact (hC y hy).trans (le_max_right _ _)
  | succ m ih =>
    obtain ⟨D, hD, hd⟩ := ih
    obtain ⟨C, hC⟩ := hb (m + 1)
    refine ⟨max D C, hD.trans (le_max_left _ _), ?_⟩
    intro j hj y hy
    by_cases hjm : j ≤ m
    · exact (hd j hjm y hy).trans (le_max_left _ _)
    · have : j = m + 1 := by omega
      subst j
      exact (hC y hy).trans (le_max_right _ _)
lemma smooth_compact_weighted_bound {U : Set E} {V K : Set F}
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V) (hK : IsCompact K) (hKV : K ⊆ V)
    {g : F → G} (hg : ContDiffOn ℝ ∞ g V) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (f : E → F) (s C : ℝ), 0 < s → 1 ≤ C →
      ContDiffOn ℝ ∞ f U → MapsTo f U K → WeightedBound U s m C f →
      WeightedBound U s m ((m.factorial : ℝ) * D * C ^ m) (g ∘ f) := by
  obtain ⟨D, hD, hbD⟩ := compact_coefficient_bound hV hK hKV hg m
  refine ⟨D, hD, ?_⟩
  intro f s C hs hC hf hfk hbf
  exact hbf.comp hU hV hs hC (le_trans zero_le_one hD) hf hg
    (fun x hx => hKV (hfk hx)) (fun j hj x hx => hbD j hj (f x) (hfk hx))
lemma contDiffOn_firstOrder {U : Set E} (hU : UniqueDiffOn ℝ U)
    {A : E → F →L[ℝ] G} {B : E → (E →L[ℝ] F) →L[ℝ] G} {f : E → F}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (firstOrder U A B f) U :=
  (hA.clm_apply hf).add (hB.clm_apply (hf.fderivWithin hU (by exact le_rfl)))
public def scaledHierarchy (U : Set E) (A : E → F →L[ℝ] F)
    (B : E → (E →L[ℝ] F) →L[ℝ] F) (τ : ℝ) (f : E → F) : ℕ → E → F
  | 0 => f
  | q + 1 => fun x => τ • firstOrder U A B (scaledHierarchy U A B τ f q) x
lemma contDiffOn_scaledHierarchy {U : Set E} (hU : UniqueDiffOn ℝ U)
    {A : E → F →L[ℝ] F} {B : E → (E →L[ℝ] F) →L[ℝ] F} {f : E → F}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (τ : ℝ) (q : ℕ) : ContDiffOn ℝ ∞ (scaledHierarchy U A B τ f q) U := by
  induction q with
  | zero => exact hf
  | succ q ih => exact (contDiffOn_firstOrder hU hA hB ih).const_smul τ
lemma weighted_scaledHierarchy {U : Set E} (hU : UniqueDiffOn ℝ U)
    {A : E → F →L[ℝ] F} {B : E → (E →L[ℝ] F) →L[ℝ] F} {f : E → F}
    {s τ K C : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (m q : ℕ) (hbA : WeightedBound U s (m + q) K A) (hbB : WeightedBound U s (m + q) K B)
    (hbf : WeightedBound U s (m + q) C f) :
    WeightedBound U s m ((2 ^ (m + q + 1) * K * (τ / s)) ^ q * C)
      (scaledHierarchy U A B τ f q) := by
  induction q generalizing m with
  | zero => simpa [scaledHierarchy] using hbf
  | succ q ih =>
    have hsub : m + 1 + q = m + (q + 1) := by omega
    have hh := ih (m + 1) (hsub ▸ hbA) (hsub ▸ hbB) (hsub ▸ hbf)
    have hc : 0 ≤ (2 ^ (m + 1 + q + 1) * K * (τ / s)) ^ q * C := by positivity
    have hbase := WeightedBound.firstOrder (m := m) hU hs hs1 hK hc hA hB
      (contDiffOn_scaledHierarchy hU hA hB hf τ q)
      (hbA.mono_order (by omega)) (hbB.mono_order (by omega)) hh
    have ht := hbase.const_smul hU
      (contDiffOn_firstOrder hU hA hB (contDiffOn_scaledHierarchy hU hA hB hf τ q)) τ
    change WeightedBound U s m _ (fun x => τ • firstOrder U A B (scaledHierarchy U A B τ f q) x)
    apply ht.mono_const
    rw [abs_of_nonneg hτ, pow_succ]
    have hp : (2 : ℝ) ^ (m + 1) ≤ 2 ^ (m + (q + 1) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have he : m + 1 + q + 1 = m + (q + 1) + 1 := by omega
    rw [he]
    calc
      _ = (2 ^ (m + 1) * K * (τ / s)) *
          ((2 ^ (m + (q + 1) + 1) * K * (τ / s)) ^ q * C) := by ring
      _ ≤ (2 ^ (m + (q + 1) + 1) * K * (τ / s)) *
          ((2 ^ (m + (q + 1) + 1) * K * (τ / s)) ^ q * C) := by gcongr
      _ = _ := by ring
lemma WeightedBound.congr {U : Set E} {s C : ℝ} {m : ℕ} {f g : E → F}
    (hf : WeightedBound U s m C f) (he : EqOn g f U) : WeightedBound U s m C g := by
  intro j hj x hx
  rw [iteratedFDerivWithin_congr he hx]
  exact hf j hj x hx
lemma WeightedBound.mul {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ}
    {f g : E → ℂ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (2 ^ m * C * D) (fun x => f x * g x) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖) := by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n := j) (N := ∞) hf hg hU hx
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ ≤ 2 ^ j * C * D := weighted_binomial_bound hs hC hD j _ _
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun i hi => hbf i (hi.trans hj) x hx) (fun i hi => hbg i (hi.trans hj) x hx)
    _ ≤ _ := by gcongr; norm_num
lemma WeightedBound.const_mul {U : Set E} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ}
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) (a : ℂ) :
    WeightedBound U s m (‖a‖ * C) (fun x => a * f x) := by
  intro j hj x hx
  change s ^ j * ‖iteratedFDerivWithin ℝ j (a • f) U x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hf.of_le (m := (j : ℕ∞ω)) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffWithinAt hx)
    hU hx, norm_smul]
  calc
    _ = ‖a‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg a)
lemma WeightedBound.directional {U : Set E} (hU : IsOpen U) {s C : ℝ} {m : ℕ}
    {f : E → F} (hs : 0 < s) (hf : ContDiffOn ℝ ∞ f U)
    (hb : WeightedBound U s (m + 1) C f) (v : E) :
    WeightedBound U s m (‖v‖ * (C / s)) (fun x => fderiv ℝ f x v) := by
  have hd := hb.fderivWithin hU.uniqueDiffOn hs
  have hdsm : ContDiffOn ℝ ∞ (_root_.fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (by exact le_rfl)
  apply (hd.clm_apply_const hU.uniqueDiffOn hs.le hdsm v).congr
  intro x hx
  dsimp only
  rw [fderivWithin_of_isOpen hU hx]
lemma iteratedFDerivWithin_pi_smooth {ι : Type*} [Fintype ι] {U : Set E}
    (hU : UniqueDiffOn ℝ U) {f : ι → E → F} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    {x : E} (hx : x ∈ U) (j : ℕ) :
    iteratedFDerivWithin ℝ j (fun x i => f i x) U x =
      ContinuousMultilinearMap.pi (fun i => iteratedFDerivWithin ℝ j (f i) U x) := by
  have hp : ContDiffOn ℝ ∞ (fun x i => f i x) U := contDiffOn_pi.2 hf
  ext v i
  have he := (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).iteratedFDerivWithin_comp_left
    (hp.contDiffWithinAt hx) hU hx (i := j)
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousMultilinearMap.pi_apply] using congrArg (fun T => T v) he.symm
lemma WeightedBound.pi {ι : Type*} [Fintype ι] {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} {f : ι → E → F} (hs : 0 < s) (hC : 0 ≤ C)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hb : ∀ i, WeightedBound U s m C (f i)) :
    WeightedBound U s m C (fun x i => f i x) := by
  intro j hj x hx
  rw [iteratedFDerivWithin_pi_smooth hU hf hx j, ContinuousMultilinearMap.opNorm_pi]
  rw [mul_comm]
  apply (le_div_iff₀ (pow_pos hs j)).1
  exact (pi_norm_le_iff_of_nonneg (div_nonneg hC (pow_nonneg hs.le _))).2
    (fun i => (hb i).deriv_le hs hj hx)
lemma WeightedBound.component {ι : Type*} [Fintype ι] {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} {f : E → ι → F} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) (i : ι) :
    WeightedBound U s m C (fun x => f x i) := by
  have hh := hb.linear hU hs hf (ContinuousLinearMap.proj i)
  apply hh.mono_const
  apply mul_le_of_le_one_left hC
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul, ContinuousLinearMap.proj_apply] using norm_le_pi_norm x i
lemma weightedBound_zero (U : Set E) (s : ℝ) (m : ℕ) :
    WeightedBound U s m 0 (fun _ : E => (0 : F)) := by
  intro j hj x hx
  simp
lemma WeightedBound.finset_sum {ι : Type*} {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} {m : ℕ} (hs : 0 ≤ s) (a : Finset ι) (C : ι → ℝ) (f : ι → E → F)
    (hf : ∀ i ∈ a, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ i ∈ a, WeightedBound U s m (C i) (f i)) :
    WeightedBound U s m (∑ i ∈ a, C i) (fun x => ∑ i ∈ a, f i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using weightedBound_zero U s m
  | @insert i a hi ih =>
    have ha := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hh := (hb i (Finset.mem_insert_self i a)).add hU hs
      (hf i (Finset.mem_insert_self i a))
      (ContDiffOn.sum (fun j hj => hf j (Finset.mem_insert_of_mem hj))) ha
    simpa only [Finset.sum_insert hi] using hh
lemma WeightedBound.dot {ι : Type*} [Fintype ι] {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C D : ℝ} {m : ℕ} {f g : E → ι → ℂ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m ((Fintype.card ι : ℝ) * (2 ^ m * C * D))
      (fun x => dotProduct (f x) (g x)) := by
  have hfsm (i : ι) := contDiffOn_pi.mp hf i
  have hgsm (i : ι) := contDiffOn_pi.mp hg i
  have hh := WeightedBound.finset_sum hU hs Finset.univ (fun _ : ι => 2 ^ m * C * D)
    (fun i x => f x i * g x i) (fun i _ => (hfsm i).mul (hgsm i)) (fun i _ =>
      (hbf.component hU hs hC hf i).mul hU hs hC hD (hfsm i) (hgsm i)
        (hbg.component hU hs hD hg i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dotProduct] using hh
lemma WeightedBound.complex_smul_pi {ι : Type*} [Fintype ι] {U : Set E}
    (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ} {f : E → ι → ℂ} (hs : 0 < s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) (a : ℂ) :
    WeightedBound U s m (‖a‖ * C) (fun x => a • f x) := by
  apply WeightedBound.pi hU hs (mul_nonneg (norm_nonneg _) hC)
  · intro i
    exact contDiffOn_const.mul (contDiffOn_pi.mp hf i)
  · intro i
    exact (hb.component hU hs.le hC hf i).const_mul hU (contDiffOn_pi.mp hf i) a
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
section Quantitative
variable {n : ℕ}
public structure ModeDomain (G : Field n) (U : Set Base) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ G U
  determinant : ∀ p ∈ U, gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0
  good : ∀ p ∈ U, goodSecond G p ⬝ᵥ goodSecond G p ≠ 0
lemma ModeDomain.smoothAt {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {p : Base} (hp : p ∈ U) : ContDiffAt ℝ ∞ G p :=
  (h.smooth p hp).contDiffAt (h.isOpen.mem_nhds hp)
lemma ModeDomain.connectionX {G : Field n} {U : Set Base} (h : ModeDomain G U) (v w : Base) :
    ContDiffOn ℝ ∞ (connectionX G v w) U := by
  intro p hp
  exact (contDiffAt_connectionX (h.smoothAt hp) (h.determinant p hp) v w).contDiffWithinAt
lemma ModeDomain.connectionY {G : Field n} {U : Set Base} (h : ModeDomain G U) (v w : Base) :
    ContDiffOn ℝ ∞ (connectionY G v w) U := by
  intro p hp
  exact (contDiffAt_connectionY (h.smoothAt hp) (h.determinant p hp) v w).contDiffWithinAt
lemma ModeDomain.secondRatio {G : Field n} {U : Set Base} (h : ModeDomain G U) (v w : Base) :
    ContDiffOn ℝ ∞ (secondRatio G v w) U := by
  intro p hp
  exact (contDiffAt_secondRatio (h.smoothAt hp) (h.determinant p hp) (h.good p hp) v w).contDiffWithinAt
lemma contDiffOn_coordDeriv {U : Set Base} (hU : IsOpen U) {f : Scalar}
    (hf : ContDiffOn ℝ ∞ f U) (v : Base) : ContDiffOn ℝ ∞ (coordDeriv v f) U := by
  intro p hp
  exact (contDiffAt_coordDeriv ((hf p hp).contDiffAt (hU.mem_nhds hp)) v).contDiffWithinAt
lemma contDiffOn_connectionTerm {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {ux uy : Scalar} (hx : ContDiffOn ℝ ∞ ux U) (hy : ContDiffOn ℝ ∞ uy U) (v w : Base) :
    ContDiffOn ℝ ∞ (connectionTerm G ux uy v w) U :=
  ((h.connectionX v w).mul hx).add ((h.connectionY v w).mul hy)
public structure ModeCoefficientBound (G : Field n) (U : Set Base) (s : ℝ) (m : ℕ) (K : ℝ) : Prop where
  xxX : WeightedBound U s m K (connectionX G dx dx)
  xxY : WeightedBound U s m K (connectionY G dx dx)
  xyX : WeightedBound U s m K (connectionX G dx dy)
  xyY : WeightedBound U s m K (connectionY G dx dy)
  yyX : WeightedBound U s m K (connectionX G dy dy)
  yyY : WeightedBound U s m K (connectionY G dy dy)
  ratioxx : WeightedBound U s m K (secondRatio G dx dx)
  ratioxy : WeightedBound U s m K (secondRatio G dx dy)
lemma ModeCoefficientBound.mono_order {G : Field n} {U : Set Base} {s K : ℝ} {m r : ℕ}
    (h : ModeCoefficientBound G U s m K) (hr : r ≤ m) : ModeCoefficientBound G U s r K :=
  ⟨h.xxX.mono_order hr, h.xxY.mono_order hr, h.xyX.mono_order hr, h.xyY.mono_order hr,
    h.yyX.mono_order hr, h.yyY.mono_order hr, h.ratioxx.mono_order hr, h.ratioxy.mono_order hr⟩
lemma weighted_connectionTerm {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {ux uy : Scalar} (hs : 0 ≤ s) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hx : ContDiffOn ℝ ∞ ux U) (hy : ContDiffOn ℝ ∞ uy U) (v w : Base)
    (hΓx : WeightedBound U s m K (connectionX G v w))
    (hΓy : WeightedBound U s m K (connectionY G v w))
    (hbx : WeightedBound U s m C ux) (hby : WeightedBound U s m C uy) :
    WeightedBound U s m (2 ^ (m + 1) * K * C) (connectionTerm G ux uy v w) := by
  have h1 := hΓx.mul h.isOpen.uniqueDiffOn hs hK hC (h.connectionX v w) hx hbx
  have h2 := hΓy.mul h.isOpen.uniqueDiffOn hs hK hC (h.connectionY v w) hy hby
  have hh := h1.add h.isOpen.uniqueDiffOn hs ((h.connectionX v w).mul hx)
    ((h.connectionY v w).mul hy) h2
  convert hh using 1 <;> try rfl
  rw [pow_succ]
  ring
lemma weighted_dx {U : Set Base} (hU : IsOpen U) {s C : ℝ} {m : ℕ} {f : Scalar}
    (hs : 0 < s) (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s (m + 1) C f) :
    WeightedBound U s m (C / s) (coordDeriv dx f) := by
  unfold coordDeriv
  simpa [dx, Prod.norm_def] using hb.directional hU hs hf dx
lemma weighted_dy {U : Set Base} (hU : IsOpen U) {s C : ℝ} {m : ℕ} {f : Scalar}
    (hs : 0 < s) (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s (m + 1) C f) :
    WeightedBound U s m (C / s) (coordDeriv dy f) := by
  unfold coordDeriv
  simpa [dy, Prod.norm_def] using hb.directional hU hs hf dy
lemma weighted_mono_div_scale {U : Set Base} {s C : ℝ} {m : ℕ} {f : Scalar}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C) (hb : WeightedBound U s (m + 1) C f) :
    WeightedBound U s m (C / s) f := by
  apply (hb.mono_order (Nat.le_succ m)).mono_const
  exact (le_div_iff₀ hs).2 (mul_le_of_le_one_right hC hs1)
public def reducedConstant (m : ℕ) (K : ℝ) : ℝ :=
  (1 + 2 ^ (m + 1) * K) * (1 + 2 ^ m * K)
lemma reducedConstant_nonneg (m : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ reducedConstant m K := by
  unfold reducedConstant
  positivity
lemma weighted_reducedLx {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {ux uy : Scalar} (hs : 0 < s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ModeCoefficientBound G U s m K)
    (hx : ContDiffOn ℝ ∞ ux U) (hy : ContDiffOn ℝ ∞ uy U)
    (hbx : WeightedBound U s (m + 1) C ux) (hby : WeightedBound U s (m + 1) C uy) :
    WeightedBound U s m (reducedConstant m K * (C / s)) (reducedLx G ux uy) := by
  have hc0 : 0 ≤ C / s := div_nonneg hC hs.le
  have hux := weighted_mono_div_scale hs hs1 hC hbx
  have huy := weighted_mono_div_scale hs hs1 hC hby
  have hxx := weighted_connectionTerm h hs.le hK hc0 hx hy dx dx hc.xxX hc.xxY hux huy
  have hyy := weighted_connectionTerm h hs.le hK hc0 hx hy dy dy hc.yyX hc.yyY hux huy
  have dxsm := contDiffOn_coordDeriv h.isOpen hx dx
  have dysm := contDiffOn_coordDeriv h.isOpen hy dy
  have xxsm := contDiffOn_connectionTerm h hx hy dx dx
  have yysm := contDiffOn_connectionTerm h hx hy dy dy
  have hd1 := (weighted_dx h.isOpen hs hx hbx).sub h.isOpen.uniqueDiffOn hs.le dxsm xxsm hxx
  have hd2 := (weighted_dy h.isOpen hs hy hby).sub h.isOpen.uniqueDiffOn hs.le dysm yysm hyy
  have hp := hc.ratioxx.mul h.isOpen.uniqueDiffOn hs.le hK (by positivity)
    (h.secondRatio dx dx) (dysm.sub yysm) hd2
  have hh := hd1.sub h.isOpen.uniqueDiffOn hs.le (dxsm.sub xxsm)
    ((h.secondRatio dx dx).mul (dysm.sub yysm)) hp
  convert hh using 1 <;> try rfl
  unfold reducedConstant
  ring
lemma weighted_reducedLy {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {ux uy : Scalar} (hs : 0 < s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ModeCoefficientBound G U s m K)
    (hx : ContDiffOn ℝ ∞ ux U) (hy : ContDiffOn ℝ ∞ uy U)
    (hbx : WeightedBound U s (m + 1) C ux) (hby : WeightedBound U s (m + 1) C uy) :
    WeightedBound U s m (2 * reducedConstant m K * (C / s)) (reducedLy G ux uy) := by
  have hc0 : 0 ≤ C / s := div_nonneg hC hs.le
  have hux := weighted_mono_div_scale hs hs1 hC hbx
  have huy := weighted_mono_div_scale hs hs1 hC hby
  have hxy := weighted_connectionTerm h hs.le hK hc0 hx hy dx dy hc.xyX hc.xyY hux huy
  have hyy := weighted_connectionTerm h hs.le hK hc0 hx hy dy dy hc.yyX hc.yyY hux huy
  have dxsm := contDiffOn_coordDeriv h.isOpen hy dx
  have dysm := contDiffOn_coordDeriv h.isOpen hx dy
  have yysm := contDiffOn_coordDeriv h.isOpen hy dy
  have cxysm := contDiffOn_connectionTerm h hx hy dx dy
  have cyysm := contDiffOn_connectionTerm h hx hy dy dy
  have hxy2 := hxy.const_mul h.isOpen.uniqueDiffOn cxysm 2
  have hterm := (weighted_dx h.isOpen hs hy hby).add h.isOpen.uniqueDiffOn hs.le dxsm dysm
    (weighted_dy h.isOpen hs hx hbx)
  have hterm2 := hterm.sub h.isOpen.uniqueDiffOn hs.le (dxsm.add dysm) (contDiffOn_const.mul cxysm) hxy2
  have hdiff := (weighted_dy h.isOpen hs hy hby).sub h.isOpen.uniqueDiffOn hs.le yysm cyysm hyy
  have hprod := hc.ratioxy.mul h.isOpen.uniqueDiffOn hs.le hK (by positivity)
    (h.secondRatio dx dy) (yysm.sub cyysm) hdiff
  have hprod2 := hprod.const_mul h.isOpen.uniqueDiffOn ((h.secondRatio dx dy).mul (yysm.sub cyysm)) 2
  have hh := hterm2.sub h.isOpen.uniqueDiffOn hs.le
    ((dxsm.add dysm).sub (contDiffOn_const.mul cxysm))
    (contDiffOn_const.mul ((h.secondRatio dx dy).mul (yysm.sub cyysm))) hprod2
  have hin : WeightedBound U s m
      ((C / s + C / s + 2 * (2 ^ (m + 1) * K * (C / s))) +
        2 * (2 ^ m * K * (C / s + 2 ^ (m + 1) * K * (C / s))))
      (reducedLy G ux uy) := by
    unfold reducedLy
    simpa only [Complex.norm_ofNat, mul_assoc] using hh
  convert hin using 1
  try rfl
  unfold reducedConstant
  ring
lemma contDiffOn_reducedKx {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {V : Field n} {a b : Scalar} (hV : ContDiffOn ℝ ∞ V U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (reducedKx G V a b) U := by
  intro p hp
  exact (contDiffAt_reducedKx (h.smoothAt hp) ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((ha p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hb p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
lemma contDiffOn_reducedKy {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {V : Field n} {a b : Scalar} (hV : ContDiffOn ℝ ∞ V U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (reducedKy G V a b) U := by
  intro p hp
  exact (contDiffAt_reducedKy (h.smoothAt hp) ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((ha p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hb p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
lemma contDiffOn_errorGenerator {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {V : Field n} {f : Tensor} (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (errorGenerator G V f) U := by
  intro p hp
  exact (contDiffAt_errorGenerator (h.smoothAt hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
lemma weighted_reducedK_zero {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 ≤ s) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : ModeCoefficientBound G U s m K) (hf : ContDiffOn ℝ ∞ f U)
    (hb : WeightedBound U s m C f) :
    WeightedBound U s m ((1 + 2 ^ m * K) * C)
      (reducedKx G (fun _ => 0) (component f 0) (component f 2)) ∧
    WeightedBound U s m ((1 + 2 ^ m * K) * C)
      (reducedKy G (fun _ => 0) (component f 1) (component f 2)) := by
  have hsm (i : Fin 3) : ContDiffOn ℝ ∞ (component f i) U := contDiffOn_pi.mp hf i
  have hcomp (i : Fin 3) := hb.component h.isOpen.uniqueDiffOn hs hC hf i
  have hmulx := hc.ratioxx.mul h.isOpen.uniqueDiffOn hs hK hC (h.secondRatio dx dx)
    (hsm 2) (hcomp 2)
  have hmuly := hc.ratioxy.mul h.isOpen.uniqueDiffOn hs hK hC (h.secondRatio dx dy)
    (hsm 2) (hcomp 2)
  have hsubx := (hcomp 0).sub h.isOpen.uniqueDiffOn hs (hsm 0)
    ((h.secondRatio dx dx).mul (hsm 2)) hmulx
  have hsuby := (hcomp 1).sub h.isOpen.uniqueDiffOn hs (hsm 1)
    ((h.secondRatio dx dy).mul (hsm 2)) hmuly
  constructor
  · have hhalf := hsubx.const_mul h.isOpen.uniqueDiffOn
      ((hsm 0).sub ((h.secondRatio dx dx).mul (hsm 2))) (1 / 2)
    have hbound : WeightedBound U s m ((C + 2 ^ m * K * C) / 2)
        (reducedKx G (fun _ => 0) (component f 0) (component f 2)) := by
      convert hhalf using 1
      · norm_num
        ring
      · funext p
        simp only [reducedKx, component, dotProduct_zero, add_zero]
        ring
    apply hbound.mono_const
    nlinarith [show 0 ≤ 2 ^ m * K * C by positivity]
  · convert hsuby using 1
    · ring
    · funext p
      simp [reducedKy, component]
public def errorConstant (m : ℕ) (K : ℝ) : ℝ :=
  2 * reducedConstant m K * (1 + 2 ^ (m + 1) * K)
lemma errorConstant_nonneg (m : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ errorConstant m K := by
  unfold errorConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (reducedConstant_nonneg m hK)) (by positivity)
lemma weighted_errorGenerator_zero {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ModeCoefficientBound G U s (m + 1) K)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s (m + 1) C f) :
    WeightedBound U s m (errorConstant m K * C / s) (errorGenerator G (fun _ => 0) f) := by
  have hsm (i : Fin 3) : ContDiffOn ℝ ∞ (component f i) U := contDiffOn_pi.mp hf i
  have hxb := (weighted_reducedK_zero h hs.le hK hC hc hf hb).1
  have hyb := (weighted_reducedK_zero h hs.le hK hC hc hf hb).2
  have hxsm := contDiffOn_reducedKx h (V := fun _ => 0) contDiffOn_const (hsm 0) (hsm 2)
  have hysm := contDiffOn_reducedKy h (V := fun _ => 0) contDiffOn_const (hsm 1) (hsm 2)
  have hc0 : 0 ≤ (1 + 2 ^ (m + 1) * K) * C := by positivity
  have hxx := weighted_reducedLx h hs hs1 hK hc0 (hc.mono_order (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hyy := weighted_reducedLy h hs hs1 hK hc0 (hc.mono_order (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hx2 := hxx.const_mul h.isOpen.uniqueDiffOn (by
    intro p hp
    exact (contDiffAt_reducedLx (h.smoothAt hp)
      ((hxsm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hysm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      (h.determinant p hp) (h.good p hp)).contDiffWithinAt) 2
  have hfsm := contDiffOn_errorGenerator h (V := fun _ => 0) contDiffOn_const hf
  have hcomponent : ∀ i : Fin 3, WeightedBound U s m (errorConstant m K * C / s)
      (component (errorGenerator G (fun _ => 0) f) i) := by
    intro i
    fin_cases i
    · convert hx2 using 1
      · simp only [Complex.norm_ofNat, errorConstant]
        ring
      · rfl
    · convert hyy using 1
      · unfold errorConstant
        ring
      · rfl
    · exact (weightedBound_zero U s m).mono_const (by
        exact div_nonneg (mul_nonneg (errorConstant_nonneg m hK) hC) hs.le)
  exact WeightedBound.pi h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (errorConstant_nonneg m hK) hC) hs.le)
    (fun i => contDiffOn_pi.mp hfsm i) hcomponent
lemma errorConstant_mono {m r : ℕ} (hmr : m ≤ r) {K : ℝ} (hK : 0 ≤ K) :
    errorConstant m K ≤ errorConstant r K := by
  unfold errorConstant reducedConstant
  gcongr <;> norm_num
lemma contDiffOn_errorHierarchy {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {V : Field n} {f : Tensor} (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) (q : ℕ) :
    ContDiffOn ℝ ∞ (errorHierarchy G V f q) U := by
  intro p hp
  exact (contDiffAt_errorHierarchy (h.smoothAt hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp) q).contDiffWithinAt
theorem weighted_errorHierarchy_zero {G : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (q m : ℕ)
    (hc : ModeCoefficientBound G U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 1) C f) :
    WeightedBound U s m ((errorConstant (m + q) K / s) ^ (q + 1) * C)
      (errorHierarchy G (fun _ => 0) f q) := by
  induction q generalizing m with
  | zero =>
    simpa only [Nat.add_zero, Nat.zero_add, pow_one, div_mul_eq_mul_div, errorHierarchy] using
      weighted_errorGenerator_zero h hs hs1 hK hC hc hf hb
  | succ q ih =>
    have hce : ModeCoefficientBound G U s (m + 1 + q + 1) K := by
      convert hc using 1
      omega
    have hbe : WeightedBound U s (m + 1 + q + 1) C f := by
      convert hb using 1
      omega
    have iht := ih (m + 1) hce hbe
    have han : 0 ≤ errorConstant (m + 1 + q) K / s :=
      div_nonneg (errorConstant_nonneg _ hK) hs.le
    have hbase := weighted_errorGenerator_zero h hs hs1 hK
      (mul_nonneg (pow_nonneg han _) hC) (hc.mono_order (by omega))
      (contDiffOn_errorHierarchy h (V := fun _ => 0) contDiffOn_const hf q) iht
    change WeightedBound U s m _ (errorGenerator G (fun _ => 0) (errorHierarchy G (fun _ => 0) f q))
    apply hbase.mono_const
    have he : m + 1 + q = m + (q + 1) := by omega
    rw [he]
    calc
      _ = (errorConstant m K / s) *
          ((errorConstant (m + (q + 1)) K / s) ^ (q + 1) * C) := by ring
      _ ≤ (errorConstant (m + (q + 1)) K / s) *
          ((errorConstant (m + (q + 1)) K / s) ^ (q + 1) * C) := by
        apply mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (errorConstant_mono (Nat.le_add_right m (q + 1)) hK) hs.le)
        exact mul_nonneg (pow_nonneg (div_nonneg (errorConstant_nonneg _ hK) hs.le) _) hC
      _ = _ := by ring
lemma weighted_tensor_complex_smul {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) (a : ℂ) :
    WeightedBound U s m (‖a‖ * C) (fun p => a • f p) := by
  apply WeightedBound.pi hU hs (mul_nonneg (norm_nonneg _) hC)
  · intro i
    exact contDiffOn_const.mul (contDiffOn_pi.mp hf i)
  · intro i
    exact (hb.component hU hs.le hC hf i).const_mul hU (contDiffOn_pi.mp hf i) a
theorem weighted_residual_modeApprox_zero {τ : ℝ} (hτ : 0 < τ)
    {G : Field n} (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (q m : ℕ)
    (hc : ModeCoefficientBound G U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 1) C f) :
    WeightedBound U s m (errorConstant (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
      (residual τ G f (modeApprox τ G (fun _ => 0) f q)) := by
  have hbound := weighted_errorHierarchy_zero h hs hs1 hK hC hf q m hc hb
  have hn : 0 ≤ (errorConstant (m + q) K / s) ^ (q + 1) * C :=
    mul_nonneg (pow_nonneg (div_nonneg (errorConstant_nonneg _ hK) hs.le) _) hC
  have hsm := contDiffOn_errorHierarchy h (V := fun _ => 0) contDiffOn_const hf q
  have hh := weighted_tensor_complex_smul h.isOpen.uniqueDiffOn hs hn hsm hbound
    ((-((τ : ℂ) / Complex.I)) ^ q * ((τ : ℂ) / Complex.I))
  have hnorm : ‖(-((τ : ℂ) / Complex.I)) ^ q * ((τ : ℂ) / Complex.I)‖ = τ ^ (q + 1) := by
    simp only [norm_mul, norm_pow, norm_neg, norm_div, Complex.norm_I, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, pow_succ]
  rw [hnorm] at hh
  have hconstant : τ ^ (q + 1) * ((errorConstant (m + q) K / s) ^ (q + 1) * C) =
      errorConstant (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C := by
    rw [div_pow, div_pow]
    ring
  rw [hconstant] at hh
  apply hh.congr
  intro p hp
  exact residual_modeApprox_power (ne_of_gt hτ) hG h.isOpen contDiffOn_const hf h.determinant
    (fun _ _ => dotProduct_zero _) (fun _ _ => dotProduct_zero _) h.good
    (fun _ _ => dotProduct_zero _) q p hp
lemma ModeDomain.secondForm {G : Field n} {U : Set Base} (h : ModeDomain G U) (v w : Base) :
    ContDiffOn ℝ ∞ (secondForm G v w) U := by
  intro p hp
  exact (contDiffAt_secondForm (h.smoothAt hp) (h.determinant p hp) v w).contDiffWithinAt
public structure FullModeCoefficientBound (G : Field n) (U : Set Base) (s : ℝ) (m : ℕ) (K : ℝ) :
    Prop extends ModeCoefficientBound G U s m K where
  secondxx : WeightedBound U s m K (secondForm G dx dx)
  secondxy : WeightedBound U s m K (secondForm G dx dy)
lemma FullModeCoefficientBound.mono_order {G : Field n} {U : Set Base} {s K : ℝ} {m r : ℕ}
    (h : FullModeCoefficientBound G U s m K) (hr : r ≤ m) : FullModeCoefficientBound G U s r K :=
  ⟨h.toModeCoefficientBound.mono_order hr, h.secondxx.mono_order hr, h.secondxy.mono_order hr⟩
lemma weighted_half {U : Set Base} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ}
    {f : Scalar} (hC : 0 ≤ C) (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) :
    WeightedBound U s m C (fun p => f p / 2) := by
  have hh := hb.const_mul hU hf (1 / 2)
  have hh' : WeightedBound U s m (C / 2) (fun p => f p / 2) := by
    convert hh using 1
    · norm_num
      ring
    · funext p
      ring
  exact hh'.mono_const (by linarith)
public def targetConstant (n m : ℕ) (K : ℝ) : ℝ := 1 + ((2 * n + 1 : ℕ) : ℝ) * 2 ^ m * K
lemma targetConstant_nonneg (n m : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ targetConstant n m K := by
  unfold targetConstant
  positivity
lemma weighted_reducedK {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 ≤ s) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : FullModeCoefficientBound G U s m K) (hf : ContDiffOn ℝ ∞ f U)
    (hV : ContDiffOn ℝ ∞ V U) (hb : WeightedBound U s m C f) (hbV : WeightedBound U s m C V) :
    WeightedBound U s m (targetConstant n m K * C)
      (reducedKx G V (component f 0) (component f 2)) ∧
    WeightedBound U s m (targetConstant n m K * C)
      (reducedKy G V (component f 1) (component f 2)) := by
  have hsm (i : Fin 3) : ContDiffOn ℝ ∞ (component f i) U := contDiffOn_pi.mp hf i
  have hbcomp (i : Fin 3) := hb.component h.isOpen.uniqueDiffOn hs hC hf i
  have hbx := hc.secondxx.dot h.isOpen.uniqueDiffOn hs hK hC (h.secondForm dx dx) hV hbV
  have hby := hc.secondxy.dot h.isOpen.uniqueDiffOn hs hK hC (h.secondForm dx dy) hV hbV
  have bxsm : ContDiffOn ℝ ∞ (fun p => secondForm G dx dx p ⬝ᵥ V p) U := by
    intro p hp
    exact (contDiffAt_dot ((h.secondForm dx dx p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
  have bysm : ContDiffOn ℝ ∞ (fun p => secondForm G dx dy p ⬝ᵥ V p) U := by
    intro p hp
    exact (contDiffAt_dot ((h.secondForm dx dy p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
  have hmulx := hc.ratioxx.mul h.isOpen.uniqueDiffOn hs hK hC (h.secondRatio dx dx)
    (hsm 2) (hbcomp 2)
  have hmuly := hc.ratioxy.mul h.isOpen.uniqueDiffOn hs hK hC (h.secondRatio dx dy)
    (hsm 2) (hbcomp 2)
  have hhalf := weighted_half h.isOpen.uniqueDiffOn hC (hsm 0) (hbcomp 0)
  have hxa := hhalf.add h.isOpen.uniqueDiffOn hs ((hsm 0).div_const 2) bxsm hbx
  have hxr := weighted_half h.isOpen.uniqueDiffOn (by positivity)
    ((h.secondRatio dx dx).mul (hsm 2)) hmulx
  have hxx := hxa.sub h.isOpen.uniqueDiffOn hs (((hsm 0).div_const 2).add bxsm)
    (((h.secondRatio dx dx).mul (hsm 2)).div_const 2) hxr
  have hy2 := hby.const_mul h.isOpen.uniqueDiffOn bysm 2
  have hya := (hbcomp 1).add h.isOpen.uniqueDiffOn hs (hsm 1) (contDiffOn_const.mul bysm) hy2
  have hyy := hya.sub h.isOpen.uniqueDiffOn hs ((hsm 1).add (contDiffOn_const.mul bysm))
    ((h.secondRatio dx dy).mul (hsm 2)) hmuly
  constructor
  · apply hxx.mono_const
    simp only [targetConstant, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith [show 0 ≤ (n : ℝ) * (2 ^ m * K * C) by positivity]
  · convert hyy using 1
    · simp only [targetConstant, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, Complex.norm_ofNat]
      ring
    · rfl
public def fullErrorConstant (n m : ℕ) (K : ℝ) : ℝ :=
  2 * reducedConstant m K * targetConstant n (m + 1) K
lemma fullErrorConstant_nonneg (n m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ fullErrorConstant n m K :=
  mul_nonneg (mul_nonneg (by norm_num) (reducedConstant_nonneg m hK))
    (targetConstant_nonneg n (m + 1) hK)
lemma fullErrorConstant_mono {m r : ℕ} (hmr : m ≤ r) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    fullErrorConstant n m K ≤ fullErrorConstant n r K := by
  unfold fullErrorConstant reducedConstant targetConstant
  gcongr <;> norm_num
lemma weighted_errorGenerator {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : FullModeCoefficientBound G U s (m + 1) K)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hb : WeightedBound U s (m + 1) C f) (hbV : WeightedBound U s (m + 1) C V) :
    WeightedBound U s m (fullErrorConstant n m K * C / s) (errorGenerator G V f) := by
  have hsm (i : Fin 3) : ContDiffOn ℝ ∞ (component f i) U := contDiffOn_pi.mp hf i
  have hxb := (weighted_reducedK h hs.le hK hC hc hf hV hb hbV).1
  have hyb := (weighted_reducedK h hs.le hK hC hc hf hV hb hbV).2
  have hxsm := contDiffOn_reducedKx h hV (hsm 0) (hsm 2)
  have hysm := contDiffOn_reducedKy h hV (hsm 1) (hsm 2)
  have hc0 : 0 ≤ targetConstant n (m + 1) K * C :=
    mul_nonneg (targetConstant_nonneg _ _ hK) hC
  have hxx := weighted_reducedLx h hs hs1 hK hc0 (hc.toModeCoefficientBound.mono_order (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hyy := weighted_reducedLy h hs hs1 hK hc0 (hc.toModeCoefficientBound.mono_order (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hx2 := hxx.const_mul h.isOpen.uniqueDiffOn (by
    intro p hp
    exact (contDiffAt_reducedLx (h.smoothAt hp)
      ((hxsm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hysm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      (h.determinant p hp) (h.good p hp)).contDiffWithinAt) 2
  have hfsm := contDiffOn_errorGenerator h hV hf
  have hcomponent : ∀ i : Fin 3, WeightedBound U s m (fullErrorConstant n m K * C / s)
      (component (errorGenerator G V f) i) := by
    intro i
    fin_cases i
    · convert hx2 using 1
      · simp only [Complex.norm_ofNat, fullErrorConstant]
        ring
      · rfl
    · convert hyy using 1
      · unfold fullErrorConstant
        ring
      · rfl
    · exact (weightedBound_zero U s m).mono_const (by
        exact div_nonneg (mul_nonneg (fullErrorConstant_nonneg n m hK) hC) hs.le)
  exact WeightedBound.pi h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (fullErrorConstant_nonneg n m hK) hC) hs.le)
    (fun i => contDiffOn_pi.mp hfsm i) hcomponent
theorem weighted_errorHierarchy {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U) (q m : ℕ)
    (hc : FullModeCoefficientBound G U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 1) C f)
    (hbV : WeightedBound U s (m + q + 1) C V) :
    WeightedBound U s m ((fullErrorConstant n (m + q) K / s) ^ (q + 1) * C)
      (errorHierarchy G V f q) := by
  induction q generalizing m with
  | zero =>
    simpa only [Nat.add_zero, Nat.zero_add, pow_one, div_mul_eq_mul_div, errorHierarchy] using
      weighted_errorGenerator h hs hs1 hK hC hc hf hV hb hbV
  | succ q ih =>
    have hm : m + 1 + q + 1 = m + (q + 1) + 1 := by omega
    have iht := ih (m + 1) (hm ▸ hc) (hm ▸ hb) (hm ▸ hbV)
    have han : 0 ≤ fullErrorConstant n (m + 1 + q) K / s :=
      div_nonneg (fullErrorConstant_nonneg n _ hK) hs.le
    have hn : 0 ≤ (fullErrorConstant n (m + 1 + q) K / s) ^ (q + 1) * C :=
      mul_nonneg (pow_nonneg han _) hC
    have hbase := weighted_errorGenerator h hs hs1 hK hn
      (hc.mono_order (by omega)) (contDiffOn_errorHierarchy h hV hf q)
      (V := fun _ => 0) contDiffOn_const iht ((weightedBound_zero U s (m + 1)).mono_const hn)
    change WeightedBound U s m _ (errorGenerator G (fun _ => 0) (errorHierarchy G V f q))
    apply hbase.mono_const
    have he : m + 1 + q = m + (q + 1) := by omega
    rw [he]
    calc
      _ = (fullErrorConstant n m K / s) *
          ((fullErrorConstant n (m + (q + 1)) K / s) ^ (q + 1) * C) := by ring
      _ ≤ (fullErrorConstant n (m + (q + 1)) K / s) *
          ((fullErrorConstant n (m + (q + 1)) K / s) ^ (q + 1) * C) := by
        apply mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (fullErrorConstant_mono (Nat.le_add_right m (q + 1)) n hK) hs.le)
        exact mul_nonneg (pow_nonneg (div_nonneg (fullErrorConstant_nonneg n _ hK) hs.le) _) hC
      _ = _ := by ring
theorem weighted_residual_modeApprox {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hVsm : ContDiffOn ℝ ∞ V U)
    (hX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0)
    (hY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0)
    (hV : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0) (q m : ℕ)
    (hc : FullModeCoefficientBound G U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 1) C f)
    (hbV : WeightedBound U s (m + q + 1) C V) :
    WeightedBound U s m (fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
      (residual τ G f (modeApprox τ G V f q)) := by
  have hbound := weighted_errorHierarchy h hs hs1 hK hC hf hVsm q m hc hb hbV
  have hn : 0 ≤ (fullErrorConstant n (m + q) K / s) ^ (q + 1) * C :=
    mul_nonneg (pow_nonneg (div_nonneg (fullErrorConstant_nonneg n _ hK) hs.le) _) hC
  have hsm := contDiffOn_errorHierarchy h hVsm hf q
  have hh := weighted_tensor_complex_smul h.isOpen.uniqueDiffOn hs hn hsm hbound
    ((-((τ : ℂ) / Complex.I)) ^ q * ((τ : ℂ) / Complex.I))
  have hnorm : ‖(-((τ : ℂ) / Complex.I)) ^ q * ((τ : ℂ) / Complex.I)‖ = τ ^ (q + 1) := by
    simp only [norm_mul, norm_pow, norm_neg, norm_div, Complex.norm_I, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, pow_succ]
  rw [hnorm] at hh
  have hconstant : τ ^ (q + 1) * ((fullErrorConstant n (m + q) K / s) ^ (q + 1) * C) =
      fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C := by
    rw [div_pow, div_pow]
    ring
  rw [hconstant] at hh
  apply hh.congr
  intro p hp
  exact residual_modeApprox_power (ne_of_gt hτ) hG h.isOpen hVsm hf h.determinant
    hX hY h.good hV q p hp
public def tangentDualX (G : Field n) : Field n := fun p =>
  tangentLift (coordDeriv dx G p) (coordDeriv dy G p) 1 0
public def tangentDualY (G : Field n) : Field n := fun p =>
  tangentLift (coordDeriv dx G p) (coordDeriv dy G p) 0 1
public def normalDual (G : Field n) : Field n := fun p =>
  (goodSecond G p ⬝ᵥ goodSecond G p)⁻¹ • goodSecond G p
lemma tangentLift_columns (G : Field n) (p : Base) (u v : ℂ) :
    tangentLift (coordDeriv dx G p) (coordDeriv dy G p) u v =
      u • tangentDualX G p + v • tangentDualY G p := by
  ext i
  simp only [tangentLift, tangentDualX, tangentDualY, liftX, liftY,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma ModeDomain.tangentDualX {G : Field n} {U : Set Base} (h : ModeDomain G U) :
    ContDiffOn ℝ ∞ (tangentDualX G) U := by
  intro p hp
  exact (contDiffAt_tangentLift (contDiffAt_coordDeriv (h.smoothAt hp) dx)
    (contDiffAt_coordDeriv (h.smoothAt hp) dy) contDiffAt_const contDiffAt_const
    (h.determinant p hp)).contDiffWithinAt
lemma ModeDomain.tangentDualY {G : Field n} {U : Set Base} (h : ModeDomain G U) :
    ContDiffOn ℝ ∞ (tangentDualY G) U := by
  intro p hp
  exact (contDiffAt_tangentLift (contDiffAt_coordDeriv (h.smoothAt hp) dx)
    (contDiffAt_coordDeriv (h.smoothAt hp) dy) contDiffAt_const contDiffAt_const
    (h.determinant p hp)).contDiffWithinAt
lemma ModeDomain.normalDual {G : Field n} {U : Set Base} (h : ModeDomain G U) :
    ContDiffOn ℝ ∞ (normalDual G) U := by
  intro p hp
  have hb := contDiffAt_secondForm (h.smoothAt hp) (h.determinant p hp) dy dy
  unfold ClosedSurfaceR4.SmallModes.normalDual
  change ContDiffWithinAt ℝ ∞ (fun q => (ClosedSurfaceR4.SmallModes.secondForm G dy dy q ⬝ᵥ ClosedSurfaceR4.SmallModes.secondForm G dy dy q)⁻¹ • ClosedSurfaceR4.SmallModes.secondForm G dy dy q) U p
  simpa only [one_div, Pi.smul_def'] using
    ((contDiffAt_cdiv (a := fun _ => (1 : ℂ)) contDiffAt_const (contDiffAt_dot hb hb)
      (h.good p hp)).smul hb).contDiffWithinAt (s := U)
public structure ReconstructionCoefficientBound (G : Field n) (U : Set Base) (s : ℝ) (m : ℕ) (K : ℝ) :
    Prop extends FullModeCoefficientBound G U s m K where
  dualx : WeightedBound U s m K (tangentDualX G)
  dualy : WeightedBound U s m K (tangentDualY G)
  dualn : WeightedBound U s m K (normalDual G)
lemma ReconstructionCoefficientBound.mono_order {G : Field n} {U : Set Base} {s K : ℝ} {m r : ℕ}
    (h : ReconstructionCoefficientBound G U s m K) (hr : r ≤ m) :
    ReconstructionCoefficientBound G U s r K :=
  ⟨h.toFullModeCoefficientBound.mono_order hr, h.dualx.mono_order hr,
    h.dualy.mono_order hr, h.dualn.mono_order hr⟩
lemma weighted_smul_field {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {s C D : ℝ} {m : ℕ} {f : Scalar} {V : Field n} (hs : 0 < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hbf : WeightedBound U s m C f) (hbV : WeightedBound U s m D V) :
    WeightedBound U s m (2 ^ m * C * D) (fun p => f p • V p) := by
  apply WeightedBound.pi hU hs (by positivity)
  · intro i
    exact hf.mul (contDiffOn_pi.mp hV i)
  · intro i
    exact hbf.mul hU hs.le hC hD hf (contDiffOn_pi.mp hV i) (hbV.component hU hs.le hD hV i)
public def amplitudeCorrection (G V : Field n) (f : Tensor) : Field n :=
  let kx := reducedKx G V (component f 0) (component f 2)
  let ky := reducedKy G V (component f 1) (component f 2)
  fun p => kx p • tangentDualX G p + ky p • tangentDualY G p +
    (coordDeriv dy ky p - connectionTerm G kx ky dy dy p) • normalDual G p
lemma initialAmplitude_expansion (τ : ℝ) {G V : Field n} {f : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hf : ContDiffAt ℝ ∞ f p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    initialAmplitude τ G V f p = V p - (f p 2 / 2) • normalDual G p +
      ((τ : ℂ) / Complex.I) • amplitudeCorrection G V f p := by
  have hy := contDiffAt_reducedKy hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  unfold initialAmplitude firstParametrix firstCovectorX firstCovectorY reconstruct normalElimination
  simp only [component]
  rw [partial_const_mul (a := (τ : ℂ) / Complex.I)
    (f := reducedKy G V (component f 1) (component f 2))
    (hy.differentiableAt (by simp)) dy, connectionTerm_mul, tangentLift_mul, tangentLift_columns]
  ext i
  simp only [amplitudeCorrection, normalDual, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring
lemma contDiffOn_amplitudeCorrection {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {f : Tensor} (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (amplitudeCorrection G V f) U := by
  have hx := contDiffOn_reducedKx h hV (contDiffOn_pi.mp hf 0) (contDiffOn_pi.mp hf 2)
  have hy := contDiffOn_reducedKy h hV (contDiffOn_pi.mp hf 1) (contDiffOn_pi.mp hf 2)
  exact ((hx.smul h.tangentDualX).add (hy.smul h.tangentDualY)).add
    (((contDiffOn_coordDeriv h.isOpen hy dy).sub (contDiffOn_connectionTerm h hx hy dy dy)).smul h.normalDual)
public def amplitudeConstant (n m : ℕ) (K : ℝ) : ℝ :=
  (2 ^ (m + 1) * K + 2 ^ m * K * (1 + 2 ^ (m + 1) * K)) * targetConstant n (m + 1) K
lemma amplitudeConstant_nonneg (n m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ amplitudeConstant n m K := by
  unfold amplitudeConstant
  exact mul_nonneg (by positivity) (targetConstant_nonneg _ _ hK)
lemma weighted_amplitudeCorrection {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ReconstructionCoefficientBound G U s (m + 1) K)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hb : WeightedBound U s (m + 1) C f) (hbV : WeightedBound U s (m + 1) C V) :
    WeightedBound U s m (amplitudeConstant n m K * C / s) (amplitudeCorrection G V f) := by
  have hks := weighted_reducedK h hs.le hK hC hc.toFullModeCoefficientBound hf hV hb hbV
  have hx := contDiffOn_reducedKx h hV (contDiffOn_pi.mp hf 0) (contDiffOn_pi.mp hf 2)
  have hy := contDiffOn_reducedKy h hV (contDiffOn_pi.mp hf 1) (contDiffOn_pi.mp hf 2)
  have hn : 0 ≤ targetConstant n (m + 1) K * C := mul_nonneg (targetConstant_nonneg _ _ hK) hC
  have hcn := div_nonneg hn hs.le
  have hxm := weighted_mono_div_scale hs hs1 hn hks.1
  have hym := weighted_mono_div_scale hs hs1 hn hks.2
  have htx := weighted_smul_field h.isOpen.uniqueDiffOn hs hcn hK hx h.tangentDualX hxm
    (hc.dualx.mono_order (Nat.le_succ m))
  have hty := weighted_smul_field h.isOpen.uniqueDiffOn hs hcn hK hy h.tangentDualY hym
    (hc.dualy.mono_order (Nat.le_succ m))
  have ht := htx.add h.isOpen.uniqueDiffOn hs.le (hx.smul h.tangentDualX) (hy.smul h.tangentDualY) hty
  have hΓ := weighted_connectionTerm h hs.le hK hcn hx hy dy dy
    (hc.yyX.mono_order (Nat.le_succ m)) (hc.yyY.mono_order (Nat.le_succ m)) hxm hym
  have hd := (weighted_dy h.isOpen hs hy hks.2).sub h.isOpen.uniqueDiffOn hs.le
    (contDiffOn_coordDeriv h.isOpen hy dy) (contDiffOn_connectionTerm h hx hy dy dy) hΓ
  have hnormal := weighted_smul_field h.isOpen.uniqueDiffOn hs (by positivity) hK
    ((contDiffOn_coordDeriv h.isOpen hy dy).sub (contDiffOn_connectionTerm h hx hy dy dy))
    h.normalDual hd (hc.dualn.mono_order (Nat.le_succ m))
  have hh := ht.add h.isOpen.uniqueDiffOn hs.le
    ((hx.smul h.tangentDualX).add (hy.smul h.tangentDualY))
    (((contDiffOn_coordDeriv h.isOpen hy dy).sub (contDiffOn_connectionTerm h hx hy dy dy)).smul h.normalDual)
    hnormal
  convert hh using 1
  · unfold amplitudeConstant
    ring
  · rfl
lemma contDiffOn_initialAmplitude (τ : ℝ) {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {f : Tensor} (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (initialAmplitude τ G V f) U := by
  intro p hp
  exact (contDiffAt_initialAmplitude τ (h.smoothAt hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
public def initialConstant (n m : ℕ) (K : ℝ) : ℝ := 1 + 2 ^ m * K + amplitudeConstant n m K
lemma initialConstant_nonneg (n m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ initialConstant n m K := by
  unfold initialConstant
  exact add_nonneg (by positivity) (amplitudeConstant_nonneg _ _ hK)
lemma weighted_reconstructedLeading {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : ReconstructionCoefficientBound G U s m K)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hb : WeightedBound U s m C f) (hbV : WeightedBound U s m C V) :
    WeightedBound U s m (C + 2 ^ m * C * K)
      (fun p => V p - (f p 2 / 2) • normalDual G p) := by
  have hf2 := contDiffOn_pi.mp hf 2
  have hhalf := weighted_half h.isOpen.uniqueDiffOn hC hf2
    (hb.component h.isOpen.uniqueDiffOn hs.le hC hf 2)
  have hn := weighted_smul_field h.isOpen.uniqueDiffOn hs hC hK (hf2.div_const 2) h.normalDual
    hhalf hc.dualn
  exact hbV.sub h.isOpen.uniqueDiffOn hs.le hV ((hf2.div_const 2).smul h.normalDual) hn
lemma weighted_scaledAmplitudeCorrection {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ReconstructionCoefficientBound G U s (m + 1) K)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hb : WeightedBound U s (m + 1) C f) (hbV : WeightedBound U s (m + 1) C V) :
    WeightedBound U s m (amplitudeConstant n m K * C)
      (fun p => ((τ : ℂ) / Complex.I) • amplitudeCorrection G V f p) := by
  have hcorr := weighted_amplitudeCorrection h hs hs1 hK hC hc hf hV hb hbV
  have hsm := contDiffOn_amplitudeCorrection h hV hf
  have hsmall := hcorr.complex_smul_pi h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (amplitudeConstant_nonneg _ _ hK) hC) hs.le)
    hsm ((τ : ℂ) / Complex.I)
  have hnorm : ‖(τ : ℂ) / Complex.I‖ = τ := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  rw [hnorm] at hsmall
  apply hsmall.mono_const
  calc
    _ ≤ s * (amplitudeConstant n m K * C / s) :=
      mul_le_mul_of_nonneg_right hτs
        (div_nonneg (mul_nonneg (amplitudeConstant_nonneg _ _ hK) hC) hs.le)
    _ = _ := by field_simp
lemma weighted_initialAmplitude_expanded {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ReconstructionCoefficientBound G U s (m + 1) K)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hb : WeightedBound U s (m + 1) C f) (hbV : WeightedBound U s (m + 1) C V) :
    WeightedBound U s m (initialConstant n m K * C) (fun p => V p - (f p 2 / 2) • normalDual G p +
        ((τ : ℂ) / Complex.I) • amplitudeCorrection G V f p) := by
  have hvn := weighted_reconstructedLeading h hs hK hC (hc.mono_order (Nat.le_succ m))
    hf hV (hb.mono_order (Nat.le_succ m)) (hbV.mono_order (Nat.le_succ m))
  have hsmall := weighted_scaledAmplitudeCorrection hτ h hs hτs hs1 hK hC hc hf hV hb hbV
  have hf2 := contDiffOn_pi.mp hf 2
  have hlead : ContDiffOn ℝ ∞ (fun p => V p - (f p 2 / 2) • normalDual G p) U :=
    hV.sub ((hf2.div_const 2).smul h.normalDual)
  have hsc : ContDiffOn ℝ ∞ (fun p => ((τ : ℂ) / Complex.I) • amplitudeCorrection G V f p) U :=
    by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c := (τ : ℂ) / Complex.I)).smul (contDiffOn_amplitudeCorrection h hV hf)
  have hsum : WeightedBound U s m (C + 2 ^ m * C * K + amplitudeConstant n m K * C)
      (fun p => V p - (f p 2 / 2) • normalDual G p +
        ((τ : ℂ) / Complex.I) • amplitudeCorrection G V f p) :=
    hvn.add h.isOpen.uniqueDiffOn hs.le hlead hsc hsmall
  have he : C + 2 ^ m * C * K + amplitudeConstant n m K * C = initialConstant n m K * C := by
    unfold initialConstant
    ring
  rw [he] at hsum
  exact hsum
lemma weighted_initialAmplitude {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} {f : Tensor} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : ReconstructionCoefficientBound G U s (m + 1) K)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U)
    (hb : WeightedBound U s (m + 1) C f) (hbV : WeightedBound U s (m + 1) C V) :
    WeightedBound U s m (initialConstant n m K * C) (initialAmplitude τ G V f) := by
  have hh := weighted_initialAmplitude_expanded hτ h hs hτs hs1 hK hC hc hf hV hb hbV
  exact hh.congr (fun p hp => initialAmplitude_expansion τ (h.smoothAt hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp)) (h.determinant p hp) (h.good p hp))
lemma weighted_initialAmplitude_free_sub {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {m : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : ReconstructionCoefficientBound G U s (m + 1) K)
    (hV : ContDiffOn ℝ ∞ V U) (hbV : WeightedBound U s (m + 1) C V) :
    WeightedBound U s m (amplitudeConstant n m K * (τ / s) * C)
      (fun p => initialAmplitude τ G V (fun _ => 0) p - V p) := by
  have hz : WeightedBound U s (m + 1) C (fun _ : Base => (0 : Fin 3 → ℂ)) :=
    (weightedBound_zero U s (m + 1)).mono_const hC
  have hcorr := weighted_amplitudeCorrection h hs hs1 hK hC hc contDiffOn_const hV hz hbV
  have hsm := contDiffOn_amplitudeCorrection h hV (f := fun _ => 0) contDiffOn_const
  have hh := hcorr.complex_smul_pi h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (amplitudeConstant_nonneg _ _ hK) hC) hs.le)
    hsm ((τ : ℂ) / Complex.I)
  have hnorm : ‖(τ : ℂ) / Complex.I‖ = τ := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  rw [hnorm] at hh
  have he : τ * (amplitudeConstant n m K * C / s) =
      amplitudeConstant n m K * (τ / s) * C := by ring
  rw [he] at hh
  apply hh.congr
  intro p hp
  dsimp only
  rw [initialAmplitude_expansion τ (f := fun _ => 0) (h.smoothAt hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) contDiffAt_const
    (h.determinant p hp) (h.good p hp)]
  simp
lemma contDiffOn_modeApprox (τ : ℝ) {G V : Field n} {U : Set Base} (h : ModeDomain G U)
    {f : Tensor} (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) (q : ℕ) :
    ContDiffOn ℝ ∞ (modeApprox τ G V f q) U := by
  intro p hp
  exact (contDiffAt_modeApprox τ (h.smoothAt hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp) q).contDiffWithinAt
lemma contDiffOn_residual (τ : ℝ) {G Z : Field n} {U : Set Base} (h : ModeDomain G U)
    {f : Tensor} (hZ : ContDiffOn ℝ ∞ Z U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (residual τ G f Z) U := by
  intro p hp
  exact (contDiffAt_residual τ (h.smoothAt hp)
    ((hZ p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
public def freeModeConstant (n m : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => amplitudeConstant n m K
  | q + 1 => freeModeConstant n m K q +
      initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1)
lemma freeModeConstant_nonneg (n m q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ freeModeConstant n m K q := by
  induction q with
  | zero => exact amplitudeConstant_nonneg _ _ hK
  | succ q ih => exact add_nonneg ih (mul_nonneg (initialConstant_nonneg _ _ hK)
      (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _))
theorem weighted_modeApprox_free_sub {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hVsm : ContDiffOn ℝ ∞ V U)
    (hX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0)
    (hY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0)
    (hV : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 1) K)
    (hbV : WeightedBound U s (m + q + 1) C V) :
    WeightedBound U s m (freeModeConstant n m K q * (τ / s) * C)
      (fun p => modeApprox τ G V (fun _ => 0) q p - V p) := by
  induction q with
  | zero =>
    simpa only [Nat.add_zero, freeModeConstant, modeApprox] using
      weighted_initialAmplitude_free_sub hτ h hs hs1 hK hC hc hVsm hbV
  | succ q ih =>
    have hi := ih (hc.mono_order (by omega)) (hbV.mono_order (by omega))
    have hm : m + 1 + q + 1 = m + (q + 1) + 1 := by omega
    have hce : ReconstructionCoefficientBound G U s (m + 1 + q + 1) K := hm ▸ hc
    have hbe : WeightedBound U s (m + 1 + q + 1) C V := hm ▸ hbV
    have hzero : WeightedBound U s (m + 1 + q + 1) C (fun _ : Base => (0 : Fin 3 → ℂ)) :=
      (weightedBound_zero U s _).mono_const hC
    have hr := weighted_residual_modeApprox hτ hG h hs hs1 hK hC
      contDiffOn_const hVsm hX hY hV q (m + 1) hce.toFullModeCoefficientBound hzero hbe
    have hrsm := contDiffOn_residual τ h (contDiffOn_modeApprox τ h hVsm (f := fun _ => 0) contDiffOn_const q)
      (f := fun _ => 0) contDiffOn_const
    have hn : 0 ≤ fullErrorConstant n (m + 1 + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C :=
      mul_nonneg (mul_nonneg (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _)
        (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
    have hp := weighted_initialAmplitude hτ h hs hτs hs1 hK hn
      (hc.mono_order (by omega)) hrsm (V := fun _ => 0) contDiffOn_const hr
      ((weightedBound_zero U s (m + 1)).mono_const hn)
    have hp' : WeightedBound U s m
        (initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * (τ / s) * C)
        (zeroParametrix τ G (residual τ G (fun _ => 0) (modeApprox τ G V (fun _ => 0) q))) := by
      apply hp.mono_const
      have hpow : (τ / s) ^ (q + 1) ≤ τ / s := by
        simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hτ.le hs.le)
          ((div_le_one hs).2 hτs) (Nat.le_add_left 1 q)
      calc
        _ = (initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s) ^ (q + 1) := by ring
        _ ≤ (initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s) := mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (mul_nonneg (initialConstant_nonneg _ _ hK)
              (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _)) hC)
        _ = _ := by ring
    have hpSm := contDiffOn_initialAmplitude τ h (V := fun _ => 0) contDiffOn_const hrsm
    have hh := hi.sub h.isOpen.uniqueDiffOn hs.le
      ((contDiffOn_modeApprox τ h hVsm (f := fun _ => 0) contDiffOn_const q).sub hVsm) hpSm hp'
    have he : freeModeConstant n m K q * (τ / s) * C +
        initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * (τ / s) * C =
        freeModeConstant n m K (q + 1) * (τ / s) * C := by
      simp only [freeModeConstant]
      ring
    rw [he] at hh
    apply hh.congr
    intro p hp
    simp only [modeApprox, zeroParametrix]
    abel
end Quantitative
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.QuadraticMean
public abbrev Base := ℝ × ℝ
public abbrev CVec (n : ℕ) := Fin n → ℂ
public abbrev RVec (n : ℕ) := Fin n → ℝ
public def realPart {n : ℕ} (Z : CVec n) : RVec n := fun i => (Z i).re
public def conjugate {n : ℕ} (Z : CVec n) : CVec n := fun i => star (Z i)
public def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)
public def realMode {n : ℕ} (θ : ℝ) (Z : CVec n) : RVec n := realPart (phase θ • Z)
lemma phase_add (θ ψ : ℝ) : phase (θ + ψ) = phase θ * phase ψ := by
  simp only [phase, ofReal_add, add_mul, Complex.exp_add]
lemma phase_conj (θ : ℝ) : star (phase θ) = phase (-θ) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg]
  congr 1
  ring
lemma phase_sub (θ ψ : ℝ) : phase (θ - ψ) = phase θ * star (phase ψ) := by
  rw [phase_conj, ← phase_add, sub_eq_add_neg]
lemma phase_zero : phase 0 = 1 := by simp [phase]
lemma real_product (a b : ℂ) : a.re * b.re = ((a * star b).re + (a * b).re) / 2 := by
  simp only [Complex.star_def, mul_re, conj_re, conj_im]
  ring
lemma mode_product (θ ψ : ℝ) (a b : ℂ) :
    (phase θ * a).re * (phase ψ * b).re =
      ((phase (θ - ψ) * (a * star b)).re + (phase (θ + ψ) * (a * b)).re) / 2 := by
  rw [real_product, phase_sub, phase_add]
  simp only [Complex.star_def, map_mul]
  congr 2 <;> congr 1 <;> ring
theorem realMode_dot {n : ℕ} (θ ψ : ℝ) (A B : CVec n) :
    realMode θ A ⬝ᵥ realMode ψ B =
      ((phase (θ - ψ) * (A ⬝ᵥ conjugate B)).re +
        (phase (θ + ψ) * (A ⬝ᵥ B)).re) / 2 := by
  unfold realMode realPart dotProduct conjugate
  simp only [Pi.smul_apply, smul_eq_mul, mode_product, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
theorem realMode_self_phase {n : ℕ} (θ : ℝ) (A B : CVec n) :
    realMode θ A ⬝ᵥ realMode θ B =
      (A ⬝ᵥ conjugate B).re / 2 + (phase (2 * θ) * (A ⬝ᵥ B)).re / 2 := by
  rw [realMode_dot, sub_self, phase_zero, one_mul]
  have h : θ + θ = 2 * θ := by ring
  rw [h, add_div]
public def derivativeAmplitude {n : ℕ} (τ : ℝ) (φ : Base → ℝ) (Z : Base → CVec n)
    (v : Base) (p : Base) : CVec n :=
  fderiv ℝ Z p v + (I / (τ : ℂ) * (fderiv ℝ φ p v : ℂ)) • Z p
public def displacement {n : ℕ} (τ : ℝ) (φ : Base → ℝ) (Z : Base → CVec n) : Base → RVec n :=
  fun p => realMode (φ p / τ) (Z p)
public def realPartCLM (n : ℕ) : CVec n →L[ℝ] RVec n :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
lemma realPartCLM_apply {n : ℕ} (Z : CVec n) : realPartCLM n Z = realPart Z := rfl
lemma phase_comp_hasFDerivAt {φ : Base → ℝ} {p : Base}
    (hφ : DifferentiableAt ℝ φ p) (τ : ℝ) :
    HasFDerivAt (fun q => phase (φ q / τ))
      (phase (φ p / τ) • ((I / (τ : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ φ p)))) p := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p hφ.hasFDerivAt).const_mul
    (I / (τ : ℂ))).cexp
  have he (q : Base) : phase (φ q / τ) = Complex.exp (I / (τ : ℂ) * (φ q : ℂ)) := by
    simp only [phase, ofReal_div]
    congr 1
    ring
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, he] using h
lemma derivative_displacement {n : ℕ} {φ : Base → ℝ} {Z : Base → CVec n} {p : Base}
    (hφ : DifferentiableAt ℝ φ p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) (v : Base) :
    fderiv ℝ (displacement τ φ Z) p v =
      realMode (φ p / τ) (derivativeAmplitude τ φ Z v p) := by
  have hc := ((phase_comp_hasFDerivAt hφ τ).fun_smul hZ.hasFDerivAt)
  have hr := (realPartCLM n).hasFDerivAt.comp p hc
  simp only [Function.comp_def] at hr
  rw [show displacement τ φ Z = fun q => realPartCLM n (phase (φ q / τ) • Z q) from rfl,
    hr.fderiv]
  ext i
  simp only [realPartCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    Complex.reCLM_apply, ContinuousLinearMap.proj_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Complex.ofRealCLM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    realMode, realPart, derivativeAmplitude]
  congr 1
  ring
public def zeroPair {n : ℕ} (A B : CVec n) : ℝ := (A ⬝ᵥ conjugate B).re / 2
public def doublePair {n : ℕ} (θ : ℝ) (A B : CVec n) : ℝ :=
  (phase (2 * θ) * (A ⬝ᵥ B)).re / 2
public def crossPair {n : ℕ} (θ ψ : ℝ) (A B : CVec n) : ℝ :=
  ((phase (θ - ψ) * (A ⬝ᵥ conjugate B)).re +
    (phase (θ + ψ) * (A ⬝ᵥ B)).re) / 2
theorem finite_phase_expansion {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (A B : ι → CVec n) :
    (∑ i, realMode (θ i) (A i)) ⬝ᵥ (∑ i, realMode (θ i) (B i)) =
      (∑ i, zeroPair (A i) (B i)) + (∑ i, doublePair (θ i) (A i) (B i)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, crossPair (θ i) (θ j) (A i) (B j) := by
  simp only [sum_dotProduct, dotProduct_sum]
  have hi (i : ι) :
      ∑ j, realMode (θ i) (A i) ⬝ᵥ realMode (θ j) (B j) =
        zeroPair (A i) (B i) + doublePair (θ i) (A i) (B i) +
          ∑ j ∈ Finset.univ.erase i, crossPair (θ i) (θ j) (A i) (B j) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), realMode_self_phase]
    simp only [realMode_dot, crossPair, zeroPair, doublePair]
    ring
  rw [Finset.sum_comm]
  simp only [hi, Finset.sum_add_distrib]
lemma differentiableAt_displacement {n : ℕ} {φ : Base → ℝ} {Z : Base → CVec n} {p : Base}
    (hφ : DifferentiableAt ℝ φ p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) :
    DifferentiableAt ℝ (displacement τ φ Z) p :=
  ((realPartCLM n).hasFDerivAt.comp p
    ((phase_comp_hasFDerivAt hφ τ).fun_smul hZ.hasFDerivAt)).differentiableAt
public def sumDisplacement {n : ℕ} {ι : Type*} [Fintype ι]
    (τ : ℝ) (φ : ι → Base → ℝ) (Z : ι → Base → CVec n) : Base → RVec n :=
  fun p => ∑ i, displacement τ (φ i) (Z i) p
public def quadraticMetric {n : ℕ} (U : Base → RVec n) (v w p : Base) : ℝ :=
  fderiv ℝ U p v ⬝ᵥ fderiv ℝ U p w
public def meanMetric {n : ℕ} {ι : Type*} [Fintype ι]
    (τ : ℝ) (φ : ι → Base → ℝ) (Z : ι → Base → CVec n) (v w p : Base) : ℝ :=
  ∑ i, zeroPair (derivativeAmplitude τ (φ i) (Z i) v p)
    (derivativeAmplitude τ (φ i) (Z i) w p)
theorem quadraticMetric_expansion {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) {φ : ι → Base → ℝ} {Z : ι → Base → CVec n} {p : Base}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) p) (hZ : ∀ i, DifferentiableAt ℝ (Z i) p)
    (v w : Base) :
    quadraticMetric (sumDisplacement τ φ Z) v w p = meanMetric τ φ Z v w p +
      (∑ i, doublePair (φ i p / τ) (derivativeAmplitude τ (φ i) (Z i) v p)
        (derivativeAmplitude τ (φ i) (Z i) w p)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        crossPair (φ i p / τ) (φ j p / τ) (derivativeAmplitude τ (φ i) (Z i) v p)
          (derivativeAmplitude τ (φ j) (Z j) w p) := by
  have hd (v : Base) : fderiv ℝ (sumDisplacement τ φ Z) p v =
      ∑ i, realMode (φ i p / τ) (derivativeAmplitude τ (φ i) (Z i) v p) := by
    unfold sumDisplacement
    rw [fderiv_fun_sum (fun i _ => differentiableAt_displacement (hφ i) (hZ i) τ)]
    simp only [sum_apply, derivative_displacement (hφ _) (hZ _)]
  rw [quadraticMetric, hd v, hd w, finite_phase_expansion]
  rfl
public def leadingAmplitude {n : ℕ} (δ b ξ : ℝ) (N : RVec n) : CVec n :=
  fun j => I * ((Real.sqrt 2 * δ * b * ξ * N j : ℝ) : ℂ)
lemma leadingAmplitude_zeroPair {n : ℕ} (δ b ξ ζ : ℝ) (N : RVec n)
    (hN : N ⬝ᵥ N = 1) :
    zeroPair (leadingAmplitude δ b ξ N) (leadingAmplitude δ b ζ N) =
      δ ^ 2 * b ^ 2 * ξ * ζ := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold zeroPair dotProduct conjugate leadingAmplitude
  simp only [Complex.star_def, map_mul, conj_I, conj_ofReal, Complex.re_sum,
    mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
    zero_sub, sub_zero, zero_add, one_mul, neg_re, neg_im, neg_zero]
  have he (j : Fin n) :
      -(Real.sqrt 2 * δ * b * ξ * N j * -(Real.sqrt 2 * δ * b * ζ * N j)) =
        (2 * δ ^ 2 * b ^ 2 * ξ * ζ) * (N j * N j) := by
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * δ ^ 2 * b ^ 2 * ξ * ζ * (N j * N j) := by ring
      _ = _ := by rw [hs]
  simp only [neg_one_mul, he, ← Finset.mul_sum]
  change 2 * δ ^ 2 * b ^ 2 * ξ * ζ * (N ⬝ᵥ N) / 2 = _
  rw [hN]
  ring
end ClosedSurfaceR4.QuadraticMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
lemma contDiffOn_coordDeriv_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Base} (hU : IsOpen U) {f : Base → E} (hf : ContDiffOn ℝ ∞ f U) (v : Base) :
    ContDiffOn ℝ ∞ (coordDeriv v f) U := by
  intro p hp
  exact (contDiffAt_coordDeriv ((hf p hp).contDiffAt (hU.mem_nhds hp)) v).contDiffWithinAt
public def gradientAmplitude {n : ℕ} (τ : ℝ) (Z : Field n) (v : Base) : Field n :=
  fun p => coordDeriv v Z p + (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • Z p
lemma gradientAmplitude_eq {n : ℕ} (τ : ℝ) (Z : Field n) (v : Base) (p : Base) :
    gradientAmplitude τ Z v p =
      ClosedSurfaceR4.QuadraticMean.derivativeAmplitude τ Prod.fst Z v p := by
  simp [gradientAmplitude, ClosedSurfaceR4.QuadraticMean.derivativeAmplitude,
    coordDeriv, fderiv_fst]
lemma contDiffOn_gradientAmplitude {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {Z : Field n} (hZ : ContDiffOn ℝ ∞ Z U) (τ : ℝ) (v : Base) :
    ContDiffOn ℝ ∞ (gradientAmplitude τ Z v) U := by
  have hh : ContDiffOn ℝ ∞ (fun p => (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • Z p) U := by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c := Complex.I / (τ : ℂ) * (v.1 : ℂ))).smul hZ
  exact (contDiffOn_coordDeriv_vector hU hZ v).add hh
lemma gradientAmplitude_sub_leading {n : ℕ} (τ : ℝ) (Z V : Field n) (v p : Base) :
    gradientAmplitude τ Z v p - (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • V p =
      coordDeriv v Z p + (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • (Z p - V p) := by
  simp only [gradientAmplitude, smul_sub]
  abel
lemma weighted_modeApprox_free {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hVsm : ContDiffOn ℝ ∞ V U)
    (hX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0)
    (hY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0)
    (hV : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 1) K)
    (hbV : WeightedBound U s (m + q + 1) C V) :
    WeightedBound U s m ((1 + freeModeConstant n m K q) * C)
      (modeApprox τ G V (fun _ => 0) q) := by
  have he := weighted_modeApprox_free_sub hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q m hc hbV
  have hz := contDiffOn_modeApprox τ h hVsm (f := fun _ => 0) contDiffOn_const q
  have hv := hbV.mono_order (show m ≤ m + q + 1 by omega)
  have ha := hv.add h.isOpen.uniqueDiffOn hs.le hVsm (hz.sub hVsm) he
  have ha' : WeightedBound U s m (C + freeModeConstant n m K q * (τ / s) * C)
      (modeApprox τ G V (fun _ => 0) q) := ha.congr (fun _ _ => by dsimp only; abel)
  apply ha'.mono_const
  have hrat : τ / s ≤ 1 := (div_le_one hs).2 hτs
  have hnon := mul_nonneg (freeModeConstant_nonneg n m q hK) hC
  nlinarith [mul_le_mul_of_nonneg_left hrat hnon]
public def gradientErrorConstant (n m : ℕ) (K : ℝ) (q : ℕ) : ℝ :=
  1 + freeModeConstant n (m + 1) K q + freeModeConstant n m K q
lemma gradientErrorConstant_pos (n m q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 < gradientErrorConstant n m K q := by
  have h1 := freeModeConstant_nonneg n (m + 1) q hK
  have h0 := freeModeConstant_nonneg n m q hK
  unfold gradientErrorConstant
  linarith
theorem weighted_gradientAmplitude_free_error {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hVsm : ContDiffOn ℝ ∞ V U)
    (hX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0)
    (hY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0)
    (hV : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 2) K)
    (hbV : WeightedBound U s (m + q + 2) C V)
    (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m (gradientErrorConstant n m K q * (C / s))
      (fun p => gradientAmplitude τ (modeApprox τ G V (fun _ => 0) q) v p -
        (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • V p) := by
  have hm : m + 1 + q + 1 = m + q + 2 := by omega
  have hc' : ReconstructionCoefficientBound G U s (m + 1 + q + 1) K := hm.symm ▸ hc
  have hb' : WeightedBound U s (m + 1 + q + 1) C V := hm.symm ▸ hbV
  have hbZ := weighted_modeApprox_free hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q (m + 1) hc' hb'
  have hZsm := contDiffOn_modeApprox τ h hVsm (f := fun _ => 0) contDiffOn_const q
  have hd := hbZ.directional h.isOpen hs hZsm v
  have hdn : 0 ≤ (1 + freeModeConstant n (m + 1) K q) * C / s := by
    exact div_nonneg (mul_nonneg (by linarith [freeModeConstant_nonneg n (m + 1) q hK]) hC) hs.le
  have hd' : WeightedBound U s m ((1 + freeModeConstant n (m + 1) K q) * C / s)
      (coordDeriv v (modeApprox τ G V (fun _ => 0) q)) := by
    exact hd.mono_const (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hdn)
  have he := weighted_modeApprox_free_sub hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q m
    (hc.mono_order (by omega)) (hbV.mono_order (by omega))
  have hen := mul_nonneg (mul_nonneg (freeModeConstant_nonneg n m q hK)
    (div_nonneg hτ.le hs.le)) hC
  have he' := he.complex_smul_pi h.isOpen.uniqueDiffOn hs hen (hZsm.sub hVsm)
    (Complex.I / (τ : ℂ) * (v.1 : ℂ))
  have hnorm : ‖Complex.I / (τ : ℂ) * (v.1 : ℂ)‖ ≤ 1 / τ := by
    rw [norm_mul, norm_div]
    simp only [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one hτ.le)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  have he'' : WeightedBound U s m (freeModeConstant n m K q * C / s)
      (fun p => (Complex.I / (τ : ℂ) * (v.1 : ℂ)) •
        (modeApprox τ G V (fun _ => 0) q p - V p)) := by
    apply he'.mono_const
    calc
      _ ≤ (1 / τ) * (freeModeConstant n m K q * (τ / s) * C) :=
        mul_le_mul_of_nonneg_right hnorm hen
      _ = _ := by field_simp [ne_of_gt hτ]
  have hsc : ContDiffOn ℝ ∞ (fun p => (Complex.I / (τ : ℂ) * (v.1 : ℂ)) •
      (modeApprox τ G V (fun _ => 0) q p - V p)) U := by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c := Complex.I / (τ : ℂ) * (v.1 : ℂ))).smul (hZsm.sub hVsm)
  have ha := hd'.add h.isOpen.uniqueDiffOn hs.le (contDiffOn_coordDeriv_vector h.isOpen hZsm v) hsc he''
  have heq : (1 + freeModeConstant n (m + 1) K q) * C / s + freeModeConstant n m K q * C / s =
      gradientErrorConstant n m K q * (C / s) := by unfold gradientErrorConstant; ring
  rw [heq] at ha
  exact ha.congr (fun p _ => gradientAmplitude_sub_leading τ _ V v p)
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.QuadraticMean
open ClosedSurfaceR4.WeightedEstimates
lemma contDiffOn_conjugate {n : ℕ} {U : Set Base} {Z : Base → CVec n}
    (hZ : ContDiffOn ℝ ∞ Z U) : ContDiffOn ℝ ∞ (fun p => conjugate (Z p)) U := by
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_pi.mp hZ i)
lemma weighted_conjugate {n : ℕ} {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} {Z : Base → CVec n} (hs : 0 < s) (hC : 0 ≤ C)
    (hZ : ContDiffOn ℝ ∞ Z U) (hbZ : WeightedBound U s m C Z) :
    WeightedBound U s m C (fun p => conjugate (Z p)) := by
  apply WeightedBound.pi hU hs hC
  · intro i
    exact Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_pi.mp hZ i)
  · intro i
    have hh := (hbZ.component hU hs.le hC hZ i).linear hU hs.le
      (contDiffOn_pi.mp hZ i) Complex.conjCLE.toContinuousLinearMap
    apply hh.mono_const
    apply mul_le_of_le_one_left hC
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
public def halfReCLM : ℂ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • Complex.reCLM
lemma halfReCLM_apply (z : ℂ) : halfReCLM z = z.re / 2 := by
  simp [halfReCLM, div_eq_mul_inv, mul_comm]
lemma halfReCLM_norm_le : ‖halfReCLM‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [halfReCLM_apply]
  simp only [norm_div, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), one_mul]
  have hr := Complex.abs_re_le_norm z
  linarith [norm_nonneg z]
lemma contDiffOn_zeroPair {n : ℕ} {U : Set Base} {A B : Base → CVec n}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun p => zeroPair (A p) (B p)) U := by
  have hc := contDiffOn_conjugate hB
  have hd : ContDiffOn ℝ ∞ (fun p => A p ⬝ᵥ conjugate (B p)) U :=
    ContDiffOn.sum (fun i _ => (contDiffOn_pi.mp hA i).mul (contDiffOn_pi.mp hc i))
  simpa only [Function.comp_def, halfReCLM_apply, zeroPair] using
    halfReCLM.contDiff.comp_contDiffOn hd
lemma weighted_zeroPair {n : ℕ} {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {s C D : ℝ} {m : ℕ} {A B : Base → CVec n} (hs : 0 < s)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hbA : WeightedBound U s m C A) (hbB : WeightedBound U s m D B) :
    WeightedBound U s m ((n : ℝ) * (2 ^ m * C * D))
      (fun p => zeroPair (A p) (B p)) := by
  have hc := contDiffOn_conjugate hB
  have hbc := weighted_conjugate hU hs hD hB hbB
  have hd := hbA.dot hU hs.le hC hD hA hc hbc
  have hds : ContDiffOn ℝ ∞ (fun p => A p ⬝ᵥ conjugate (B p)) U :=
    ContDiffOn.sum (fun i _ => (contDiffOn_pi.mp hA i).mul (contDiffOn_pi.mp hc i))
  have hh := hd.linear hU hs.le hds halfReCLM
  simp only [Fintype.card_fin] at hh
  have hn : 0 ≤ (n : ℝ) * (2 ^ m * C * D) := by positivity
  have hh' := hh.mono_const (mul_le_of_le_one_left hn halfReCLM_norm_le)
  simpa only [Function.comp_def, halfReCLM_apply, zeroPair, Fintype.card_fin] using hh'
lemma zeroPair_sub_left {n : ℕ} (A B C : CVec n) :
    zeroPair (A - B) C = zeroPair A C - zeroPair B C := by
  simp [zeroPair, sub_dotProduct, sub_div]
lemma zeroPair_sub_right {n : ℕ} (A B C : CVec n) :
    zeroPair A (B - C) = zeroPair A B - zeroPair A C := by
  have hc : conjugate (B - C) = conjugate B - conjugate C := by ext i; simp [conjugate]
  simp [zeroPair, hc, dotProduct_sub, sub_div]
lemma zeroPair_error_identity {n : ℕ} (A B Z W : CVec n) :
    zeroPair Z W - zeroPair A B = zeroPair (Z - A) W + zeroPair A (W - B) := by
  rw [zeroPair_sub_left, zeroPair_sub_right]
  ring
theorem weighted_zeroPair_error {n : ℕ} {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {s C D E F : ℝ} {m : ℕ} {A B Z W : Base → CVec n} (hs : 0 < s)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hW : ContDiffOn ℝ ∞ W U)
    (hbA : WeightedBound U s m C A) (hbW : WeightedBound U s m D W)
    (heZ : WeightedBound U s m E (fun p => Z p - A p))
    (heW : WeightedBound U s m F (fun p => W p - B p)) :
    WeightedBound U s m ((n : ℝ) * 2 ^ m * (E * D + C * F))
      (fun p => zeroPair (Z p) (W p) - zeroPair (A p) (B p)) := by
  have h1 := weighted_zeroPair hU hs hE hD (hZ.sub hA) hW heZ hbW
  have h2 := weighted_zeroPair hU hs hC hF hA (hW.sub hB) hbA heW
  have hh := h1.add hU hs.le (contDiffOn_zeroPair (hZ.sub hA) hW)
    (contDiffOn_zeroPair hA (hW.sub hB)) h2
  have he : (n : ℝ) * (2 ^ m * E * D) + (n : ℝ) * (2 ^ m * C * F) =
      (n : ℝ) * 2 ^ m * (E * D + C * F) := by ring
  rw [he] at hh
  exact hh.congr (fun p _ => zeroPair_error_identity (A p) (B p) (Z p) (W p))
end ClosedSurfaceR4.QuadraticMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
public structure FreeCoefficient {n : ℕ} (G : Field n) (U : Set Base) (V : Field n) : Prop where
  smooth : ContDiffOn ℝ ∞ V U
  perpX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0
  perpY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0
  perpSecond : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0
lemma FreeCoefficient.sub {n : ℕ} {G V W : Field n} {U : Set Base}
    (hV : FreeCoefficient G U V) (hW : FreeCoefficient G U W) :
    FreeCoefficient G U (fun p => V p - W p) := by
  refine ⟨hV.smooth.sub hW.smooth, ?_, ?_, ?_⟩
  · intro p hp; simp [dotProduct_sub, hV.perpX p hp, hW.perpX p hp]
  · intro p hp; simp [dotProduct_sub, hV.perpY p hp, hW.perpY p hp]
  · intro p hp; simp [dotProduct_sub, hV.perpSecond p hp, hW.perpSecond p hp]
public def leadingDerivative {n : ℕ} (τ : ℝ) (V : Field n) (v : Base) : Field n :=
  fun p => (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • V p
lemma contDiffOn_leadingDerivative {n : ℕ} (τ : ℝ) {V : Field n} {U : Set Base}
    (hV : ContDiffOn ℝ ∞ V U) (v : Base) :
    ContDiffOn ℝ ∞ (leadingDerivative τ V v) U := by
  unfold leadingDerivative
  simpa only [Pi.smul_def'] using
    (contDiffOn_const (c := Complex.I / (τ : ℂ) * (v.1 : ℂ))).smul hV
lemma weighted_leadingDerivative {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {V : Field n}
    {U : Set Base} (hU : UniqueDiffOn ℝ U) {s C : ℝ} {m : ℕ} (hs : 0 < s)
    (hC : 0 ≤ C) (hV : ContDiffOn ℝ ∞ V U) (hb : WeightedBound U s m C V)
    (v : Base) (hv : ‖v‖ ≤ 1) : WeightedBound U s m (C / τ) (leadingDerivative τ V v) := by
  have hh := hb.complex_smul_pi hU hs hC hV (Complex.I / (τ : ℂ) * (v.1 : ℂ))
  apply hh.mono_const
  have hn : ‖Complex.I / (τ : ℂ) * (v.1 : ℂ)‖ ≤ 1 / τ := by
    rw [norm_mul, norm_div]
    simp only [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one hτ.le)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using mul_le_mul_of_nonneg_right hn hC
lemma weighted_gradient_free {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {G V : Field n}
    (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hV : FreeCoefficient G U V) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 2) K)
    (hbV : WeightedBound U s (m + q + 2) C V) (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m ((1 + gradientErrorConstant n m K q) * (C / τ))
      (gradientAmplitude τ (modeApprox τ G V (fun _ => 0) q) v) := by
  have he := weighted_gradientAmplitude_free_error hτ hG h hs hτs hs1 hK hC
    hV.smooth hV.perpX hV.perpY hV.perpSecond q m hc hbV v hv
  have hl := weighted_leadingDerivative hτ h.isOpen.uniqueDiffOn hs hC hV.smooth
    (hbV.mono_order (show m ≤ m + q + 2 by omega)) v hv
  have hE := (gradientErrorConstant_pos n m q hK).le
  have hZ := contDiffOn_modeApprox τ h hV.smooth (f := fun _ => 0) contDiffOn_const q
  have hsZ := contDiffOn_gradientAmplitude h.isOpen hZ τ v
  have hsL := contDiffOn_leadingDerivative τ hV.smooth v
  have ha := he.add h.isOpen.uniqueDiffOn hs.le (hsZ.sub hsL) hsL hl
  have ha' := ha.congr (fun p _ => (sub_add_cancel _ _).symm)
  apply ha'.mono_const
  have hdiv : C / s ≤ C / τ := div_le_div_of_nonneg_left hC hτ hτs
  nlinarith [mul_le_mul_of_nonneg_left hdiv hE]
public def modeMeanError {n : ℕ} (τ : ℝ) (G V W : Field n) (q : ℕ) (v w : Base) : Base → ℝ :=
  fun p => ClosedSurfaceR4.QuadraticMean.zeroPair
      (gradientAmplitude τ (modeApprox τ G V (fun _ => 0) q) v p)
      (gradientAmplitude τ (modeApprox τ G W (fun _ => 0) q) w p) -
    ClosedSurfaceR4.QuadraticMean.zeroPair (leadingDerivative τ V v p) (leadingDerivative τ W w p)
public def meanErrorConstant (n m : ℕ) (K : ℝ) (q : ℕ) : ℝ :=
  (n : ℝ) * 2 ^ m * gradientErrorConstant n m K q * (2 + gradientErrorConstant n m K q)
lemma meanErrorConstant_nonneg (n m q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ meanErrorConstant n m K q := by
  have hE := (gradientErrorConstant_pos n m q hK).le
  unfold meanErrorConstant
  positivity
theorem weighted_modeMeanError {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {G V W : Field n}
    (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C D : ℝ} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hV : FreeCoefficient G U V) (hW : FreeCoefficient G U W) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 2) K)
    (hbV : WeightedBound U s (m + q + 2) C V)
    (hbW : WeightedBound U s (m + q + 2) D W)
    (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedBound U s m (meanErrorConstant n m K q * (C * D / (s * τ)))
      (modeMeanError τ G V W q v w) := by
  have hE := (gradientErrorConstant_pos n m q hK).le
  have hZV := contDiffOn_modeApprox τ h hV.smooth (f := fun _ => 0) contDiffOn_const q
  have hZW := contDiffOn_modeApprox τ h hW.smooth (f := fun _ => 0) contDiffOn_const q
  have hA := contDiffOn_leadingDerivative τ hV.smooth v
  have hB := contDiffOn_leadingDerivative τ hW.smooth w
  have hZ := contDiffOn_gradientAmplitude h.isOpen hZV τ v
  have hY := contDiffOn_gradientAmplitude h.isOpen hZW τ w
  have hbA := weighted_leadingDerivative hτ h.isOpen.uniqueDiffOn hs hC hV.smooth
    (hbV.mono_order (show m ≤ m + q + 2 by omega)) v hv
  have hbY := weighted_gradient_free hτ hG h hs hτs hs1 hK hD hW q m hc hbW w hw
  have heZ := weighted_gradientAmplitude_free_error hτ hG h hs hτs hs1 hK hC
    hV.smooth hV.perpX hV.perpY hV.perpSecond q m hc hbV v hv
  have heY := weighted_gradientAmplitude_free_error hτ hG h hs hτs hs1 hK hD
    hW.smooth hW.perpX hW.perpY hW.perpSecond q m hc hbW w hw
  have hnC : 0 ≤ C / τ := div_nonneg hC hτ.le
  have hnD : 0 ≤ (1 + gradientErrorConstant n m K q) * (D / τ) := by positivity
  have hnE : 0 ≤ gradientErrorConstant n m K q * (C / s) := by positivity
  have hnF : 0 ≤ gradientErrorConstant n m K q * (D / s) := by positivity
  have hh := ClosedSurfaceR4.QuadraticMean.weighted_zeroPair_error h.isOpen.uniqueDiffOn hs
    hnC hnD hnE hnF hA hB hZ hY hbA hbY heZ heY
  have heq : (n : ℝ) * 2 ^ m *
      (gradientErrorConstant n m K q * (C / s) *
        ((1 + gradientErrorConstant n m K q) * (D / τ)) +
        C / τ * (gradientErrorConstant n m K q * (D / s))) =
      meanErrorConstant n m K q * (C * D / (s * τ)) := by
    unfold meanErrorConstant
    ring
  rw [heq] at hh
  exact hh
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.NormalFrame
public abbrev Vec := Fin 4 → ℝ
public def minor3 (X Y B : Vec) (i j k : Fin 4) : ℝ :=
  X i * (Y j * B k - Y k * B j) - X j * (Y i * B k - Y k * B i) +
    X k * (Y i * B j - Y j * B i)
public def perpProduct (X Y B : Vec) : Vec :=
  ![-minor3 X Y B 1 2 3, minor3 X Y B 0 2 3,
    -minor3 X Y B 0 1 3, minor3 X Y B 0 1 2]
public def gramDet (X Y : Vec) : ℝ := (X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) ^ 2
public def unitPerp (X Y B : Vec) : Vec :=
  (Real.sqrt (perpProduct X Y B ⬝ᵥ perpProduct X Y B))⁻¹ • perpProduct X Y B
lemma dot_perp_left (X Y B : Vec) : X ⬝ᵥ perpProduct X Y B = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, perpProduct, minor3]
  ring
lemma dot_perp_middle (X Y B : Vec) : Y ⬝ᵥ perpProduct X Y B = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, perpProduct, minor3]
  ring
lemma dot_perp_right (X Y B : Vec) : B ⬝ᵥ perpProduct X Y B = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, perpProduct, minor3]
  ring
lemma perp_sq (X Y B : Vec) :
    perpProduct X Y B ⬝ᵥ perpProduct X Y B =
      gramDet X Y * (B ⬝ᵥ B) - (X ⬝ᵥ X) * (Y ⬝ᵥ B) ^ 2 -
        (Y ⬝ᵥ Y) * (X ⬝ᵥ B) ^ 2 + 2 * (X ⬝ᵥ Y) * (X ⬝ᵥ B) * (Y ⬝ᵥ B) := by
  simp [dotProduct, Fin.sum_univ_succ, perpProduct, minor3, gramDet]
  ring
lemma gramDet_sum_sq (X Y : Vec) : gramDet X Y =
    (X 0 * Y 1 - X 1 * Y 0) ^ 2 + (X 0 * Y 2 - X 2 * Y 0) ^ 2 +
    (X 0 * Y 3 - X 3 * Y 0) ^ 2 + (X 1 * Y 2 - X 2 * Y 1) ^ 2 +
    (X 1 * Y 3 - X 3 * Y 1) ^ 2 + (X 2 * Y 3 - X 3 * Y 2) ^ 2 := by
  simp [gramDet, dotProduct, Fin.sum_univ_succ]
  ring
lemma gramDet_nonneg (X Y : Vec) : 0 ≤ gramDet X Y := by
  rw [gramDet_sum_sq]
  positivity
lemma gramDet_pos {X Y : Vec} (h : gramDet X Y ≠ 0) : 0 < gramDet X Y :=
  (gramDet_nonneg X Y).lt_of_ne' h
lemma perp_sq_pos {X Y B : Vec} (hD : gramDet X Y ≠ 0) (hB : B ≠ 0)
    (hX : X ⬝ᵥ B = 0) (hY : Y ⬝ᵥ B = 0) :
    0 < perpProduct X Y B ⬝ᵥ perpProduct X Y B := by
  rw [perp_sq, hX, hY]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero]
  have hb : 0 < B ⬝ᵥ B := by
    have hbb : 0 ≤ B ⬝ᵥ B := Finset.sum_nonneg (fun i _ => mul_self_nonneg (B i))
    exact hbb.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hB)
  exact mul_pos (gramDet_pos hD) hb
lemma unitPerp_orthogonal (X Y B : Vec) :
    X ⬝ᵥ unitPerp X Y B = 0 ∧ Y ⬝ᵥ unitPerp X Y B = 0 ∧ B ⬝ᵥ unitPerp X Y B = 0 := by
  simp only [unitPerp, dotProduct_smul, smul_eq_mul, dot_perp_left, dot_perp_middle,
    dot_perp_right, mul_zero, and_self]
lemma unitPerp_unit {X Y B : Vec} (hD : gramDet X Y ≠ 0) (hB : B ≠ 0)
    (hX : X ⬝ᵥ B = 0) (hY : Y ⬝ᵥ B = 0) : unitPerp X Y B ⬝ᵥ unitPerp X Y B = 1 := by
  have hp := perp_sq_pos hD hB hX hY
  have hs : Real.sqrt (perpProduct X Y B ⬝ᵥ perpProduct X Y B) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have he := Real.sq_sqrt hp.le
  simp only [unitPerp, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  nlinarith [he]
section Smoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y B : E → Vec} {p : E}
lemma contDiffAt_minor3 (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hB : ContDiffAt ℝ ∞ B p) (i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun q => minor3 (X q) (Y q) (B q) i j k) p := by
  have hx := contDiffAt_pi.mp hX
  have hy := contDiffAt_pi.mp hY
  have hb := contDiffAt_pi.mp hB
  exact ((hx i).mul (((hy j).mul (hb k)).sub ((hy k).mul (hb j)))).sub
    ((hx j).mul (((hy i).mul (hb k)).sub ((hy k).mul (hb i)))) |>.add
    ((hx k).mul (((hy i).mul (hb j)).sub ((hy j).mul (hb i))))
lemma contDiffAt_perpProduct (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hB : ContDiffAt ℝ ∞ B p) : ContDiffAt ℝ ∞ (fun q => perpProduct (X q) (Y q) (B q)) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (contDiffAt_minor3 hX hY hB 1 2 3).neg
  · exact contDiffAt_minor3 hX hY hB 0 2 3
  · exact (contDiffAt_minor3 hX hY hB 0 1 3).neg
  · exact contDiffAt_minor3 hX hY hB 0 1 2
lemma contDiffAt_unitPerp (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hB : ContDiffAt ℝ ∞ B p) (hD : gramDet (X p) (Y p) ≠ 0) (hb : B p ≠ 0)
    (hXB : X p ⬝ᵥ B p = 0) (hYB : Y p ⬝ᵥ B p = 0) :
    ContDiffAt ℝ ∞ (fun q => unitPerp (X q) (Y q) (B q)) p := by
  have hv := contDiffAt_perpProduct hX hY hB
  have hs : ContDiffAt ℝ ∞ (fun q => perpProduct (X q) (Y q) (B q) ⬝ᵥ
      perpProduct (X q) (Y q) (B q)) p :=
    ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hp := perp_sq_pos hD hb hXB hYB
  exact ((hs.sqrt (ne_of_gt hp)).inv (ne_of_gt (Real.sqrt_pos.2 hp))).smul hv
end Smoothness
end ClosedSurfaceR4.NormalFrame
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGrid
open Set
public abbrev Index := ℤ × ℤ
public abbrev Base := ℝ × ℝ
public def cell (h R : ℝ) (a : Index) : Set Base :=
  {x | |x.1 - h * a.1| < R * h ∧ |x.2 - h * a.2| < R * h}
public def color (q : ℕ) (a : Index) : (ZMod q) × (ZMod q) :=
  ((a.1 : ZMod q), (a.2 : ZMod q))
lemma same_color_difference (q : ℕ) {a b : ℤ}
    (he : (a : ZMod q) = (b : ZMod q)) : (q : ℤ) ∣ a - b := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [he]
lemma divided_ne_abs_ge {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (he : (q : ℤ) ∣ a - b) (hne : a ≠ b) : (q : ℝ) ≤ |(a : ℝ) - b| := by
  obtain ⟨k, hk⟩ := he
  have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; omega
  have hn : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hk0)
  have heq : (a : ℝ) - b = q * (k : ℝ) := by exact_mod_cast hk
  rw [heq, abs_mul, abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)]
  nlinarith [show (0 : ℝ) < q by exact_mod_cast hq]
theorem same_color_disjoint {q : ℕ} (hq : 0 < q) {h R : ℝ} (hh : 0 < h)
    (hR : 2 * R ≤ q) {a b : Index} (hne : a ≠ b)
    (he : color q a = color q b) : Disjoint (cell h R a) (cell h R b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hc1 : (a.1 : ZMod q) = (b.1 : ZMod q) := congrArg Prod.fst he
  have hc2 : (a.2 : ZMod q) = (b.2 : ZMod q) := congrArg Prod.snd he
  have hd (i j : ℤ) (hi : |x.1 - h * i| < R * h)
      (hj : |x.1 - h * j| < R * h) : |(i : ℝ) - j| < 2 * R := by
    have ht := abs_sub_le (x.1 - h * i) 0 (x.1 - h * j)
    have heq : (x.1 - h * i) - (x.1 - h * j) = -(h * ((i : ℝ) - j)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hh] at ht
    simp only [sub_zero, zero_sub, abs_neg] at ht
    nlinarith
  have hdx := hd a.1 b.1 hxa.1 hxb.1
  have hdy : |(a.2 : ℝ) - b.2| < 2 * R := by
    have ht := abs_sub_le (x.2 - h * a.2) 0 (x.2 - h * b.2)
    have heq : (x.2 - h * a.2) - (x.2 - h * b.2) = -(h * ((a.2 : ℝ) - b.2)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hh] at ht
    simp only [sub_zero, zero_sub, abs_neg] at ht
    nlinarith [hxa.2,hxb.2]
  by_cases ha : a.1 = b.1
  · have hb : a.2 ≠ b.2 := fun hb => hne (Prod.ext ha hb)
    have hy := divided_ne_abs_ge hq (same_color_difference q hc2) hb
    linarith
  · have hx := divided_ne_abs_ge hq (same_color_difference q hc1) ha
    linarith
public def quantize (h : ℝ) (x : Base) : Index :=
  (⌊x.1/h⌋,⌊x.2/h⌋)
lemma coordinate_floor_near {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |x - h * (⌊x/h⌋ : ℤ)| < h := by
  have hl := Int.floor_le (x/h)
  have hu := Int.lt_floor_add_one (x/h)
  have hlo : h * (⌊x/h⌋ : ℤ) ≤ x := by
    simpa [mul_comm] using (le_div_iff₀ hh).mp hl
  have hup : x < h * ((⌊x/h⌋ : ℤ) + 1) := by
    have ht := (div_lt_iff₀ hh).mp hu
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith
lemma quantize_covers {h : ℝ} (hh : 0 < h) (x : Base) :
    x ∈ cell h 1 (quantize h x) := by
  exact ⟨by simpa [quantize] using coordinate_floor_near hh x.1,
    by simpa [quantize] using coordinate_floor_near hh x.2⟩
public def box (N : ℕ) : Finset Index :=
  (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)
lemma floor_mem_interval {A h : ℝ} {N : ℕ} (hh : 0 < h)
    (hN : A/h + 1 ≤ N) {x : ℝ} (hx : |x| ≤ A) :
    ⌊x/h⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
  rw [Finset.mem_Icc]
  have hlo : -A ≤ x := (abs_le.mp hx).1
  have hup : x ≤ A := (abs_le.mp hx).2
  have hfl := Int.floor_le (x/h)
  have hfu := Int.lt_floor_add_one (x/h)
  have hdlo : -A/h ≤ x/h := div_le_div_of_nonneg_right hlo hh.le
  have hdup : x/h ≤ A/h := div_le_div_of_nonneg_right hup hh.le
  constructor
  · have hr : -(N : ℝ) ≤ (⌊x/h⌋ : ℤ) := by rw [neg_div] at hdlo; linarith
    exact_mod_cast hr
  · have hr : ((⌊x/h⌋ : ℤ) : ℝ) ≤ N := by linarith
    exact_mod_cast hr
lemma finite_box_covers {A h : ℝ} {N : ℕ} (hh : 0 < h) (hN : A/h + 1 ≤ N)
    {x : Base} (hx : |x.1| ≤ A ∧ |x.2| ≤ A) :
    ∃ a ∈ box N, x ∈ cell h 1 a := by
  refine ⟨quantize h x, ?_, quantize_covers hh x⟩
  exact Finset.mem_product.mpr ⟨floor_mem_interval hh hN hx.1,
    floor_mem_interval hh hN hx.2⟩
lemma box_card (N : ℕ) : (box N).card = (2 * N + 1)^2 := by
  have hi : (Finset.Icc (-(N : ℤ)) N).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [box, hi, pow_two]
lemma box_card_bound {A h : ℝ} {N : ℕ} (hA : 0 ≤ A) (hh : 0 < h) (hh1 : h ≤ 1)
    (hN : (N : ℝ) ≤ A/h + 2) :
    ((box N).card : ℝ) ≤ ((2*A+5)/h)^2 := by
  rw [box_card]
  push_cast
  have hb : 2*(N : ℝ)+1 ≤ (2*A+5)/h := by
    apply (le_div_iff₀ hh).mpr
    have ht : (N : ℝ)*h ≤ A+2*h := by
      have hz := mul_le_mul_of_nonneg_right hN hh.le
      rw [add_mul, div_mul_cancel₀ _ hh.ne'] at hz
      linarith
    nlinarith
  have hlo : 0 ≤ (2*(N : ℝ)+1) := by positivity
  have hhi : 0 ≤ (2*A+5)/h := div_nonneg (by linarith only [hA]) hh.le
  exact (sq_le_sq₀ hlo hhi).mpr hb
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGrid
open Set
public def gridBump : ContDiffBump (0 : Base) := ⟨1, 2, by norm_num, by norm_num⟩
public def center (a : Index) : Base := ((a.1 : ℝ),(a.2 : ℝ))
public def cutoff (h : ℝ) (a : Index) (x : Base) : ℝ :=
  gridBump (h⁻¹ • x - center a)
lemma cutoff_smooth (h : ℝ) (a : Index) : ContDiff ℝ ∞ (cutoff h a) := by
  have hs : ContDiff ℝ ∞ (fun x : Base => h⁻¹ • x) := contDiff_const_smul _
  exact gridBump.contDiff.comp (hs.sub contDiff_const)
lemma cutoff_nonneg (h : ℝ) (a : Index) (x : Base) : 0 ≤ cutoff h a x :=
  gridBump.nonneg
lemma cutoff_le_one (h : ℝ) (a : Index) (x : Base) : cutoff h a x ≤ 1 :=
  gridBump.le_one
lemma scaled_coordinate_lt {h R x : ℝ} {a : ℤ} (hh : 0 < h) :
    |h⁻¹ * x - a| < R ↔ |x - h * a| < R * h := by
  have he : h⁻¹ * x - a = (x-h*a)/h := by field_simp
  rw [he, abs_div, abs_of_pos hh, div_lt_iff₀ hh]
lemma cutoff_support {h : ℝ} (hh : 0 < h) (a : Index) :
    Function.support (cutoff h a) = cell h 2 a := by
  ext x
  change gridBump (h⁻¹ • x - center a) ≠ 0 ↔ _
  rw [← Function.mem_support, gridBump.support_eq]
  simp only [Metric.mem_ball, dist_zero_right, gridBump, Prod.norm_def]
  change (max |h⁻¹*x.1-a.1| |h⁻¹*x.2-a.2| < 2) ↔ _
  rw [max_lt_iff]
  exact and_congr (scaled_coordinate_lt hh) (scaled_coordinate_lt hh)
lemma cutoff_one_on_cell {h : ℝ} (hh : 0 < h) (a : Index) {x : Base}
    (hx : x ∈ cell h 1 a) : cutoff h a x = 1 := by
  apply gridBump.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right, gridBump]
  change ‖h⁻¹ • x - center a‖ ≤ 1
  rw [Prod.norm_def, max_le_iff]
  have hx1 := (scaled_coordinate_lt hh).mpr hx.1
  have hx2 := (scaled_coordinate_lt hh).mpr hx.2
  exact ⟨hx1.le,hx2.le⟩
lemma cutoff_tsupport_subset {h : ℝ} (hh : 0 < h) (a : Index) :
    tsupport (cutoff h a) ⊆ cell h 3 a := by
  have hclosed : IsClosed {x : Base | |x.1-h*a.1| ≤ 2*h ∧ |x.2-h*a.2| ≤ 2*h} :=
    (isClosed_le ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isClosed_le ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hs : Function.support (cutoff h a) ⊆
      {x : Base | |x.1-h*a.1| ≤ 2*h ∧ |x.2-h*a.2| ≤ 2*h} := by
    rw [cutoff_support hh]
    exact fun _ hx => ⟨hx.1.le,hx.2.le⟩
  have ht := closure_minimal hs hclosed
  intro x hx
  have hp := ht hx
  exact ⟨lt_of_le_of_lt hp.1 (by linarith),lt_of_le_of_lt hp.2 (by linarith)⟩
theorem cutoff_derivative_bounds : ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
    ∀ (h : ℝ), 0 < h → ∀ (a : Index) (j : ℕ) (x : Base),
      ‖iteratedFDeriv ℝ j (cutoff h a) x‖ ≤ C j / h^j := by
  have hbound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Base, ‖iteratedFDeriv ℝ j (gridBump : Base → ℝ) x‖ ≤ C := by
    have hc := (gridBump.contDiff (n := ⊤)).continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    obtain ⟨x₀,hx₀⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport
      ((gridBump.hasCompactSupport.iteratedFDeriv j).norm)
    exact ⟨_, norm_nonneg _, hx₀⟩
  choose C hC hbound using hbound
  refine ⟨C,hC,fun h hh a j x => ?_⟩
  let L : Base →L[ℝ] Base := h⁻¹ • ContinuousLinearMap.id ℝ Base
  let f : Base → ℝ := fun x => gridBump (x-center a)
  have hf : ContDiff ℝ ∞ f := gridBump.contDiff.comp (contDiff_id.sub contDiff_const)
  have he : cutoff h a = f ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hf x (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
  have hd : ‖iteratedFDeriv ℝ j f (L x)‖ ≤ C j := by
    simpa [f, iteratedFDeriv_comp_sub] using hbound j (L x-center a)
  have hL : ‖L‖ = h⁻¹ := by simp [L, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C j * h⁻¹ ^ j := by simp only [hL, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr
    _ = C j / h^j := by rw [inv_pow, div_eq_mul_inv]
theorem cutoff_same_color_disjoint {h : ℝ} (hh : 0 < h) {a b : Index} (hne : a ≠ b)
    (he : color 6 a = color 6 b) :
    Disjoint (tsupport (cutoff h a)) (tsupport (cutoff h b)) :=
  (same_color_disjoint (by norm_num : 0 < 6) hh (by norm_num : (2:ℝ)*3 ≤ 6) hne he).mono
    (cutoff_tsupport_subset hh a) (cutoff_tsupport_subset hh b)
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGrid
open Set
lemma norm_sub_center_lt {h R : ℝ} {a : Index} {x : Base}
    (hx : x ∈ cell h R a) : ‖x-h • center a‖ < R*h := by
  change max |x.1-h*a.1| |x.2-h*a.2| < R*h
  exact max_lt hx.1 hx.2
theorem compact_subpatch_grid {K U : Set Base} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < C ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ s : Finset Index,
        (s.card : ℝ) ≤ C/h^2 ∧
        (∀ x ∈ K, ∃ a ∈ s, x ∈ cell h 1 a) ∧
        (∀ a ∈ s, h • center a ∈ U ∧ tsupport (cutoff h a) ⊆ U) := by
  classical
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨A,hA,hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨min 1 (δ/5),(2*A+5)^2,lt_min zero_lt_one (by positivity),
    min_le_left _ _,by positivity,?_⟩
  intro h hh hsmall
  have hh1 : h ≤ 1 := hsmall.trans (min_le_left _ _)
  have hδh : 4*h ≤ δ := by
    have ht : h ≤ δ/5 := hsmall.trans (min_le_right _ _)
    linarith
  let N : ℕ := ⌈A/h+1⌉₊
  have hNlo : A/h+1 ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ A/h+2 := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ A/h+1 by positivity)
    dsimp [N]
    linarith
  let s := (box N).filter (fun a => ∃ x ∈ K, x ∈ cell h 1 a)
  refine ⟨s,?_,?_,?_⟩
  · calc
      (s.card : ℝ) ≤ ((box N).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ ((2*A+5)/h)^2 := box_card_bound hA.le hh hh1 hNhi
      _ = (2*A+5)^2/h^2 := div_pow _ _ _
  · intro x hx
    have hnorm := hbound x hx
    have hcoords : |x.1| ≤ A ∧ |x.2| ≤ A :=
      ⟨(le_max_left _ _).trans hnorm,(le_max_right _ _).trans hnorm⟩
    obtain ⟨a,ha,hxa⟩ := finite_box_covers hh hNlo hcoords
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,x,hx,hxa⟩,hxa⟩
  · intro a ha
    obtain ⟨_,x,hx,hxa⟩ := Finset.mem_filter.mp ha
    have hxc : ‖x-h • center a‖ < h := by
      simpa using norm_sub_center_lt hxa
    constructor
    · apply hthick
      apply Metric.mem_cthickening_of_dist_le _ x δ K hx
      rw [dist_eq_norm,norm_sub_rev]
      linarith
    · intro y hy
      have hyc : ‖y-h • center a‖ < 3*h := norm_sub_center_lt (cutoff_tsupport_subset hh a hy)
      have hxy : ‖y-x‖ ≤ ‖y-h • center a‖+‖x-h • center a‖ := by
        simpa [dist_eq_norm,norm_sub_rev] using dist_triangle y (h • center a) x
      apply hthick
      apply Metric.mem_cthickening_of_dist_le _ x δ K hx
      rw [dist_eq_norm]
      linarith
theorem compact_subpatch_polynomial_grid {K U : Set Base}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ z₀ C : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < C ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∃ s : Finset Index,
        (s.card : ℝ) ≤ C/z^12 ∧
        (∀ x ∈ K, ∃ a ∈ s, x ∈ cell (z^6) 1 a) ∧
        (∀ a ∈ s, z^6 • center a ∈ U ∧ tsupport (cutoff (z^6) a) ⊆ U) := by
  obtain ⟨h₀,C,hh₀,hh₀1,hC,hgrid⟩ := compact_subpatch_grid hK hU hKU
  refine ⟨h₀,C,hh₀,hh₀1,hC,fun z hz hzsmall => ?_⟩
  have hz1 : z ≤ 1 := hzsmall.trans hh₀1
  have hp : z^5 ≤ 1 := by simpa using pow_le_pow_left₀ hz.le hz1 5
  have hzpow : z^6 ≤ h₀ := by
    have hm := mul_le_mul_of_nonneg_left hp hz.le
    nlinarith [hm]
  obtain ⟨s,hcard,hcover,hsub⟩ := hgrid (z^6) (pow_pos hz _) hzpow
  refine ⟨s,?_,hcover,hsub⟩
  simpa only [← pow_mul] using hcard
end ClosedSurfaceR4.PhaseGrid
namespace ClosedSurfaceR4.PhaseGrid
open Set
open scoped Classical
public abbrev Label := (ZMod 6 × ZMod 6) × Fin 3
public def phaseLabel (a : Index × Fin 3) : Fin (Fintype.card Label) :=
  Fintype.equivFin Label (color 6 a.1, a.2)
lemma phase_label_count : Fintype.card Label = 108 := by norm_num [Label]
theorem distinct_labels_on_intersection {h : ℝ} (hh : 0 < h)
    {a b : Index × Fin 3} (hab : a ≠ b) {x : Base}
    (ha : x ∈ tsupport (cutoff h a.1)) (hb : x ∈ tsupport (cutoff h b.1)) :
    phaseLabel a ≠ phaseLabel b := by
  intro he
  have hp := (Fintype.equivFin Label).injective he
  have hc : color 6 a.1 = color 6 b.1 := congrArg Prod.fst hp
  have hi : a.2 = b.2 := congrArg (fun p : Label => p.2) hp
  by_cases hcelleq : a.1 = b.1
  · exact hab (Prod.ext hcelleq hi)
  · exact (Set.disjoint_left.mp (cutoff_same_color_disjoint hh hcelleq hc)) ha hb
theorem active_cutoff_count {h : ℝ} (hh : 0 < h) (s : Finset Index) (x : Base) :
    (s.filter (fun a => x ∈ tsupport (cutoff h a))).card ≤ 36 := by
  classical
  let t := s.filter (fun a => x ∈ tsupport (cutoff h a))
  have hinj : Set.InjOn (color 6) (t : Set Index) := by
    intro a ha b hb he
    by_contra hne
    exact (Set.disjoint_left.mp (cutoff_same_color_disjoint hh hne he))
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have heq := Finset.card_image_of_injOn hinj
  have hb := Finset.card_le_univ (t.image (color 6))
  rw [heq] at hb
  simpa using hb
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
open Set
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma WeightedBound.comp_coordinates {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V) {s C D : ℝ} {m : ℕ}
    {f : E → F} {g : F → G} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V) (hUV : MapsTo f U V)
    (hcoord : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ U, ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C)
    (hb : WeightedBound V s m D g) :
    WeightedBound U s m ((m.factorial : ℝ) * D * C ^ m) (g ∘ f) := by
  intro j hj x hx
  have hi (i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ C ^ i := by
    refine (hcoord i hi1 (hij.trans hj) x hx).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ hC hi1
  have ho (i : ℕ) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i g V (f x)‖ ≤ D / s ^ j := by
    refine (hb.deriv_le hs (hij.trans hj) (hUV hx)).trans ?_
    exact div_le_div_of_nonneg_left hD (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hij)
  have hn : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hh := norm_iteratedFDerivWithin_comp_le hg hf hn hV hU hUV hx ho hi
  calc
    _ ≤ s ^ j * ((j.factorial : ℝ) * (D / s ^ j) * C ^ j) :=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _ = (j.factorial : ℝ) * D * C ^ j := by field_simp
    _ ≤ (m.factorial : ℝ) * D * C ^ m := by gcongr
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteMean
open ClosedSurfaceR4.WeightedEstimates
open Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def InTrialBall (U : Set E) (reference : E → F) (r : ℝ) (f : E → F) : Prop :=
  ∀ x ∈ U, ‖f x - reference x‖ < r
public def trial (H : E → F) (T : ℝ → (E → F) → E → F) (η : ℝ) : ℕ → E → F
  | 0 => H
  | j + 1 => H - T η (trial H T η j)
public structure MeanBounds (U : Set E) (s : ℝ) (reference : E → F) (r : ℝ) (L : ℕ)
    (T : ℝ → (E → F) → E → F) (B K : ℕ → ℝ → ℝ) : Prop where
  B_pos : ∀ m C, 1 ≤ C → 1 ≤ B m C
  K_pos : ∀ m C, 1 ≤ C → 1 ≤ K m C
  smooth : ∀ η, 0 < η → η ≤ 1 → ∀ f, ContDiffOn ℝ ∞ f U →
    InTrialBall U reference r f → ContDiffOn ℝ ∞ (T η f) U
  value : ∀ η, 0 < η → η ≤ 1 → ∀ m C f, 1 ≤ C →
    ContDiffOn ℝ ∞ f U → InTrialBall U reference r f →
    WeightedBound U s (m + L) C f → WeightedBound U s m (η * B m C) (T η f)
  difference : ∀ η, 0 < η → η ≤ 1 → ∀ m C D f g, 1 ≤ C → 0 ≤ D →
    ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
    InTrialBall U reference r f → InTrialBall U reference r g →
    WeightedBound U s (m + L) C f → WeightedBound U s (m + L) C g →
    WeightedBound U s (m + L) D (f - g) →
    WeightedBound U s m (K m C * η * D) (T η f - T η g)
public def sizeBound (L : ℕ) (C : ℕ → ℝ) (B : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => C m
  | j + 1, m => C m + B m (sizeBound L C B j (m + L))
public def differenceBound (L : ℕ) (C : ℕ → ℝ) (B K : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => B m (C (m + L))
  | j + 1, m => K m (max (sizeBound L C B (j + 1) (m + L))
      (sizeBound L C B j (m + L))) * differenceBound L C B K j (m + L)
lemma sizeBound_ge_one {L : ℕ} {C : ℕ → ℝ} {B : ℕ → ℝ → ℝ}
    (hC : ∀ m, 1 ≤ C m) (hB : ∀ m t, 1 ≤ t → 1 ≤ B m t) (j m : ℕ) :
    1 ≤ sizeBound L C B j m := by
  induction j generalizing m with
  | zero => exact hC m
  | succ j ih =>
    dsimp only [sizeBound]
    have h := hB m _ (ih (m + L))
    linarith [hC m]
lemma differenceBound_nonneg {L : ℕ} {C : ℕ → ℝ} {B K : ℕ → ℝ → ℝ}
    (hC : ∀ m, 1 ≤ C m) (hB : ∀ m t, 1 ≤ t → 1 ≤ B m t)
    (hK : ∀ m t, 1 ≤ t → 1 ≤ K m t) (j m : ℕ) :
    0 ≤ differenceBound L C B K j m := by
  induction j generalizing m with
  | zero => exact le_trans zero_le_one (hB m _ (hC _))
  | succ j ih =>
    apply mul_nonneg _ (ih _)
    exact le_trans zero_le_one (hK m _
      ((sizeBound_ge_one hC hB (j + 1) (m + L)).trans (le_max_left _ _)))
lemma finite_upper (f : ℕ → ℝ) (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ n, f j ≤ D := by
  induction n with
  | zero =>
    refine ⟨max 1 (f 0), le_max_left _ _, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    exact le_max_right _ _
  | succ n ih =>
    obtain ⟨D, hD, hb⟩ := ih
    refine ⟨max D (f (n + 1)), hD.trans (le_max_left _ _), ?_⟩
    intro j hj
    by_cases hjn : j ≤ n
    · exact (hb j hjn).trans (le_max_left _ _)
    · have : j = n + 1 := by omega
      subst j
      exact le_max_right _ _
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma trial_difference (H : E → F) (T : ℝ → (E → F) → E → F) (η : ℝ) (j : ℕ) :
    trial H T η (j + 2) - trial H T η (j + 1) =
      -(T η (trial H T η (j + 1)) - T η (trial H T η j)) := by
  funext p
  simp only [trial, Pi.sub_apply, Pi.neg_apply]
  abel
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma trial_residual (H : E → F) (T : ℝ → (E → F) → E → F) (η : ℝ) (j : ℕ) :
    trial H T η j + T η (trial H T η j) - H =
      -(trial H T η (j + 1) - trial H T η j) := by
  funext p
  simp only [trial, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  abel
theorem finite_substitution {U : Set E} (hU : UniqueDiffOn ℝ U) {s : ℝ} (hs : 0 ≤ s)
    {reference H : E → F} {r0 r1 : ℝ} (hgap : r0 < r1) {L : ℕ}
    {T : ℝ → (E → F) → E → F} {B K : ℕ → ℝ → ℝ}
    (hT : MeanBounds U s reference r1 L T B K)
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiffOn ℝ ∞ H U)
    (hH0 : ∀ p ∈ U, ‖H p - reference p‖ ≤ r0)
    (hbH : ∀ m, WeightedBound U s m (C m) H) (n : ℕ) :
    ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ ∀ η, 0 < η → η ≤ η0 →
      ∀ j ≤ n, ContDiffOn ℝ ∞ (trial H T η j) U ∧
        InTrialBall U reference r1 (trial H T η j) ∧
        (∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j)) ∧
        (∀ m, WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
          (trial H T η j + T η (trial H T η j) - H)) := by
  obtain ⟨D, hD, hbD⟩ := finite_upper (fun j => B 0 (sizeBound L C B j L)) n
  let η0 := min 1 ((r1 - r0) / (2 * D))
  have hη0 : 0 < η0 := lt_min (by norm_num) (div_pos (sub_pos.mpr hgap) (by linarith))
  refine ⟨η0, hη0, min_le_left _ _, ?_⟩
  intro η hη hsmall
  have hη1 : η ≤ 1 := hsmall.trans (min_le_left _ _)
  have hηD : r0 + η * D < r1 := by
    have hh : η ≤ (r1 - r0) / (2 * D) := hsmall.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by linarith : 0 < 2 * D)).mp hh
    nlinarith
  have hstates : ∀ j ≤ n + 1,
      ContDiffOn ℝ ∞ (trial H T η j) U ∧ InTrialBall U reference r1 (trial H T η j) ∧
      ∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨hH, fun p hp => (hH0 p hp).trans_lt hgap, hbH⟩
    | succ j ih =>
      intro hj
      obtain ⟨hjS, hjBall, hjB⟩ := ih (by omega)
      have hTS := hT.smooth η hη hη1 _ hjS hjBall
      have hVal (m : ℕ) := hT.value η hη hη1 m (sizeBound L C B j (m + L))
        (trial H T η j) (sizeBound_ge_one hC hT.B_pos _ _) hjS hjBall (hjB (m + L))
      refine ⟨hH.sub hTS, ?_, ?_⟩
      · intro p hp
        calc
          ‖trial H T η (j + 1) p - reference p‖ =
              ‖(H p - reference p) - T η (trial H T η j) p‖ := by
            congr 1
            dsimp [trial]
            abel
          _ ≤ ‖H p - reference p‖ + ‖T η (trial H T η j) p‖ := norm_sub_le _ _
          _ ≤ r0 + η * D := by
            apply add_le_add (hH0 p hp)
            exact ((hVal 0).norm_le hp).trans (mul_le_mul_of_nonneg_left (by simpa using hbD j (by omega)) hη.le)
          _ < r1 := hηD
      · intro m
        have hh := (hbH m).sub hU hs hH hTS (hVal m)
        apply hh.mono_const
        dsimp only [sizeBound]
        have hp : 0 ≤ B m (sizeBound L C B j (m + L)) :=
          le_trans zero_le_one (hT.B_pos m _ (sizeBound_ge_one hC hT.B_pos j (m + L)))
        nlinarith
  have hdiff : ∀ j ≤ n, ∀ m,
      WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
        (trial H T η (j + 1) - trial H T η j) := by
    intro j
    induction j with
    | zero =>
      intro hj m
      have hBall : InTrialBall U reference r1 H := fun p hp => (hH0 p hp).trans_lt hgap
      have hTS := hT.smooth η hη hη1 H hH hBall
      have hh := (hT.value η hη hη1 m (C (m + L)) H (hC _) hH hBall (hbH _)).neg hU hTS
      have he : trial H T η (0 + 1) - trial H T η 0 = -(T η H) := by
        funext p; simp only [trial, Pi.sub_apply, Pi.neg_apply]; abel
      rw [he]
      have hh' : WeightedBound U s m (η * B m (C (m + L))) (-(T η H)) :=
        hh.congr (by intro p hp; rfl)
      convert hh' using 1
      try rfl
      dsimp only [differenceBound]
      simp only [Nat.zero_add, pow_one]
      ring
    | succ j ih =>
      intro hj m
      obtain ⟨hf, hfBall, hbf⟩ := hstates (j + 1) (by omega)
      obtain ⟨hg, hgBall, hbg⟩ := hstates j (by omega)
      let C' := max (sizeBound L C B (j + 1) (m + L)) (sizeBound L C B j (m + L))
      have hC' : 1 ≤ C' := (sizeBound_ge_one hC hT.B_pos _ _).trans (le_max_left _ _)
      have hD' : 0 ≤ differenceBound L C B K j (m + L) * η ^ (j + 1) :=
        mul_nonneg (differenceBound_nonneg hC hT.B_pos hT.K_pos _ _) (pow_nonneg hη.le _)
      have hh := hT.difference η hη hη1 m C' _ _ _ hC' hD' hf hg hfBall hgBall
        ((hbf (m + L)).mono_const (le_max_left _ _))
        ((hbg (m + L)).mono_const (le_max_right _ _)) (ih (by omega) (m + L))
      have hTF := hT.smooth η hη hη1 _ hf hfBall
      have hTG := hT.smooth η hη hη1 _ hg hgBall
      have hn := hh.neg hU (hTF.sub hTG)
      rw [show j + 1 + 1 = j + 2 by omega, trial_difference]
      have hn' : WeightedBound U s m
          (K m C' * η * (differenceBound L C B K j (m + L) * η ^ (j + 1)))
          (-(T η (trial H T η (j + 1)) - T η (trial H T η j))) :=
        hn.congr (fun _ _ => rfl)
      convert hn' using 1
      dsimp only [differenceBound, C']
      rw [pow_succ]
      ring
  intro j hj
  obtain ⟨hjS, hjBall, hjB⟩ := hstates j (by omega)
  refine ⟨hjS, hjBall, hjB, ?_⟩
  intro m
  rw [trial_residual]
  have hnext := (hstates (j + 1) (by omega)).1
  exact (hdiff j hj m).neg hU (hnext.sub hjS)
end ClosedSurfaceR4.FiniteMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
lemma component_sub (f g : Tensor) (i : Fin 3) :
    component (fun p => f p - g p) i = fun p => component f i p - component g i p := rfl
lemma reducedKx_sub {n : ℕ} (G V W : Field n) (a b c d : Scalar) :
    reducedKx G (fun p => V p - W p) (fun p => a p - c p) (fun p => b p - d p) =
      fun p => reducedKx G V a b p - reducedKx G W c d p := by
  funext p
  simp only [reducedKx, dotProduct_sub]
  ring
lemma reducedKy_sub {n : ℕ} (G V W : Field n) (a b c d : Scalar) :
    reducedKy G (fun p => V p - W p) (fun p => a p - c p) (fun p => b p - d p) =
      fun p => reducedKy G V a b p - reducedKy G W c d p := by
  funext p
  simp only [reducedKy, dotProduct_sub]
  ring
lemma connectionTerm_sub {n : ℕ} (G : Field n) (a b c d : Scalar) (p v w : Base) :
    connectionTerm G (fun q => a q - c q) (fun q => b q - d q) v w p =
      connectionTerm G a b v w p - connectionTerm G c d v w p := by
  unfold connectionTerm
  ring
lemma amplitudeCorrection_sub {n : ℕ} {G V W : Field n} {f g : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hW : ContDiffAt ℝ ∞ W p)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    amplitudeCorrection G (fun q => V q - W q) (fun q => f q - g q) p =
      amplitudeCorrection G V f p - amplitudeCorrection G W g p := by
  have hyf := contDiffAt_reducedKy hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  have hyg := contDiffAt_reducedKy hG hW (contDiffAt_pi.mp hg 1) (contDiffAt_pi.mp hg 2) hD hb
  simp only [amplitudeCorrection, component_sub]
  rw [reducedKx_sub, reducedKy_sub]
  unfold component
  rw [partial_sub (hyf.differentiableAt (by simp)) (hyg.differentiableAt (by simp)), connectionTerm_sub]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma initialAmplitude_sub {n : ℕ} (τ : ℝ) {G V W : Field n} {f g : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hW : ContDiffAt ℝ ∞ W p)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    initialAmplitude τ G (fun q => V q - W q) (fun q => f q - g q) p =
      initialAmplitude τ G V f p - initialAmplitude τ G W g p := by
  rw [initialAmplitude_expansion τ hG (hV.sub hW) (hf.sub hg) hD hb,
    initialAmplitude_expansion τ hG hV hf hD hb,
    initialAmplitude_expansion τ hG hW hg hD hb,
    amplitudeCorrection_sub hG hV hW hf hg hD hb]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma zeroParametrix_sub {n : ℕ} (τ : ℝ) {G : Field n} {f g : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    zeroParametrix τ G (fun q => f q - g q) p =
      zeroParametrix τ G f p - zeroParametrix τ G g p := by
  simpa only [zeroParametrix, sub_self] using
    initialAmplitude_sub τ hG (contDiffAt_const (c := (0 : Ambient n)))
      (contDiffAt_const (c := (0 : Ambient n))) hf hg hD hb
theorem modeApprox_sub {n : ℕ} (τ : ℝ) {G V W : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U)
    {f g : Tensor} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (q : ℕ) :
    EqOn (modeApprox τ G (fun p => V p - W p) (fun p => f p - g p) q)
      (fun p => modeApprox τ G V f q p - modeApprox τ G W g q p) U := by
  have atU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : Base → E} (ha : ContDiffOn ℝ ∞ a U) {p : Base} (hp : p ∈ U) :
      ContDiffAt ℝ ∞ a p := (ha p hp).contDiffAt (h.isOpen.mem_nhds hp)
  induction q with
  | zero =>
    intro p hp
    exact initialAmplitude_sub τ hG.contDiffAt (atU hV hp) (atU hW hp)
      (atU hf hp) (atU hg hp) (h.determinant p hp) (h.good p hp)
  | succ q ih =>
    have hZ := contDiffOn_modeApprox τ h hV hf q
    have hY := contDiffOn_modeApprox τ h hW hg q
    have he : EqOn
        (residual τ G (fun p => f p - g p)
          (modeApprox τ G (fun p => V p - W p) (fun p => f p - g p) q))
        (fun p => residual τ G f (modeApprox τ G V f q) p -
          residual τ G g (modeApprox τ G W g q) p) U := by
      intro p hp
      have hei : modeApprox τ G (fun p => V p - W p) (fun p => f p - g p) q =ᶠ[nhds p]
          (fun p => modeApprox τ G V f q p - modeApprox τ G W g q p) :=
        Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz => ih hz)
      unfold residual
      rw [conjugatedD_congr τ G hei,
        conjugatedD_sub τ G ((atU hZ hp).differentiableAt (by simp))
          ((atU hY hp).differentiableAt (by simp))]
      ext i
      simp only [Pi.sub_apply]
      ring
    intro p hp
    have hee := Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz => he hz)
    change modeApprox τ G _ _ q p - initialAmplitude τ G (fun _ => 0) _ p = _
    rw [ih hp, initialAmplitude_congr τ G (Filter.EventuallyEq.refl _ _) hee]
    have hs := zeroParametrix_sub τ hG.contDiffAt
      (contDiffAt_residual τ hG.contDiffAt (atU hZ hp) (atU hf hp))
      (contDiffAt_residual τ hG.contDiffAt (atU hY hp) (atU hg hp))
      (h.determinant p hp) (h.good p hp)
    change initialAmplitude τ G (fun _ => 0) _ p = _ at hs
    rw [hs]
    simp only [modeApprox]
    ext i
    simp only [Pi.sub_apply]
    ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
lemma gradientAmplitude_congr {n : ℕ} (τ : ℝ) {Z W : Field n} {p : Base}
    (he : Z =ᶠ[nhds p] W) (v : Base) : gradientAmplitude τ Z v p = gradientAmplitude τ W v p := by
  simp only [gradientAmplitude, coordDeriv, he.fderiv_eq, he.self_of_nhds]
lemma gradientAmplitude_sub {n : ℕ} (τ : ℝ) {Z W : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (hW : DifferentiableAt ℝ W p) (v : Base) :
    gradientAmplitude τ (fun p => Z p - W p) v p =
      gradientAmplitude τ Z v p - gradientAmplitude τ W v p := by
  rw [gradientAmplitude, partial_sub hZ hW]
  ext i
  simp only [gradientAmplitude, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma gradientAmplitude_free_sub {n : ℕ} (τ : ℝ) {G V W : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U) (q : ℕ) (v : Base) :
    EqOn (gradientAmplitude τ (modeApprox τ G (fun p => V p - W p) (fun _ => 0) q) v)
      (fun p => gradientAmplitude τ (modeApprox τ G V (fun _ => 0) q) v p -
        gradientAmplitude τ (modeApprox τ G W (fun _ => 0) q) v p) U := by
  have he := modeApprox_sub τ hG h hV hW (f := fun _ => 0) (g := fun _ => 0)
    contDiffOn_const contDiffOn_const q
  simp only [sub_self] at he
  have hZ := contDiffOn_modeApprox τ h hV (f := fun _ => 0) contDiffOn_const q
  have hY := contDiffOn_modeApprox τ h hW (f := fun _ => 0) contDiffOn_const q
  intro p hp
  have hee := Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz => he hz)
  rw [gradientAmplitude_congr τ hee,
    gradientAmplitude_sub τ (((hZ p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))
      (((hY p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))]
lemma leadingDerivative_sub {n : ℕ} (τ : ℝ) (V W : Field n) (v : Base) (p : Base) :
    leadingDerivative τ (fun p => V p - W p) v p =
      leadingDerivative τ V v p - leadingDerivative τ W v p := by
  simp only [leadingDerivative, smul_sub]
lemma contDiffOn_modeMeanError {n : ℕ} (τ : ℝ) {G V W : Field n} {U : Set Base}
    (h : ModeDomain G U) (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U)
    (q : ℕ) (v w : Base) : ContDiffOn ℝ ∞ (modeMeanError τ G V W q v w) U := by
  have hZ := contDiffOn_gradientAmplitude h.isOpen
    (contDiffOn_modeApprox τ h hV (f := fun _ => 0) contDiffOn_const q) τ v
  have hY := contDiffOn_gradientAmplitude h.isOpen
    (contDiffOn_modeApprox τ h hW (f := fun _ => 0) contDiffOn_const q) τ w
  exact (ClosedSurfaceR4.QuadraticMean.contDiffOn_zeroPair hZ hY).sub
    (ClosedSurfaceR4.QuadraticMean.contDiffOn_zeroPair
      (contDiffOn_leadingDerivative τ hV v) (contDiffOn_leadingDerivative τ hW w))
lemma modeMeanError_sub_left {n : ℕ} (τ : ℝ) {G V W Z : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U) (q : ℕ) (v w : Base) :
    EqOn (modeMeanError τ G (fun p => V p - W p) Z q v w)
      (fun p => modeMeanError τ G V Z q v w p - modeMeanError τ G W Z q v w p) U := by
  intro p hp
  unfold modeMeanError
  rw [gradientAmplitude_free_sub τ hG h hV hW q v hp, leadingDerivative_sub,
    ClosedSurfaceR4.QuadraticMean.zeroPair_sub_left,
    ClosedSurfaceR4.QuadraticMean.zeroPair_sub_left]
  ring
lemma modeMeanError_sub_right {n : ℕ} (τ : ℝ) {G V W Z : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U) (q : ℕ) (v w : Base) :
    EqOn (modeMeanError τ G Z (fun p => V p - W p) q v w)
      (fun p => modeMeanError τ G Z V q v w p - modeMeanError τ G Z W q v w p) U := by
  intro p hp
  unfold modeMeanError
  rw [gradientAmplitude_free_sub τ hG h hV hW q w hp, leadingDerivative_sub,
    ClosedSurfaceR4.QuadraticMean.zeroPair_sub_right,
    ClosedSurfaceR4.QuadraticMean.zeroPair_sub_right]
  ring
lemma modeMeanError_difference {n : ℕ} (τ : ℝ) {G V W : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U) (q : ℕ) (v w : Base) :
    EqOn (fun p => modeMeanError τ G V V q v w p - modeMeanError τ G W W q v w p)
      (fun p => modeMeanError τ G (fun p => V p - W p) V q v w p +
        modeMeanError τ G W (fun p => V p - W p) q v w p) U := by
  intro p hp
  dsimp only
  rw [modeMeanError_sub_left τ hG h hV hW q v w hp,
    modeMeanError_sub_right τ hG h hV hW q v w hp]
  ring
theorem weighted_modeMeanError_difference {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {G V W : Field n}
    (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C D : ℝ} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hV : FreeCoefficient G U V) (hW : FreeCoefficient G U W) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 2) K)
    (hbV : WeightedBound U s (m + q + 2) C V)
    (hbW : WeightedBound U s (m + q + 2) C W)
    (hbDiff : WeightedBound U s (m + q + 2) D (fun p => V p - W p))
    (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedBound U s m (2 * meanErrorConstant n m K q * (C * D / (s * τ)))
      (fun p => modeMeanError τ G V V q v w p - modeMeanError τ G W W q v w p) := by
  have h1 := weighted_modeMeanError hτ hG h hs hτs hs1 hK hD hC (hV.sub hW) hV q m
    hc hbDiff hbV v w hv hw
  have h2 := weighted_modeMeanError hτ hG h hs hτs hs1 hK hC hD hW (hV.sub hW) q m
    hc hbW hbDiff v w hv hw
  have hh := h1.add h.isOpen.uniqueDiffOn hs.le
    (contDiffOn_modeMeanError τ h (hV.smooth.sub hW.smooth) hV.smooth q v w)
    (contDiffOn_modeMeanError τ h hW.smooth (hV.smooth.sub hW.smooth) q v w) h2
  have he : meanErrorConstant n m K q * (D * C / (s * τ)) +
      meanErrorConstant n m K q * (C * D / (s * τ)) =
      2 * meanErrorConstant n m K q * (C * D / (s * τ)) := by ring
  rw [he] at hh
  exact hh.congr (modeMeanError_difference τ hG h hV.smooth hW.smooth q v w)
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
public abbrev RVec (n : ℕ) := Fin n → ℝ
public abbrev RField (n : ℕ) := Base → RVec n
public def complexifyCLM (n : ℕ) : RVec n →L[ℝ] Ambient n :=
  ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
public def complexify {n : ℕ} (X : RVec n) : Ambient n := complexifyCLM n X
@[simp] lemma complexify_apply {n : ℕ} (X : RVec n) (i : Fin n) : complexify X i = (X i : ℂ) := rfl
lemma complexify_dot {n : ℕ} (X Y : RVec n) :
    complexify X ⬝ᵥ complexify Y = (X ⬝ᵥ Y : ℝ) := by
  simp [dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
lemma complexify_gram (X Y : RVec 4) :
    gramDet (complexify X) (complexify Y) = (NormalFrame.gramDet X Y : ℝ) := by
  simp [gramDet, NormalFrame.gramDet, complexify_dot]
public def realNormalPart (X Y W : RVec 4) : RVec 4 :=
  W - (((Y ⬝ᵥ Y) * (X ⬝ᵥ W) - (X ⬝ᵥ Y) * (Y ⬝ᵥ W)) /
    NormalFrame.gramDet X Y) • X -
    (((X ⬝ᵥ X) * (Y ⬝ᵥ W) - (X ⬝ᵥ Y) * (X ⬝ᵥ W)) /
    NormalFrame.gramDet X Y) • Y
lemma complexify_normalPart (X Y W : RVec 4) :
    complexify (realNormalPart X Y W) = normalPart (complexify X) (complexify Y) (complexify W) := by
  ext i
  simp [realNormalPart, normalPart, tangentLift, liftX, liftY, complexify_dot, complexify_gram]
  ring
lemma realNormalPart_perp (X Y W : RVec 4) (hD : NormalFrame.gramDet X Y ≠ 0) :
    X ⬝ᵥ realNormalPart X Y W = 0 ∧ Y ⬝ᵥ realNormalPart X Y W = 0 := by
  have hd : gramDet (complexify X) (complexify Y) ≠ 0 := by
    rw [complexify_gram]; exact Complex.ofReal_ne_zero.mpr hD
  constructor
  · exact Complex.ofReal_injective (by
      rw [← complexify_dot, complexify_normalPart]; exact dot_normalPart_left _ _ _ hd)
  · exact Complex.ofReal_injective (by
      rw [← complexify_dot, complexify_normalPart]; exact dot_normalPart_right _ _ _ hd)
lemma coordDeriv_complexify {n : ℕ} {F : RField n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (v : Base) :
    coordDeriv v (fun q => complexify (F q)) p = complexify (coordDeriv v F p) := by
  exact congrArg (fun A : Base →L[ℝ] Ambient n => A v)
    (((complexifyCLM n).hasFDerivAt.comp p hF.hasFDerivAt).fderiv)
lemma contDiff_complexify {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p => complexify (F p)) := (complexifyCLM n).contDiff.comp hF
lemma contDiff_real_coordDeriv {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F) (v : Base) :
    ContDiff ℝ ∞ (coordDeriv v F) := by
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const
public def realSecond (F : RField 4) : RField 4 := fun p =>
  realNormalPart (coordDeriv dx F p) (coordDeriv dy F p) (coordDeriv dy (coordDeriv dy F) p)
lemma complexify_realSecond {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base) :
    complexify (realSecond F p) = goodSecond (fun p => complexify (F p)) p := by
  have hd (v : Base) : coordDeriv v (fun q => complexify (F q)) =
      fun q => complexify (coordDeriv v F q) := by
    funext q; exact coordDeriv_complexify (hF.differentiable (by simp) q) v
  unfold realSecond goodSecond secondForm
  rw [hd dx, hd dy, coordDeriv_complexify ((contDiff_real_coordDeriv hF dy).differentiable (by simp) p)]
  exact complexify_normalPart _ _ _
public structure RealModeDomain (F : RField 4) (U : Set Base) : Prop where
  isOpen : IsOpen U
  determinant : ∀ p ∈ U, NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0
  good : ∀ p ∈ U, realSecond F p ≠ 0
lemma RealModeDomain.complexDomain {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) :
    ModeDomain (fun p => complexify (F p)) U := by
  refine ⟨h.isOpen, (contDiff_complexify hF).contDiffOn, ?_, ?_⟩
  · intro p hp
    rw [coordDeriv_complexify (hF.differentiable (by simp) p),
      coordDeriv_complexify (hF.differentiable (by simp) p), complexify_gram]
    exact Complex.ofReal_ne_zero.mpr (h.determinant p hp)
  · intro p hp
    rw [← complexify_realSecond hF, complexify_dot]
    exact Complex.ofReal_ne_zero.mpr ((dotProduct_self_eq_zero).not.mpr (h.good p hp))
public def freeNormal (F : RField 4) : RField 4 := fun p =>
  NormalFrame.unitPerp (coordDeriv dx F p) (coordDeriv dy F p) (realSecond F p)
lemma freeNormal_perp (F : RField 4) (p : Base) :
    coordDeriv dx F p ⬝ᵥ freeNormal F p = 0 ∧
    coordDeriv dy F p ⬝ᵥ freeNormal F p = 0 ∧ realSecond F p ⬝ᵥ freeNormal F p = 0 :=
  NormalFrame.unitPerp_orthogonal _ _ _
lemma freeNormal_unit {F : RField 4} {U : Set Base} (h : RealModeDomain F U)
    {p : Base} (hp : p ∈ U) : freeNormal F p ⬝ᵥ freeNormal F p = 1 := by
  have hn := realNormalPart_perp (coordDeriv dx F p) (coordDeriv dy F p)
    (coordDeriv dy (coordDeriv dy F) p) (h.determinant p hp)
  exact NormalFrame.unitPerp_unit (h.determinant p hp) (h.good p hp) hn.1 hn.2
lemma contDiffOn_realSecond {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) : ContDiffOn ℝ ∞ (realSecond F) U := by
  have hb := (h.complexDomain hF).secondForm dy dy
  apply contDiffOn_pi.mpr
  intro i
  have hi := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hb i)
  convert hi using 1
  funext p
  exact congrArg Complex.re (congrFun (complexify_realSecond hF p) i)
lemma contDiffOn_freeNormal {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) : ContDiffOn ℝ ∞ (freeNormal F) U := by
  intro p hp
  have hn := realNormalPart_perp (coordDeriv dx F p) (coordDeriv dy F p)
    (coordDeriv dy (coordDeriv dy F) p) (h.determinant p hp)
  have hb := ((contDiffOn_realSecond hF h) p hp).contDiffAt (h.isOpen.mem_nhds hp)
  exact (NormalFrame.contDiffAt_unitPerp (contDiff_real_coordDeriv hF dx).contDiffAt
    (contDiff_real_coordDeriv hF dy).contDiffAt hb (h.determinant p hp) (h.good p hp)
    hn.1 hn.2).contDiffWithinAt
public def freeSeed (δ τ : ℝ) (b : Base → ℝ) (F : RField 4) : Field 4 := fun p =>
  ((Real.sqrt 2 * δ * τ * b p : ℝ) : ℂ) • complexify (freeNormal F p)
lemma freeSeed_isFree {F : RField 4} {U : Set Base} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F U) (δ τ : ℝ) {b : Base → ℝ} (hb : ContDiffOn ℝ ∞ b U) :
    FreeCoefficient (fun p => complexify (F p)) U (freeSeed δ τ b F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha := Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const (c := Real.sqrt 2 * δ * τ)).mul hb)
    have hn := (complexifyCLM 4).contDiff.comp_contDiffOn (contDiffOn_freeNormal hF h)
    exact ha.smul hn
  · intro p hp
    rw [coordDeriv_complexify (hF.differentiable (by simp) p)]
    simp only [freeSeed, dotProduct_smul, smul_eq_mul, complexify_dot, (freeNormal_perp F p).1,
      Complex.ofReal_zero, mul_zero]
  · intro p hp
    rw [coordDeriv_complexify (hF.differentiable (by simp) p)]
    simp only [freeSeed, dotProduct_smul, smul_eq_mul, complexify_dot, (freeNormal_perp F p).2.1,
      Complex.ofReal_zero, mul_zero]
  · intro p hp
    rw [← complexify_realSecond hF]
    simp only [freeSeed, dotProduct_smul, smul_eq_mul, complexify_dot, (freeNormal_perp F p).2.2,
      Complex.ofReal_zero, mul_zero]
lemma leadingDerivative_freeSeed {τ : ℝ} (hτ : τ ≠ 0) (δ : ℝ) (b : Base → ℝ)
    (F : RField 4) (v p : Base) :
    leadingDerivative τ (freeSeed δ τ b F) v p =
      ClosedSurfaceR4.QuadraticMean.leadingAmplitude δ (b p) v.1 (freeNormal F p) := by
  ext i
  have htc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  simp only [leadingDerivative, freeSeed, Pi.smul_apply, smul_eq_mul, complexify_apply,
    ClosedSurfaceR4.QuadraticMean.leadingAmplitude, Complex.ofReal_mul]
  field_simp
theorem freeSeed_zeroPair {F : RField 4} {U : Set Base} (h : RealModeDomain F U)
    {τ : ℝ} (hτ : τ ≠ 0) (δ : ℝ) (b : Base → ℝ) (v w : Base) {p : Base} (hp : p ∈ U) :
    ClosedSurfaceR4.QuadraticMean.zeroPair (leadingDerivative τ (freeSeed δ τ b F) v p)
      (leadingDerivative τ (freeSeed δ τ b F) w p) = δ ^ 2 * b p ^ 2 * v.1 * w.1 := by
  rw [leadingDerivative_freeSeed hτ, leadingDerivative_freeSeed hτ]
  exact ClosedSurfaceR4.QuadraticMean.leadingAmplitude_zeroPair _ _ _ _ _ (freeNormal_unit h hp)
theorem finiteMode_mean_identity {F : RField 4} {U : Set Base} (h : RealModeDomain F U)
    {τ : ℝ} (hτ : τ ≠ 0) (δ : ℝ) (b : Base → ℝ) (q : ℕ) (v w : Base)
    {p : Base} (hp : p ∈ U) :
    ClosedSurfaceR4.QuadraticMean.zeroPair
      (gradientAmplitude τ (modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ b F)
        (fun _ => 0) q) v p)
      (gradientAmplitude τ (modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ b F)
        (fun _ => 0) q) w p) = δ ^ 2 * b p ^ 2 * v.1 * w.1 +
      modeMeanError τ (fun p => complexify (F p)) (freeSeed δ τ b F) (freeSeed δ τ b F) q v w p := by
  unfold modeMeanError
  rw [freeSeed_zeroPair h hτ δ b v w hp]
  ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
lemma norm_complexify {n : ℕ} (X : RVec n) : ‖complexify X‖ = ‖X‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr
    intro i
    simpa only [complexify_apply, Complex.norm_real] using norm_le_pi_norm X i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify X))).mpr
    intro i
    simpa only [complexify_apply, Complex.norm_real] using norm_le_pi_norm (complexify X) i
public def complexifyLI (n : ℕ) : RVec n →ₗᵢ[ℝ] Ambient n where
  toLinearMap := (complexifyCLM n).toLinearMap
  norm_map' := norm_complexify
lemma weighted_linearIsometry {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E} (hU : UniqueDiffOn ℝ U) {f : E → X} (hf : ContDiffOn ℝ ∞ f U)
    {s C : ℝ} {m : ℕ} (hb : WeightedBound U s m C f) (A : X →ₗᵢ[ℝ] Y) :
    WeightedBound U s m C (A ∘ f) := by
  intro j hj p hp
  rw [A.norm_iteratedFDerivWithin_comp_left (hf p hp) hU hp
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
  exact hb j hj p hp
lemma weighted_freeSeed {F : RField 4} {U : Set Base} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F U) {δ τ s C D : ℝ} {m : ℕ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hs : 0 < s) (hC : 0 ≤ C) (hD : 0 ≤ D) {b : Base → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (hbb : WeightedBound U s m C b)
    (hbN : WeightedBound U s m D (freeNormal F)) :
    WeightedBound U s m ((Real.sqrt 2 * 2 ^ m * C * D) * (δ * τ)) (freeSeed δ τ b F) := by
  have hNc := (complexifyCLM 4).contDiff.comp_contDiffOn (contDiffOn_freeNormal hF h)
  have hbc := Complex.ofRealCLM.contDiff.comp_contDiffOn hb
  have hbNc := weighted_linearIsometry h.isOpen.uniqueDiffOn (contDiffOn_freeNormal hF h)
    hbN (complexifyLI 4)
  have hbbc := weighted_linearIsometry h.isOpen.uniqueDiffOn hb hbb Complex.ofRealLI
  have ha : WeightedBound U s m (2 ^ m * C * D)
      (fun p => (b p : ℂ) • complexify (freeNormal F p)) := by
    apply WeightedBound.pi h.isOpen.uniqueDiffOn hs (by positivity)
    · intro i; exact hbc.mul (contDiffOn_pi.mp hNc i)
    · intro i
      exact hbbc.mul h.isOpen.uniqueDiffOn hs.le hC hD hbc (contDiffOn_pi.mp hNc i)
        (hbNc.component h.isOpen.uniqueDiffOn hs.le hD hNc i)
  have hh := ha.complex_smul_pi h.isOpen.uniqueDiffOn hs (by positivity) (hbc.smul hNc)
    ((Real.sqrt 2 * δ * τ : ℝ) : ℂ)
  have he : ‖((Real.sqrt 2 * δ * τ : ℝ) : ℂ)‖ * (2 ^ m * C * D) =
      (Real.sqrt 2 * 2 ^ m * C * D) * (δ * τ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  rw [he] at hh
  apply hh.congr
  intro p hp
  ext i
  change ((Real.sqrt 2 * δ * τ * b p : ℝ) : ℂ) * complexify (freeNormal F p) i =
    ((Real.sqrt 2 * δ * τ : ℝ) : ℂ) * ((b p : ℂ) * complexify (freeNormal F p) i)
  push_cast
  ring
public def normalizedMeanError (δ τ : ℝ) (F : RField 4) (b : Base → ℝ) (q : ℕ) (v w : Base) : Base → ℝ :=
  fun p => (δ ^ 2)⁻¹ * modeMeanError τ (fun p => complexify (F p))
    (freeSeed δ τ b F) (freeSeed δ τ b F) q v w p
theorem weighted_normalizedMeanError {F : RField 4} {U : Set Base} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F U) {δ τ s K C D : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {b : Base → ℝ} (hb : ContDiffOn ℝ ∞ b U) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + q + 2) K)
    (hbb : WeightedBound U s (m + q + 2) C b)
    (hbN : WeightedBound U s (m + q + 2) D (freeNormal F))
    (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedBound U s m (meanErrorConstant 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) ^ 2 * (τ / s))
      (normalizedMeanError δ τ F b q v w) := by
  have hbV := weighted_freeSeed hF h hδ.le hτ.le hs hC hD hb hbb hbN
  have hV := freeSeed_isFree hF h δ τ hb
  have hh := weighted_modeMeanError hτ (contDiff_complexify hF) (h.complexDomain hF)
    hs hτs hs1 hK (by positivity) (by positivity) hV hV q m hc hbV hbV v w hv hw
  have hsm := contDiffOn_modeMeanError τ (h.complexDomain hF) hV.smooth hV.smooth q v w
  have hn := hh.const_smul h.isOpen.uniqueDiffOn hsm ((δ ^ 2)⁻¹)
  have he : |(δ ^ 2)⁻¹| * (meanErrorConstant 4 m K q *
      (((Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) * (δ * τ)) *
        ((Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) * (δ * τ)) / (s * τ))) =
      meanErrorConstant 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) ^ 2 * (τ / s) := by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [he] at hn
  exact hn
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
lemma freeSeed_sub (δ τ : ℝ) (b c : Base → ℝ) (F : RField 4) :
    freeSeed δ τ (fun p => b p - c p) F = fun p => freeSeed δ τ b F p - freeSeed δ τ c F p := by
  ext p i
  simp only [freeSeed, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring
theorem weighted_normalizedMeanError_difference {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) {δ τ s K C D B : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    {b c : Base → ℝ} (hb : ContDiffOn ℝ ∞ b U) (hcs : ContDiffOn ℝ ∞ c U) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + q + 2) K)
    (hbb : WeightedBound U s (m + q + 2) C b)
    (hbc : WeightedBound U s (m + q + 2) C c)
    (hbDiff : WeightedBound U s (m + q + 2) D (fun p => b p - c p))
    (hbN : WeightedBound U s (m + q + 2) B (freeNormal F))
    (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedBound U s m (2 * meanErrorConstant 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s))
      (fun p => normalizedMeanError δ τ F b q v w p - normalizedMeanError δ τ F c q v w p) := by
  have hbV := weighted_freeSeed hF h hδ.le hτ.le hs hC hB hb hbb hbN
  have hbW := weighted_freeSeed hF h hδ.le hτ.le hs hC hB hcs hbc hbN
  have hbD := weighted_freeSeed hF h hδ.le hτ.le hs hD hB (hb.sub hcs) hbDiff hbN
  rw [freeSeed_sub] at hbD
  have hV := freeSeed_isFree hF h δ τ hb
  have hW := freeSeed_isFree hF h δ τ hcs
  have hh := weighted_modeMeanError_difference hτ (contDiff_complexify hF) (h.complexDomain hF)
    hs hτs hs1 hK (by positivity) (by positivity) hV hW q m hc hbV hbW hbD v w hv hw
  have hsm := (contDiffOn_modeMeanError τ (h.complexDomain hF) hV.smooth hV.smooth q v w).sub
    (contDiffOn_modeMeanError τ (h.complexDomain hF) hW.smooth hW.smooth q v w)
  have hn := hh.const_smul h.isOpen.uniqueDiffOn hsm ((δ ^ 2)⁻¹)
  have he : |(δ ^ 2)⁻¹| * (2 * meanErrorConstant 4 m K q *
      (((Real.sqrt 2 * 2 ^ (m + q + 2) * C * B) * (δ * τ)) *
        ((Real.sqrt 2 * 2 ^ (m + q + 2) * D * B) * (δ * τ)) / (s * τ))) =
      2 * meanErrorConstant 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s) := by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [he] at hn
  apply hn.congr
  intro p hp
  dsimp only [normalizedMeanError, smul_eq_mul]
  ring
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WeightedBound.real_mul {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ}
    {f g : E → ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (2 ^ m * C * D) (fun x => f x * g x) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖) := by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n := j) (N := ∞) hf hg hU hx
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ ≤ 2 ^ j * C * D := weighted_binomial_bound hs hC hD j _ _
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun i hi => hbf i (hi.trans hj) x hx) (fun i hi => hbg i (hi.trans hj) x hx)
    _ ≤ _ := by gcongr; norm_num
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def positivePair : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1}
public def rootDifferenceCoefficient (p : Fin 2 → ℝ) : ℝ :=
  (Real.sqrt (p 0) + Real.sqrt (p 1))⁻¹
lemma positivePair_isOpen : IsOpen positivePair :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
lemma contDiffOn_rootDifferenceCoefficient :
    ContDiffOn ℝ ∞ rootDifferenceCoefficient positivePair := by
  have h0 : ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ => p 0) positivePair :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ => p 1) positivePair :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffOn
  have hs0 := h0.sqrt (fun p (hp : p ∈ positivePair) => ne_of_gt hp.1)
  have hs1 := h1.sqrt (fun p (hp : p ∈ positivePair) => ne_of_gt hp.2)
  exact (hs0.add hs1).inv (fun p hp => ne_of_gt
    (add_pos (Real.sqrt_pos.2 hp.1) (Real.sqrt_pos.2 hp.2)))
lemma sqrt_difference {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt u - Real.sqrt v = (u - v) * rootDifferenceCoefficient ![u, v] := by
  have hh : Real.sqrt u + Real.sqrt v ≠ 0 := ne_of_gt
    (add_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv))
  dsimp [rootDifferenceCoefficient]
  rw [← div_eq_mul_inv]
  apply (eq_div_iff hh).2
  nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
lemma compact_root_bound {U : Set E} (hU : UniqueDiffOn ℝ U)
    {r R : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (u : E → ℝ) (s C : ℝ), 0 < s → 1 ≤ C →
      ContDiffOn ℝ ∞ u U → MapsTo u U (Icc r R) → WeightedBound U s m C u →
      WeightedBound U s m ((m.factorial : ℝ) * D * C ^ m) (fun p => Real.sqrt (u p)) := by
  have hroot : ContDiffOn ℝ ∞ Real.sqrt (Ioi (0 : ℝ)) :=
    contDiffOn_id.sqrt (fun p hp => ne_of_gt hp)
  obtain ⟨D, hD, hbD⟩ := smooth_compact_weighted_bound hU isOpen_Ioi.uniqueDiffOn
    (isCompact_Icc : IsCompact (Icc r R)) (fun p hp => hr.trans_le hp.1) hroot m
  exact ⟨D, hD, hbD⟩
lemma compact_root_difference_bound {U : Set E} (hU : UniqueDiffOn ℝ U)
    {r R : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (u v : E → ℝ) (s C A : ℝ), 0 < s → 1 ≤ C → 0 ≤ A →
      ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
      MapsTo u U (Icc r R) → MapsTo v U (Icc r R) →
      WeightedBound U s m C u → WeightedBound U s m C v →
      WeightedBound U s m A (fun p => u p - v p) →
      WeightedBound U s m (2 ^ m * A * ((m.factorial : ℝ) * D * C ^ m))
        (fun p => Real.sqrt (u p) - Real.sqrt (v p)) := by
  let K : Set (Fin 2 → ℝ) := Icc (fun _ => r) (fun _ => R)
  have hKV : K ⊆ positivePair := by
    intro p hp
    exact ⟨hr.trans_le (hp.1 0), hr.trans_le (hp.1 1)⟩
  obtain ⟨D, hD, hbD⟩ := smooth_compact_weighted_bound hU positivePair_isOpen.uniqueDiffOn
    (isCompact_Icc : IsCompact K) hKV contDiffOn_rootDifferenceCoefficient m
  refine ⟨D, hD, ?_⟩
  intro u v s C A hs hC hA hu hv hru hrv hbu hbv hbuv
  let f : E → Fin 2 → ℝ := fun p => ![u p, v p]
  have hf : ContDiffOn ℝ ∞ f U := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> simpa [f] using (by assumption : ContDiffOn ℝ ∞ _ U)
  have hfk : MapsTo f U K := by
    intro p hp
    constructor <;> intro i <;> fin_cases i <;>
      simp only [f]
    · exact (hru hp).1
    · exact (hrv hp).1
    · exact (hru hp).2
    · exact (hrv hp).2
  have hbf : WeightedBound U s m C f := by
    apply WeightedBound.pi hU hs (le_trans zero_le_one hC)
    · intro i; exact contDiffOn_pi.mp hf i
    · intro i; fin_cases i
      · exact hbu
      · exact hbv
  have hbCoef := hbD f s C hs hC hf hfk hbf
  have hc : ContDiffOn ℝ ∞ (rootDifferenceCoefficient ∘ f) U :=
    contDiffOn_rootDifferenceCoefficient.comp hf (fun p hp => hKV (hfk hp))
  apply (hbuv.real_mul hU hs.le hA (by positivity) (hu.sub hv) hc hbCoef).congr
  intro p hp
  exact sqrt_difference (hr.trans_le (hru hp).1) (hr.trans_le (hrv hp).1)
end ClosedSurfaceR4.RootMean
namespace ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def phaseAmplitude (ψ u : E → ℝ) : E → ℝ := fun p => ψ p * Real.sqrt (u p)
lemma contDiffOn_phaseAmplitude {U : Set E} {ψ u : E → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ p ∈ U, 0 < u p) : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) U :=
  hψ.mul (hu.sqrt (fun p hp => ne_of_gt (hpos p hp)))
lemma compact_amplitude_bounds {U : Set E} (hU : UniqueDiffOn ℝ U)
    {r R C P : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (hP : 0 ≤ P) (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (s A : ℝ) (ψ u v : E → ℝ), 0 < s → 0 ≤ A →
      ContDiffOn ℝ ∞ ψ U → ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
      MapsTo u U (Icc r R) → MapsTo v U (Icc r R) →
      WeightedBound U s m P ψ → WeightedBound U s m C u → WeightedBound U s m C v →
      WeightedBound U s m A (fun p => u p - v p) →
      WeightedBound U s m K (phaseAmplitude ψ u) ∧
      WeightedBound U s m K (phaseAmplitude ψ v) ∧
      WeightedBound U s m (K * A) (fun p => phaseAmplitude ψ u p - phaseAmplitude ψ v p) := by
  obtain ⟨D0, hD0, hb0⟩ := compact_root_bound (R := R) hU hr m
  obtain ⟨D1, hD1, hb1⟩ := compact_root_difference_bound (R := R) hU hr m
  let B0 := (m.factorial : ℝ) * D0 * C ^ m
  let B1 := (m.factorial : ℝ) * D1 * C ^ m
  let K := max 1 (max (2 ^ m * P * B0) (2 ^ m * P * (2 ^ m * B1)))
  have hK0 : 2 ^ m * P * B0 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK1 : 2 ^ m * P * (2 ^ m * B1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro s A ψ u v hs hA hψ hu hv hru hrv hbψ hbu hbv hbuv
  have hpu : ∀ p ∈ U, u p ≠ 0 := fun p hp => ne_of_gt (hr.trans_le (hru hp).1)
  have hpv : ∀ p ∈ U, v p ≠ 0 := fun p hp => ne_of_gt (hr.trans_le (hrv hp).1)
  have hrootu := hb0 u s C hs hC hu hru hbu
  have hrootv := hb0 v s C hs hC hv hrv hbv
  have hrootd := hb1 u v s C A hs hC hA hu hv hru hrv hbu hbv hbuv
  have hba := hbψ.real_mul hU hs.le hP (by positivity) hψ (hu.sqrt hpu) hrootu
  have hbb := hbψ.real_mul hU hs.le hP (by positivity) hψ (hv.sqrt hpv) hrootv
  refine ⟨hba.mono_const hK0, hbb.mono_const hK0, ?_⟩
  have hbd := hbψ.real_mul hU hs.le hP (by positivity) hψ
    ((hu.sqrt hpu).sub (hv.sqrt hpv)) hrootd
  have hbound : 2 ^ m * P * (2 ^ m * A * B1) ≤ K * A := by
    calc
      _ = (2 ^ m * P * (2 ^ m * B1)) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK1 hA
  apply (hbd.mono_const hbound).congr
  intro p hp
  dsimp [phaseAmplitude]
  ring
end ClosedSurfaceR4.RootMean
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RootMean
open Set
theorem actual_mean_amplitude_difference {U : Set Base} (hU : IsOpen U)
    {r R C P : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (hP : 0 ≤ P) (q m : ℕ) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ (F : RField 4) (δ τ s K B A : ℝ) (ψ u v : Base → ℝ),
      ContDiff ℝ ∞ F → RealModeDomain F U → 0 < δ → 0 < τ → 0 < s → τ ≤ s → s ≤ 1 →
      0 ≤ K → 0 ≤ B → 0 ≤ A →
      ContDiffOn ℝ ∞ ψ U → ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
      MapsTo u U (Icc r R) → MapsTo v U (Icc r R) →
      ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + q + 2) K →
      WeightedBound U s (m + q + 2) B (freeNormal F) →
      WeightedBound U s (m + q + 2) P ψ →
      WeightedBound U s (m + q + 2) C u → WeightedBound U s (m + q + 2) C v →
      WeightedBound U s (m + q + 2) A (fun p => u p - v p) →
      ∀ (w z : Base), ‖w‖ ≤ 1 → ‖z‖ ≤ 1 →
      WeightedBound U s m (2 * meanErrorConstant 4 m K q *
        (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * A0 ^ 2 * A * (τ / s))
        (fun p => normalizedMeanError δ τ F (phaseAmplitude ψ u) q w z p -
          normalizedMeanError δ τ F (phaseAmplitude ψ v) q w z p) := by
  obtain ⟨A0, hA0, hb⟩ := compact_amplitude_bounds (R := R) hU.uniqueDiffOn hr hC hP (m + q + 2)
  refine ⟨A0, hA0, ?_⟩
  intro F δ τ s K B A ψ u v hF h hδ hτ hs hτs hs1 hK hB hA hψ hu hv hru hrv hc hbN hbψ hbu hbv hbuv w z hw hz
  obtain ⟨hba, hbb, hbd⟩ := hb s A ψ u v hs hA hψ hu hv hru hrv hbψ hbu hbv hbuv
  have hsa := contDiffOn_phaseAmplitude hψ hu (fun p hp => hr.trans_le (hru hp).1)
  have hsb := contDiffOn_phaseAmplitude hψ hv (fun p hp => hr.trans_le (hrv hp).1)
  have hh := weighted_normalizedMeanError_difference hF h hδ hτ hs hτs hs1 hK
    (le_trans zero_le_one hA0) (mul_nonneg (le_trans zero_le_one hA0) hA) hB hsa hsb q m
    hc hba hbb hbd hbN w z hw hz
  convert hh using 1
  ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.RootMean ClosedSurfaceR4.WeightedEstimates
open Set
public abbrev Tensor := Fin 3 → ℝ
public def firstDirection : Fin 3 → Base := ![dx, dx, dy]
public def secondDirection : Fin 3 → Base := ![dx, dy, dy]
lemma firstDirection_norm (i : Fin 3) : ‖firstDirection i‖ ≤ 1 := by
  fin_cases i <;> norm_num [firstDirection, dx, dy, Prod.norm_def]
lemma secondDirection_norm (i : Fin 3) : ‖secondDirection i‖ ≤ 1 := by
  fin_cases i <;> norm_num [secondDirection, dx, dy, Prod.norm_def]
public def evaluate (A : Tensor) (v w : Base) : ℝ :=
  A 0 * v.1 * w.1 + A 1 * (v.1 * w.2 + v.2 * w.1) + A 2 * v.2 * w.2
public def pullback (J : Base →L[ℝ] Base) : Tensor →L[ℝ] Tensor :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A i => evaluate A (J (firstDirection i)) (J (secondDirection i))
    map_add' := by intro A B; ext i; simp only [evaluate, Pi.add_apply]; ring
    map_smul' := by intro c A; ext i; simp only [evaluate, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
public def pullbackField (χ : Base → Base) (p : Base) : Tensor →L[ℝ] Tensor :=
  pullback (fderiv ℝ χ p)
public def meanTensor (δ τ : ℝ) (F : RField 4) (b : Base → ℝ) (q : ℕ) : Base → Tensor :=
  fun p i => normalizedMeanError δ τ F b q (firstDirection i) (secondDirection i) p
lemma contDiffOn_meanTensor {V : Set Base} {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F V) {b : Base → ℝ} (hb : ContDiffOn ℝ ∞ b V)
    (δ τ : ℝ) (q : ℕ) : ContDiffOn ℝ ∞ (meanTensor δ τ F b q) V := by
  apply contDiffOn_pi.mpr
  intro i
  have hv := freeSeed_isFree hF h δ τ hb
  exact (contDiffOn_modeMeanError τ (h.complexDomain hF) hv.smooth hv.smooth q
    (firstDirection i) (secondDirection i)).const_smul ((δ ^ 2)⁻¹)
lemma weighted_meanTensor {V : Set Base} {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F V) {b : Base → ℝ} (hb : ContDiffOn ℝ ∞ b V)
    {δ τ s K C B : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s)
    (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) V s (m + q + 2) K)
    (hbb : WeightedBound V s (m + q + 2) C b)
    (hbN : WeightedBound V s (m + q + 2) B (freeNormal F)) :
    WeightedBound V s m
      (meanErrorConstant 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * C * B) ^ 2 * (τ / s))
      (meanTensor δ τ F b q) := by
  have hm := contDiffOn_meanTensor hF h hb δ τ q
  have hM := meanErrorConstant_nonneg 4 m q hK
  apply WeightedBound.pi h.isOpen.uniqueDiffOn hs (by positivity)
    (fun i => contDiffOn_pi.mp hm i)
  intro i
  exact weighted_normalizedMeanError hF h hδ hτ hs hτs hs1 hK hC hB hb q m hc hbb hbN
    (firstDirection i) (secondDirection i) (firstDirection_norm i) (secondDirection_norm i)
lemma weighted_meanTensor_difference {V : Set Base} {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F V) {b c : Base → ℝ} (hb : ContDiffOn ℝ ∞ b V)
    (hcs : ContDiffOn ℝ ∞ c V) {δ τ s K C D B : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) V s (m + q + 2) K)
    (hbb : WeightedBound V s (m + q + 2) C b)
    (hbc : WeightedBound V s (m + q + 2) C c)
    (hbD : WeightedBound V s (m + q + 2) D (fun p => b p - c p))
    (hbN : WeightedBound V s (m + q + 2) B (freeNormal F)) :
    WeightedBound V s m (2 * meanErrorConstant 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s))
      (fun p => meanTensor δ τ F b q p - meanTensor δ τ F c q p) := by
  have hM := meanErrorConstant_nonneg 4 m q hK
  have hm := (contDiffOn_meanTensor hF h hb δ τ q).sub
    (contDiffOn_meanTensor hF h hcs δ τ q)
  apply WeightedBound.pi h.isOpen.uniqueDiffOn hs (by positivity)
    (fun i => contDiffOn_pi.mp hm i)
  intro i
  exact weighted_normalizedMeanError_difference hF h hδ hτ hs hτs hs1 hK hC hD hB hb hcs q m
    hc hbb hbc hbD hbN (firstDirection i) (secondDirection i)
    (firstDirection_norm i) (secondDirection_norm i)
public def coefficient (Q : Base → Tensor →L[ℝ] ℝ) (e : Base → Base) (A : Base → Tensor) : Base → ℝ :=
  fun p => Q p (A (e p))
public def meanTerm (δ s : ℝ) (F : RField 4) (ψ : Base → ℝ)
    (Q : Base → Tensor →L[ℝ] ℝ) (χ e : Base → Base) (q : ℕ)
    (η : ℝ) (A : Base → Tensor) : Base → Tensor :=
  fun p => pullbackField χ p
    (meanTensor δ (η * s) F (phaseAmplitude ψ (coefficient Q e A)) q (χ p))
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean
open Set
lemma contDiffOn_coefficient {U V : Set Base} {Q : Base → Tensor →L[ℝ] ℝ}
    {e : Base → Base} {A : Base → Tensor} (hQ : ContDiffOn ℝ ∞ Q V)
    (he : ContDiffOn ℝ ∞ e V) (heU : MapsTo e V U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (coefficient Q e A) V :=
  hQ.clm_apply (hA.comp he heU)
lemma weighted_coefficient {U V : Set Base} (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V)
    {Q : Base → Tensor →L[ℝ] ℝ} {e : Base → Base} {A : Base → Tensor}
    {s J P C : ℝ} {m : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hJ : 1 ≤ J) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hQ : ContDiffOn ℝ ∞ Q V) (he : ContDiffOn ℝ ∞ e V)
    (heU : MapsTo e V U) (hA : ContDiffOn ℝ ∞ A U)
    (heB : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ V, ‖iteratedFDerivWithin ℝ j e V p‖ ≤ J)
    (hQB : WeightedBound V s m P Q) (hAB : WeightedBound U s m C A) :
    WeightedBound V s m ((2 ^ m * P * (m.factorial : ℝ) * J ^ m) * C)
      (coefficient Q e A) := by
  have hAe := hAB.comp_coordinates hV hU hs hs1 hJ hC he hA heU heB
  have hh := hQB.clm_apply hV hs.le hP (by positivity) hQ (hA.comp he heU) hAe
  convert hh using 1 <;> try rfl
  ring
lemma weighted_coefficient_difference {U V : Set Base} (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V)
    {Q : Base → Tensor →L[ℝ] ℝ} {e : Base → Base} {A B : Base → Tensor}
    {s J P D : ℝ} {m : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hJ : 1 ≤ J) (hP : 0 ≤ P)
    (hD : 0 ≤ D) (hQ : ContDiffOn ℝ ∞ Q V) (he : ContDiffOn ℝ ∞ e V)
    (heU : MapsTo e V U) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (heB : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ V, ‖iteratedFDerivWithin ℝ j e V p‖ ≤ J)
    (hQB : WeightedBound V s m P Q) (hAB : WeightedBound U s m D (A - B)) :
    WeightedBound V s m ((2 ^ m * P * (m.factorial : ℝ) * J ^ m) * D)
      (fun p => coefficient Q e A p - coefficient Q e B p) := by
  apply (weighted_coefficient hU hV hs hs1 hJ hP hD hQ he heU (hA.sub hB) heB hQB hAB).congr
  intro p hp
  exact (map_sub (Q p) (A (e p)) (B (e p))).symm
lemma coefficient_trial_range {U V : Set Base} {Q : Base → Tensor →L[ℝ] ℝ}
    {e : Base → Base} {reference A : Base → Tensor} {r ρ R : ℝ}
    (heU : MapsTo e V U)
    (hmargin : ∀ p ∈ V, ρ + ‖Q p‖ * r ≤ coefficient Q e reference p ∧
      coefficient Q e reference p ≤ R - ‖Q p‖ * r)
    (hA : InTrialBall U reference r A) : MapsTo (coefficient Q e A) V (Icc ρ R) := by
  intro p hp
  have hnorm : ‖coefficient Q e A p - coefficient Q e reference p‖ ≤ ‖Q p‖ * r := by
    rw [coefficient, coefficient, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm (Q p) _).trans
      (mul_le_mul_of_nonneg_left (hA (e p) (heU hp)).le (norm_nonneg _))
  have hb := abs_le.mp (show |coefficient Q e A p - coefficient Q e reference p| ≤ ‖Q p‖ * r by
    simpa only [Real.norm_eq_abs] using hnorm)
  obtain ⟨hl, hu⟩ := hmargin p hp
  constructor <;> linarith
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteMean
open ClosedSurfaceR4.WeightedEstimates Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem MeanBounds.finset_sum {ι : Type*} {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} (hs : 0 ≤ s) {reference : E → F} {r : ℝ} {L : ℕ}
    (a : Finset ι) (T : ι → ℝ → (E → F) → E → F) (B K : ι → ℕ → ℝ → ℝ)
    (hT : ∀ i ∈ a, MeanBounds U s reference r L (T i) (B i) (K i)) :
    MeanBounds U s reference r L (fun η f x => ∑ i ∈ a, T i η f x)
      (fun m C => 1 + ∑ i ∈ a, B i m C) (fun m C => 1 + ∑ i ∈ a, K i m C) := by
  constructor
  · intro m C hC
    have hh : 0 ≤ ∑ i ∈ a, B i m C := Finset.sum_nonneg
      (fun i hi => le_trans zero_le_one ((hT i hi).B_pos m C hC))
    linarith
  · intro m C hC
    have hh : 0 ≤ ∑ i ∈ a, K i m C := Finset.sum_nonneg
      (fun i hi => le_trans zero_le_one ((hT i hi).K_pos m C hC))
    linarith
  · intro η hη hη1 f hf hball
    exact ContDiffOn.sum (fun i hi => (hT i hi).smooth η hη hη1 f hf hball)
  · intro η hη hη1 m C f hC hf hball hb
    have hh := WeightedBound.finset_sum hU hs a (fun i => η * B i m C)
      (fun i => T i η f) (fun i hi => (hT i hi).smooth η hη hη1 f hf hball)
      (fun i hi => (hT i hi).value η hη hη1 m C f hC hf hball hb)
    apply hh.mono_const
    rw [← Finset.mul_sum, mul_add, mul_one]
    linarith
  · intro η hη hη1 m C D f g hC hD hf hg hballf hballg hbf hbg hbd
    have hh := WeightedBound.finset_sum hU hs a (fun i => K i m C * η * D)
      (fun i => T i η f - T i η g)
      (fun i hi => ((hT i hi).smooth η hη hη1 f hf hballf).sub
        ((hT i hi).smooth η hη hη1 g hg hballg))
      (fun i hi => (hT i hi).difference η hη hη1 m C D f g hC hD hf hg hballf hballg hbf hbg hbd)
    have hbound : (∑ i ∈ a, K i m C * η * D) ≤ (1 + ∑ i ∈ a, K i m C) * η * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul, one_mul, add_mul]
      have hpos : 0 ≤ η * D := mul_nonneg hη.le hD
      linarith
    apply (hh.mono_const hbound).congr
    intro x hx
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
end ClosedSurfaceR4.FiniteMean
namespace ClosedSurfaceR4.WeightedEstimates
open Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma contDiff_of_tsupport_subset {U : Set E} (hU : IsOpen U) {f : E → F}
    (hfs : tsupport f ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hz : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hfs hh))
    exact contDiffAt_const.congr_of_eventuallyEq hz
lemma WeightedBound.extend_support {U : Set E} (hU : IsOpen U) {f : E → F}
    (hfs : tsupport f ⊆ U) {s C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hb : WeightedBound U s m C f) : WeightedBound univ s m C f := by
  intro j hj x hx
  rw [iteratedFDerivWithin_univ]
  by_cases hxU : x ∈ U
  · rw [← iteratedFDerivWithin_of_isOpen j hU hxU]
    exact hb j hj x hxU
  · have hz : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hxU (hfs hh))
    rw [(hz.iteratedFDeriv ℝ j).self_of_nhds]
    simpa using hC
end ClosedSurfaceR4.WeightedEstimates
namespace ClosedSurfaceR4.SmallModes
open Set ClosedSurfaceR4.QuadraticMean
lemma gradientAmplitude_vanishes {n : ℕ} (τ : ℝ) {Z : Field n} {U : Set Base}
    (hU : IsOpen U) (hZ : ∀ p ∈ U, Z p = 0) (v : Base) :
    ∀ p ∈ U, gradientAmplitude τ Z v p = 0 := by
  intro p hp
  have he : Z =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact hZ x hx
  unfold gradientAmplitude coordDeriv
  rw [he.fderiv_eq, he.self_of_nhds]
  simp
lemma modeMeanError_vanishes {n : ℕ} (τ : ℝ) (G : Field n) {V W : Field n}
    {U : Set Base} (hU : IsOpen U) (hV : ∀ p ∈ U, V p = 0) (hW : ∀ p ∈ U, W p = 0)
    (q : ℕ) (v w : Base) : ∀ p ∈ U, modeMeanError τ G V W q v w p = 0 := by
  have hMV := modeApprox_vanishes τ G V (fun _ => 0) hU hV (fun _ _ => rfl) q
  have hMW := modeApprox_vanishes τ G W (fun _ => 0) hU hW (fun _ _ => rfl) q
  have hDV := gradientAmplitude_vanishes τ hU hMV v
  have hDW := gradientAmplitude_vanishes τ hU hMW w
  intro p hp
  simp only [modeMeanError, hDV p hp, hDW p hp, leadingDerivative, hV p hp, hW p hp,
    smul_zero, zeroPair, sub_self]
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates Set
lemma meanTensor_tsupport (δ τ : ℝ) (F : RField 4) (ψ u : Base → ℝ) (q : ℕ) :
    tsupport (meanTensor δ τ F (phaseAmplitude ψ u) q) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro p hp
  by_contra hn
  let U := (tsupport ψ)ᶜ
  have hU : IsOpen U := (isClosed_tsupport ψ).isOpen_compl
  have hz : ∀ x ∈ U, freeSeed δ τ (phaseAmplitude ψ u) F x = 0 := by
    intro x hx
    have hh : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [freeSeed, phaseAmplitude, hh]
  have hm := modeMeanError_vanishes τ (fun x => complexify (F x)) hU hz hz q
  have hvalue : meanTensor δ τ F (phaseAmplitude ψ u) q p = 0 := by
    ext i
    simp only [meanTensor, normalizedMeanError, hm (firstDirection i) (secondDirection i) p hn, mul_zero,
      Pi.zero_apply]
  exact hp hvalue
lemma contDiff_meanTensor_of_support {V : Set Base} {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (h : RealModeDomain F V) {ψ u : Base → ℝ} (hψ : ContDiffOn ℝ ∞ ψ V)
    (hu : ContDiffOn ℝ ∞ u V) (hpos : ∀ p ∈ V, 0 < u p) (hsp : tsupport ψ ⊆ V)
    (δ τ : ℝ) (q : ℕ) : ContDiff ℝ ∞ (meanTensor δ τ F (phaseAmplitude ψ u) q) := by
  exact contDiff_of_tsupport_subset h.isOpen ((meanTensor_tsupport δ τ F ψ u q).trans hsp)
    (contDiffOn_meanTensor hF h (contDiffOn_phaseAmplitude hψ hu hpos) δ τ q)
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.WeightedEstimates
open Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WeightedBound.restrict_open {U : Set E} (hU : IsOpen U) {f : E → F}
    {s C : ℝ} {m : ℕ} (hb : WeightedBound univ s m C f) : WeightedBound U s m C f := by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx]
  simpa only [iteratedFDerivWithin_univ] using hb j hj x (mem_univ x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma tsupport_indicator_subset {U K : Set E} {f : E → F} (hK : IsClosed K)
    (hf : ∀ x ∈ U, x ∉ K → f x = 0) : tsupport (U.indicator f) ⊆ K := by
  classical
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  by_cases hxU : x ∈ U
  · exact hx (by rw [indicator_of_mem hxU, hf x hxU hn])
  · exact hx (indicator_of_notMem hxU _)
lemma contDiff_indicator_of_support {U K : Set E} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ U, x ∉ K → f x = 0) : ContDiff ℝ ∞ (U.indicator f) := by
  classical
  apply contDiff_of_tsupport_subset hU ((tsupport_indicator_subset hK hz).trans hKU)
  apply hf.congr
  intro x hx
  exact indicator_of_mem hx f
lemma WeightedBound.indicator_of_support {U K : Set E} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) {f : E → F} {s C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hb : WeightedBound U s m C f) (hz : ∀ x ∈ U, x ∉ K → f x = 0) :
    WeightedBound univ s m C (U.indicator f) := by
  classical
  apply WeightedBound.extend_support hU ((tsupport_indicator_subset hK hz).trans hKU) hC
  apply hb.congr
  intro x hx
  exact indicator_of_mem hx f
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGrid
open Set Function WeightedEstimates
open scoped Classical
lemma cutoff_weighted_bounds : ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧
    ∀ (h : ℝ), 0 < h → ∀ (a : Index) (m : ℕ),
      WeightedBound univ h m (C m) (cutoff h a) := by
  obtain ⟨c,hc,hbound⟩ := cutoff_derivative_bounds
  let C (m : ℕ) := 1 + ∑ j ∈ Finset.range (m+1), c j
  have hC (m : ℕ) : 1 ≤ C m := by
    have hs : 0 ≤ ∑ j ∈ Finset.range (m+1), c j := Finset.sum_nonneg (fun j _ => hc j)
    dsimp [C]; linarith
  refine ⟨C,hC,fun h hh a m j hj x _ => ?_⟩
  rw [iteratedFDerivWithin_univ]
  have hmul := mul_le_mul_of_nonneg_left (hbound h hh a j x) (pow_nonneg hh.le j)
  have hle : c j ≤ C m := by
    have hs := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (m+1)) => hc i)
      (show j ∈ Finset.range (m+1) by simp; omega)
    dsimp [C]; linarith
  apply le_trans _ hle
  convert hmul using 1
  field_simp
lemma weighted_sum_bounded_overlap {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    {m : ℕ} (s : Finset Index) (f : Index → Base → ℝ)
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a))
    (hsupp : ∀ a ∈ s, tsupport (f a) ⊆ tsupport (cutoff h a))
    (hb : ∀ a ∈ s, WeightedBound univ h m C (f a)) :
    WeightedBound univ h m (36*C) (fun x => ∑ a ∈ s, f a x) := by
  intro j hj x _
  rw [iteratedFDerivWithin_univ, iteratedFDeriv_sum (fun a ha =>
    (hf a ha).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))]
  let t := s.filter (fun a => x ∈ tsupport (cutoff h a))
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hz (a : Index) (ha : a ∈ s) (hat : a ∉ t) :
      iteratedFDeriv ℝ j (f a) x = 0 := by
    apply notMem_support.mp
    intro hmem
    have hx := hsupp a ha (support_iteratedFDeriv_subset j hmem)
    exact hat (Finset.mem_filter.mpr ⟨ha,hx⟩)
  have he : (∑ a ∈ t, iteratedFDeriv ℝ j (f a) x) =
      ∑ a ∈ s, iteratedFDeriv ℝ j (f a) x :=
    Finset.sum_subset ht (fun a ha hat => hz a ha hat)
  simp only [Finset.sum_apply]
  rw [← he]
  calc
    _ ≤ h^j * ∑ a ∈ t, ‖iteratedFDeriv ℝ j (f a) x‖ := by
      gcongr; exact norm_sum_le _ _
    _ = ∑ a ∈ t, h^j * ‖iteratedFDeriv ℝ j (f a) x‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _a ∈ t, C := Finset.sum_le_sum (fun a ha => by
      simpa only [iteratedFDerivWithin_univ] using hb a (ht ha) j hj x (mem_univ x))
    _ = (t.card : ℝ)*C := by simp
    _ ≤ 36*C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast active_cutoff_count hh s x
public def squareSum (s : Finset Index) (h : ℝ) (x : Base) : ℝ :=
  ∑ a ∈ s, (cutoff h a x)^2
public def normalizedCutoff (s : Finset Index) (h : ℝ) (a : Index) (x : Base) : ℝ :=
  cutoff h a x / Real.sqrt (squareSum s h x)
lemma squareSum_smooth (s : Finset Index) (h : ℝ) : ContDiff ℝ ∞ (squareSum s h) :=
  ContDiff.sum (fun a _ => (cutoff_smooth h a).pow 2)
lemma squareSum_nonneg (s : Finset Index) (h : ℝ) (x : Base) : 0 ≤ squareSum s h x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
lemma squareSum_ge_one {s : Finset Index} {h : ℝ} (hh : 0 < h) {x : Base}
    (hcover : ∃ a ∈ s, x ∈ cell h 1 a) : 1 ≤ squareSum s h x := by
  obtain ⟨a,ha,hax⟩ := hcover
  have hb := Finset.single_le_sum (fun b (_ : b ∈ s) => sq_nonneg (cutoff h b x)) ha
  simpa [squareSum,cutoff_one_on_cell hh a hax] using hb
lemma normalizedCutoff_tsupport (s : Finset Index) (h : ℝ) (a : Index) :
    tsupport (normalizedCutoff s h a) ⊆ tsupport (cutoff h a) := by
  apply closure_mono
  intro x hx
  exact fun hz => hx (by simp [normalizedCutoff,hz])
lemma normalizedCutoff_squares {s : Finset Index} {h : ℝ} {x : Base}
    (hp : 0 < squareSum s h x) : ∑ a ∈ s, (normalizedCutoff s h a x)^2 = 1 := by
  calc
    _ = squareSum s h x / (Real.sqrt (squareSum s h x))^2 := by
      simp only [normalizedCutoff,div_pow,Finset.sum_div,squareSum]
    _ = 1 := by rw [Real.sq_sqrt hp.le,div_self hp.ne']
lemma squareSum_weighted_bounds : ∃ D : ℕ → ℝ, (∀ m, 1 ≤ D m) ∧
    ∀ (h : ℝ), 0 < h → ∀ (s : Finset Index) (m : ℕ),
      WeightedBound univ h m (D m) (squareSum s h) := by
  obtain ⟨C,hC,hbound⟩ := cutoff_weighted_bounds
  let D (m : ℕ) := 1 + 36 * (2^m * C m * C m)
  have hD (m : ℕ) : 1 ≤ D m := by
    have hc0 : 0 ≤ C m := zero_le_one.trans (hC m)
    have hp : 0 ≤ 36 * (2^m * C m * C m) := by positivity
    dsimp [D]; linarith
  refine ⟨D,hD,fun h hh s m => ?_⟩
  have hc0 : 0 ≤ C m := zero_le_one.trans (hC m)
  have hb : WeightedBound univ h m (36 * (2^m * C m * C m))
      (fun x => ∑ a ∈ s, cutoff h a x * cutoff h a x) :=
    weighted_sum_bounded_overlap hh (by positivity) s _
      (fun a _ => (cutoff_smooth h a).mul (cutoff_smooth h a))
      (fun a _ => tsupport_mul_subset_left)
      (fun a _ => (hbound h hh a m).real_mul uniqueDiffOn_univ hh.le hc0 hc0
        (cutoff_smooth h a).contDiffOn (cutoff_smooth h a).contDiffOn (hbound h hh a m))
  exact (hb.mono_const (by dsimp [D]; linarith)).congr (fun x _ => by simp [squareSum,pow_two])
end ClosedSurfaceR4.PhaseGrid
namespace ClosedSurfaceR4.PhaseGrid
open Set Function WeightedEstimates
lemma inverse_sqrt_smooth : ContDiffOn ℝ ∞ (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioi 0) := by
  apply (contDiffOn_id.sqrt (fun r hr => ne_of_gt hr)).inv
  intro r hr
  exact (Real.sqrt_pos.2 hr).ne'
lemma normalizedCutoff_smooth {U : Set Base} {s : Finset Index} {h : ℝ}
    (hh : 0 < h) (hcover : ∀ x ∈ U, ∃ a ∈ s, x ∈ cell h 1 a) (a : Index) :
    ContDiffOn ℝ ∞ (normalizedCutoff s h a) U := by
  have hm : MapsTo (squareSum s h) U (Ioi 0) :=
    fun x hx => zero_lt_one.trans_le (squareSum_ge_one hh (hcover x hx))
  have hi := inverse_sqrt_smooth.comp (squareSum_smooth s h).contDiffOn hm
  change ContDiffOn ℝ ∞ (fun x => cutoff h a x / Real.sqrt (squareSum s h x)) U
  simpa only [div_eq_mul_inv,Function.comp_apply] using (cutoff_smooth h a).contDiffOn.mul hi
theorem normalizedCutoff_weighted_bounds : ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧
    ∀ (h : ℝ), 0 < h → ∀ (s : Finset Index) (U : Set Base), IsOpen U →
      (∀ x ∈ U, ∃ a ∈ s, x ∈ cell h 1 a) → ∀ (a : Index) (m : ℕ),
      WeightedBound U h m (C m) (normalizedCutoff s h a) := by
  obtain ⟨c,hc,hcb⟩ := cutoff_weighted_bounds
  obtain ⟨d,hd,hdb⟩ := squareSum_weighted_bounds
  have hcoeff (m : ℕ) : ∃ e : ℝ, 1 ≤ e ∧ ∀ j ≤ m, ∀ r ∈ Icc (1:ℝ) (d m),
      ‖iteratedFDerivWithin ℝ j (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioi 0) r‖ ≤ e :=
    compact_coefficient_bound isOpen_Ioi.uniqueDiffOn isCompact_Icc
      (fun r hr => zero_lt_one.trans_le hr.1) inverse_sqrt_smooth m
  choose e he heb using hcoeff
  let C (m : ℕ) := 1 + 2^m * c m * ((m.factorial : ℝ) * e m * (d m)^m)
  have hc0 (m : ℕ) : 0 ≤ c m := zero_le_one.trans (hc m)
  have hd0 (m : ℕ) : 0 ≤ d m := zero_le_one.trans (hd m)
  have he0 (m : ℕ) : 0 ≤ e m := zero_le_one.trans (he m)
  have hC (m : ℕ) : 1 ≤ C m := by
    have hcm := hc0 m
    have hdm := hd0 m
    have hem := he0 m
    have hnonneg : 0 ≤ 2^m * c m * ((m.factorial : ℝ) * e m * (d m)^m) := by positivity
    dsimp [C]; linarith
  refine ⟨C,hC,fun h hh s U hU hcover a m => ?_⟩
  have hb := (hdb h hh s m).restrict_open hU
  have hmap : MapsTo (squareSum s h) U (Icc 1 (d m)) := by
    intro x hx
    refine ⟨squareSum_ge_one hh (hcover x hx),?_⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb.norm_le hx)
  have hpos : MapsTo (squareSum s h) U (Ioi 0) := fun x hx =>
    zero_lt_one.trans_le (hmap hx).1
  have hs : ContDiffOn ℝ ∞ (squareSum s h) U := (squareSum_smooth s h).contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun x => (Real.sqrt (squareSum s h x))⁻¹) U :=
    inverse_sqrt_smooth.comp hs hpos
  have hbi := hb.comp hU.uniqueDiffOn isOpen_Ioi.uniqueDiffOn hh (hd m) (he0 m)
    hs inverse_sqrt_smooth hpos (fun j hj x hx => heb m j hj _ (hmap hx))
  have hcm := hc0 m
  have hdm := hd0 m
  have hem := he0 m
  have hp := ((hcb h hh a m).restrict_open hU).real_mul hU.uniqueDiffOn hh.le
    (hc0 m) (by positivity) (cutoff_smooth h a).contDiffOn hi hbi
  have hp' := hp.mono_const (show 2^m*c m*((m.factorial:ℝ)*e m*(d m)^m) ≤ C m by
    dsimp [C]; linarith)
  exact hp'.congr (fun x _ => by simp only [normalizedCutoff,div_eq_mul_inv])
theorem normalizedCutoff_polynomial_derivatives : ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧
    ∀ (z : ℝ), 0 < z → ∀ (s : Finset Index) (U : Set Base), IsOpen U →
      (∀ x ∈ U, ∃ a ∈ s, x ∈ cell (z^6) 1 a) → ∀ (a : Index) (j : ℕ) (x : Base),
      x ∈ U → ‖iteratedFDeriv ℝ j (normalizedCutoff s (z^6) a) x‖ ≤ C j / z^(6*j) := by
  obtain ⟨C,hC,hb⟩ := normalizedCutoff_weighted_bounds
  refine ⟨C,hC,fun z hz s U hU hcover a j x hx => ?_⟩
  have hp := (hb (z^6) (pow_pos hz _) s U hU hcover a j).deriv_le (pow_pos hz _) le_rfl hx
  simpa only [iteratedFDerivWithin_of_isOpen j hU hx,← pow_mul] using hp
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGrid
open Set
lemma isOpen_cell (h R : ℝ) (a : Index) : IsOpen (cell h R a) :=
  (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
public def coverRegion (s : Finset Index) (h : ℝ) : Set Base := ⋃ a ∈ s, cell h 1 a
lemma coverRegion_open (s : Finset Index) (h : ℝ) : IsOpen (coverRegion s h) :=
  isOpen_iUnion (fun a => isOpen_iUnion (fun _ => isOpen_cell h 1 a))
lemma coverRegion_covers (s : Finset Index) (h : ℝ) {x : Base}
    (hx : x ∈ coverRegion s h) : ∃ a ∈ s, x ∈ cell h 1 a := by
  simpa only [coverRegion,mem_iUnion,exists_prop] using hx
theorem compact_polynomial_square_partition {K U : Set Base}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ z₀ D : ℝ, ∃ C : ℕ → ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ (∀ j, 1 ≤ C j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∃ s : Finset Index,
        (s.card : ℝ) ≤ D/z^12 ∧ IsOpen (coverRegion s (z^6)) ∧
        K ⊆ coverRegion s (z^6) ∧ coverRegion s (z^6) ⊆ U ∧
        (∀ a ∈ s, z^6 • center a ∈ U ∧ tsupport (cutoff (z^6) a) ⊆ U) ∧
        (∀ a, ContDiffOn ℝ ∞ (normalizedCutoff s (z^6) a) (coverRegion s (z^6))) ∧
        (∀ a j x, x ∈ coverRegion s (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff s (z^6) a) x‖ ≤ C j / z^(6*j)) ∧
        (∀ x ∈ coverRegion s (z^6), ∑ a ∈ s, (normalizedCutoff s (z^6) a x)^2 = 1) ∧
        (∀ a ∈ s, tsupport (normalizedCutoff s (z^6) a) ⊆ U) := by
  obtain ⟨z₀,D,hz₀,hz₀1,hD,hgrid⟩ := compact_subpatch_polynomial_grid hK hU hKU
  obtain ⟨C,hC,hderiv⟩ := normalizedCutoff_polynomial_derivatives
  refine ⟨z₀,D,C,hz₀,hz₀1,hD,hC,fun z hz hzsmall => ?_⟩
  obtain ⟨s,hcard,hcover,hsub⟩ := hgrid z hz hzsmall
  have hopen := coverRegion_open s (z^6)
  have hinner : K ⊆ coverRegion s (z^6) := by
    intro x hx
    simpa only [coverRegion,mem_iUnion,exists_prop] using hcover x hx
  have houter : coverRegion s (z^6) ⊆ U := by
    intro x hx
    obtain ⟨a,ha,hax⟩ := coverRegion_covers s (z^6) hx
    apply (hsub a ha).2
    apply subset_closure
    change cutoff (z^6) a x ≠ 0
    rw [cutoff_one_on_cell (pow_pos hz _) a hax]
    norm_num
  refine ⟨s,hcard,hopen,hinner,houter,hsub,?_,?_,?_,?_⟩
  · exact fun a => normalizedCutoff_smooth (pow_pos hz _) (fun x hx => coverRegion_covers s (z^6) hx) a
  · exact fun a j x hx => hderiv z hz s _ hopen (fun x hx => coverRegion_covers s (z^6) hx) a j x hx
  · intro x hx
    apply normalizedCutoff_squares
    exact zero_lt_one.trans_le (squareSum_ge_one (pow_pos hz _) (coverRegion_covers s (z^6) hx))
  · exact fun a ha => (normalizedCutoff_tsupport s (z^6) a).trans (hsub a ha).2
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes Set Bundle Manifold
public def planeCoordinates : Plane ≃L[ℝ] Base :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ))
public def spaceCoordinates : Space ≃L[ℝ] RVec 4 := EuclideanSpace.equiv (Fin 4) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def coordinateDomain (p : M) : Set Base :=
  planeCoordinates.symm ⁻¹' (extChartAt planeModel p).target
public def coordinateCenter (p : M) : Base := planeCoordinates (extChartAt planeModel p p)
public def coordinateMap (F : M → Space) (p : M) : RField 4 :=
  spaceCoordinates ∘ F ∘ (extChartAt planeModel p).symm ∘ planeCoordinates.symm
lemma coordinateDomain_open (p : M) : IsOpen (coordinateDomain p) := by
  apply IsOpen.preimage planeCoordinates.symm.continuous
  simpa [extChartAt_target, planeModel] using (chartAt Plane p).open_target
lemma coordinateCenter_mem (p : M) : coordinateCenter p ∈ coordinateDomain p := by
  simp [coordinateCenter, coordinateDomain]
lemma coordinateMap_at_center (F : M → Space) (p : M) :
    coordinateMap F p (coordinateCenter p) = spaceCoordinates (F p) := by
  simp [coordinateMap, coordinateCenter]
lemma coordinateMap_smoothOn [IsManifold planeModel ∞ M] {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (p : M) :
    ContDiffOn ℝ ∞ (coordinateMap F p) (coordinateDomain p) := by
  apply ContMDiffOn.contDiffOn
  have hChart := contMDiffOn_extChartAt_symm (I := planeModel) (n := (∞ : ℕ∞ω)) p
  have h1 := hF.comp_contMDiffOn hChart
  have h2 := spaceCoordinates.contDiff.contMDiff.comp_contMDiffOn h1
  exact h2.comp planeCoordinates.symm.contDiff.contMDiff.contMDiffOn
    (fun x hx => hx)
lemma mfderiv_coordinateMap_center {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (p : M) :
    fderiv ℝ (coordinateMap F p) (coordinateCenter p) =
      spaceCoordinates.toContinuousLinearMap.comp
        ((mfderiv planeModel spaceModel F p).comp
          planeCoordinates.symm.toContinuousLinearMap) := by
  have hd := (hF p).mdifferentiableAt (by simp)
  have heq : mfderiv planeModel spaceModel F p =
      fderiv ℝ (F ∘ (extChartAt planeModel p).symm) (extChartAt planeModel p p) := by
    exact (if_pos hd).trans (by
      simp [writtenInExtChartAt, planeModel, spaceModel, chartAt_self_eq, fderivWithin_univ]
      rfl)
  have h0 : DifferentiableAt ℝ (F ∘ (extChartAt planeModel p).symm)
      (extChartAt planeModel p p) := by
    simpa [writtenInExtChartAt, planeModel, spaceModel, chartAt_self_eq,
      differentiableWithinAt_univ] using
      hd.differentiableWithinAt_writtenInExtChartAt
  have h1 : HasFDerivAt (spaceCoordinates ∘ F ∘ (extChartAt planeModel p).symm)
      (spaceCoordinates.toContinuousLinearMap.comp
        (fderiv ℝ (F ∘ (extChartAt planeModel p).symm) (extChartAt planeModel p p)))
      (planeCoordinates.symm (coordinateCenter p)) := by
    simpa [coordinateCenter] using spaceCoordinates.hasFDerivAt.comp
      (extChartAt planeModel p p) h0.hasFDerivAt
  have hc := h1.comp (coordinateCenter p) planeCoordinates.symm.hasFDerivAt
  rw [heq]
  have hc' := hc.fderiv
  simp only [coordinateMap, Function.comp_assoc, ContinuousLinearMap.comp_assoc] at hc' ⊢
  exact hc'
lemma coordinateMap_immersion_center {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (p : M)
    (hImm : Function.Injective (mfderiv planeModel spaceModel F p)) :
    Function.Injective (fderiv ℝ (coordinateMap F p) (coordinateCenter p)) := by
  rw [mfderiv_coordinateMap_center hF p]
  exact spaceCoordinates.injective.comp (hImm.comp planeCoordinates.symm.injective)
lemma spaceCoordinates_dot (v w : Space) :
    spaceCoordinates v ⬝ᵥ spaceCoordinates w = inner ℝ v w := by
  simp [spaceCoordinates, dotProduct, PiLp.inner_apply, mul_comm]
lemma coordinateMetric_at_center {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (p : M) (v w : Base) :
    (fderiv ℝ (coordinateMap F p) (coordinateCenter p) v) ⬝ᵥ
      (fderiv ℝ (coordinateMap F p) (coordinateCenter p) w) =
      inner ℝ (mfderiv planeModel spaceModel F p (planeCoordinates.symm v))
        (mfderiv planeModel spaceModel F p (planeCoordinates.symm w)) := by
  rw [mfderiv_coordinateMap_center hF p]
  exact spaceCoordinates_dot _ _
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes Set Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def coordinateInverse (p : M) : Base → M :=
  (extChartAt planeModel p).symm ∘ planeCoordinates.symm
lemma coordinateInverse_smoothOn (p : M) :
    ContMDiffOn 𝓘(ℝ, Base) planeModel ∞ (coordinateInverse p) (coordinateDomain p) := by
  exact (contMDiffOn_extChartAt_symm (I := planeModel) (n := (∞ : ℕ∞ω)) p).comp
    planeCoordinates.symm.contDiff.contMDiff.contMDiffOn (fun x hx => hx)
omit [IsManifold planeModel ∞ M] in
lemma coordinateInverse_center (p : M) : coordinateInverse p (coordinateCenter p) = p := by
  simp [coordinateInverse, coordinateCenter]
public def metricPullback (g : SmoothMetric M) (φ : Base → M) (x v w : Base) : ℝ :=
  g.inner (φ x) (mfderiv 𝓘(ℝ, Base) planeModel φ x v)
    (mfderiv 𝓘(ℝ, Base) planeModel φ x w)
lemma metricPullback_continuousOn (g : SmoothMetric M) {φ : Base → M} {O : Set Base}
    (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, Base) planeModel ∞ φ O) (v w : Base) :
    ContinuousOn (fun x => metricPullback g φ x v w) O := by
  let : RiemannianBundle (fun p : M => TangentSpace planeModel p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Plane (fun p : M => TangentSpace planeModel p) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  have htm := hφ.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
  have hs (v : Base) : Continuous (fun x : Base =>
      (⟨x,v⟩ : TangentBundle 𝓘(ℝ, Base) Base)) := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Base)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv (v : Base) : ContinuousOn (fun x : Base =>
      (⟨φ x,mfderiv 𝓘(ℝ, Base) planeModel φ x v⟩ : TangentBundle planeModel M)) O := by
    have hh := htm.comp (hs v).continuousOn (fun x hx => hx)
    apply hh.congr
    intro x hx
    simp only [Function.comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hO.mem_nhds hx)]
  exact (hv v).inner_bundle (hv w)
lemma metricPullback_pos (g : SmoothMetric M) {φ : Base → M} {x : Base}
    (hi : Function.Injective (mfderiv 𝓘(ℝ, Base) planeModel φ x)) {v : Base} (hv : v ≠ 0) :
    0 < metricPullback g φ x v v := by
  apply g.pos
  intro hz
  apply hv
  apply hi
  exact hz.trans (map_zero _).symm
lemma mfderiv_coordinateInverse_center (p : M) :
    mfderiv 𝓘(ℝ, Base) planeModel (coordinateInverse p) (coordinateCenter p) =
      planeCoordinates.symm.toContinuousLinearMap := by
  have hcenter : planeCoordinates.symm (coordinateCenter p) = extChartAt planeModel p p := by
    simp [coordinateCenter]
  have hchart : MDifferentiableAt 𝓘(ℝ, Plane) planeModel
      (extChartAt planeModel p).symm (planeCoordinates.symm (coordinateCenter p)) := by
    rw [hcenter]
    simpa [planeModel, mdifferentiableWithinAt_univ] using
      (contMDiffWithinAt_extChartAt_symm_range_self (I := planeModel)
        (n := (∞ : ℕ∞ω)) p).mdifferentiableWithinAt (by simp)
  rw [coordinateInverse, mfderiv_comp _ hchart
    ((planeCoordinates.symm.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt]
  rw [hcenter]
  have hid : mfderiv 𝓘(ℝ, Plane) planeModel (extChartAt planeModel p).symm
      (extChartAt planeModel p p) = ContinuousLinearMap.id ℝ Plane := by
    simpa [planeModel] using! mfderivWithin_range_extChartAt_symm (I := planeModel) (x := p)
  rw [hid]
  ext v
  change mfderiv 𝓘(ℝ, Base) 𝓘(ℝ, Plane) planeCoordinates.symm (coordinateCenter p) v =
    planeCoordinates.symm v
  rw [mfderiv_eq_fderiv, planeCoordinates.symm.fderiv]
  rfl
public def coordinateMetric (g : SmoothMetric M) (p : M) (x : Base) : PhaseMean.Tensor :=
  fun i => metricPullback g (coordinateInverse p) x
    (PhaseMean.firstDirection i) (PhaseMean.secondDirection i)
lemma coordinateMetric_continuousAt_center (g : SmoothMetric M) (p : M) :
    ContinuousAt (coordinateMetric g p) (coordinateCenter p) := by
  apply continuousAt_pi.mpr
  intro i
  exact (metricPullback_continuousOn g (coordinateDomain_open p)
    (coordinateInverse_smoothOn p) _ _).continuousAt
      ((coordinateDomain_open p).mem_nhds (coordinateCenter_mem p))
lemma coordinateMetric_evaluate (g : SmoothMetric M) (p : M) (x v w : Base) :
    PhaseMean.evaluate (coordinateMetric g p x) v w =
      metricPullback g (coordinateInverse p) x v w := by
  let D : Base →L[ℝ] TangentSpace planeModel (coordinateInverse p x) :=
    mfderiv 𝓘(ℝ, Base) planeModel (coordinateInverse p) x
  change PhaseMean.evaluate (fun i => g.inner (coordinateInverse p x)
      (D (PhaseMean.firstDirection i)) (D (PhaseMean.secondDirection i))) v w =
    g.inner (coordinateInverse p x) (D v) (D w)
  have he (v : Base) : v = v.1 • dx + v.2 • dy := by
    ext <;> simp [dx,dy]
  conv_rhs => rw [he v, he w]
  simp only [PhaseMean.evaluate,
    PhaseMean.firstDirection, PhaseMean.secondDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead, Function.comp_apply,
    map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [g.symm _
    (D dy) (D dx)]
  dsimp
  ring
lemma tensor_positive_iff (H : PhaseMean.Tensor) :
    (∀ v : Base, v ≠ 0 → 0 < PhaseMean.evaluate H v v) ↔
      0 < H 0 ∧ 0 < H 0 * H 2 - (H 1)^2 := by
  constructor
  · intro h
    have h₀ : 0 < H 0 := by
      simpa [PhaseMean.evaluate] using h (1, 0) (by simp)
    have hv : (-H 1, H 0) ≠ (0 : Base) := by
      intro he
      have he' := congrArg Prod.snd he
      exact h₀.ne' he'
    have hh := h (-H 1, H 0) hv
    have he : PhaseMean.evaluate H (-H 1, H 0) (-H 1, H 0) = H 0 * (H 0 * H 2 - (H 1)^2) := by
      simp only [PhaseMean.evaluate]
      ring
    rw [he] at hh
    exact ⟨h₀, (mul_pos_iff_of_pos_left h₀).mp hh⟩
  · rintro ⟨h₀, hd⟩ v hv
    have he : H 0 * PhaseMean.evaluate H v v =
        (H 0 * v.1 + H 1 * v.2)^2 + (H 0 * H 2 - (H 1)^2) * v.2^2 := by
      simp only [PhaseMean.evaluate]
      ring
    apply (mul_pos_iff_of_pos_left h₀).mp
    rw [he]
    by_cases hv₂ : v.2 = 0
    · have hv₁ : v.1 ≠ 0 := by
        intro hz
        apply hv
        exact Prod.ext hz hv₂
      simp only [hv₂, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_pos_of_ne_zero (mul_ne_zero h₀.ne' hv₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos hd (sq_pos_of_ne_zero hv₂))
lemma coordinateMetric_positive_center (g : SmoothMetric M) (p : M) :
    0 < coordinateMetric g p (coordinateCenter p) 0 ∧
    0 < coordinateMetric g p (coordinateCenter p) 0 *
      coordinateMetric g p (coordinateCenter p) 2 -
      (coordinateMetric g p (coordinateCenter p) 1)^2 := by
  apply (tensor_positive_iff _).mp
  intro v hv
  rw [coordinateMetric_evaluate]
  apply metricPullback_pos g _ hv
  rw [mfderiv_coordinateInverse_center]
  exact planeCoordinates.symm.injective
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
public abbrev TwoJet (n : ℕ) := Fin 5 → Ambient n
public def twoJet {n : ℕ} (G : Field n) (p : Base) : TwoJet n :=
  ![coordDeriv dx G p, coordDeriv dy G p, coordDeriv dx (coordDeriv dx G) p,
    coordDeriv dx (coordDeriv dy G) p, coordDeriv dy (coordDeriv dy G) p]
namespace LowJet
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma contDiffAt_dot {F G : E → Ambient n} {p : E}
    (hF : ContDiffAt ℝ ∞ F p) (hG : ContDiffAt ℝ ∞ G p) :
    ContDiffAt ℝ ∞ (fun q => F q ⬝ᵥ G q) p := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hF i).mul (contDiffAt_pi.mp hG i)
lemma contDiffAt_cdiv {a b : E → ℂ} {p : E}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hne : b p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => a q / b q) p := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.fun_inv hne)
lemma contDiffAt_gramDet {X Y : E → Ambient n} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p) :
    ContDiffAt ℝ ∞ (fun q => gramDet (X q) (Y q)) p :=
  ((contDiffAt_dot hX hX).mul (contDiffAt_dot hY hY)).sub ((contDiffAt_dot hX hY).pow 2)
lemma contDiffAt_liftX {X Y : E → Ambient n} {ux uy : E → ℂ} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => liftX (X q) (Y q) (ux q) (uy q)) p :=
  contDiffAt_cdiv (((contDiffAt_dot hY hY).mul hx).sub ((contDiffAt_dot hX hY).mul hy))
    (contDiffAt_gramDet hX hY) hD
lemma contDiffAt_liftY {X Y : E → Ambient n} {ux uy : E → ℂ} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => liftY (X q) (Y q) (ux q) (uy q)) p :=
  contDiffAt_cdiv (((contDiffAt_dot hX hX).mul hy).sub ((contDiffAt_dot hX hY).mul hx))
    (contDiffAt_gramDet hX hY) hD
lemma contDiffAt_tangentLift {X Y : E → Ambient n} {ux uy : E → ℂ} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hx : ContDiffAt ℝ ∞ ux p) (hy : ContDiffAt ℝ ∞ uy p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => tangentLift (X q) (Y q) (ux q) (uy q)) p :=
  ((contDiffAt_liftX hX hY hx hy hD).smul hX).add ((contDiffAt_liftY hX hY hx hy hD).smul hY)
lemma contDiffAt_normalPart {X Y W : E → Ambient n} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p) (hW : ContDiffAt ℝ ∞ W p)
    (hD : gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => normalPart (X q) (Y q) (W q)) p :=
  hW.sub (contDiffAt_tangentLift hX hY (contDiffAt_dot hX hW) (contDiffAt_dot hY hW) hD)
public structure Domain (V : Set (TwoJet n)) : Prop where
  isOpen : IsOpen V
  determinant : ∀ J ∈ V, gramDet (J 0) (J 1) ≠ 0
  good : ∀ J ∈ V,
    normalPart (J 0) (J 1) (J 4) ⬝ᵥ normalPart (J 0) (J 1) (J 4) ≠ 0
public def scalarCoefficients (J : TwoJet n) : Fin 8 → ℂ :=
  let X := J 0
  let Y := J 1
  let b := normalPart X Y (J 4)
  ![liftX X Y (X ⬝ᵥ J 2) (Y ⬝ᵥ J 2), liftY X Y (X ⬝ᵥ J 2) (Y ⬝ᵥ J 2),
    liftX X Y (X ⬝ᵥ J 3) (Y ⬝ᵥ J 3), liftY X Y (X ⬝ᵥ J 3) (Y ⬝ᵥ J 3),
    liftX X Y (X ⬝ᵥ J 4) (Y ⬝ᵥ J 4), liftY X Y (X ⬝ᵥ J 4) (Y ⬝ᵥ J 4),
    (normalPart X Y (J 2) ⬝ᵥ b) / (b ⬝ᵥ b),
    (normalPart X Y (J 3) ⬝ᵥ b) / (b ⬝ᵥ b)]
public def vectorCoefficients (J : TwoJet n) : Fin 5 → Ambient n :=
  let X := J 0
  let Y := J 1
  let b := normalPart X Y (J 4)
  ![normalPart X Y (J 2), normalPart X Y (J 3), tangentLift X Y 1 0,
    tangentLift X Y 0 1, (b ⬝ᵥ b)⁻¹ • b]
public abbrev CoeffIndex (n : ℕ) := Fin 8 ⊕ (Fin 5 × Fin n)
public def coefficients (J : TwoJet n) : CoeffIndex n → ℂ
  | Sum.inl i => scalarCoefficients J i
  | Sum.inr (i, a) => vectorCoefficients J i a
lemma contDiffAt_scalarCoefficients {J : TwoJet n}
    (hD : gramDet (J 0) (J 1) ≠ 0)
    (hb : normalPart (J 0) (J 1) (J 4) ⬝ᵥ normalPart (J 0) (J 1) (J 4) ≠ 0) :
    ContDiffAt ℝ ∞ scalarCoefficients J := by
  have h (i : Fin 5) : ContDiffAt ℝ ∞ (fun A : TwoJet n => A i) J := contDiffAt_apply ℝ (Ambient n) i J
  have hX (i : Fin 5) := contDiffAt_liftX (h 0) (h 1)
    (contDiffAt_dot (h 0) (h i)) (contDiffAt_dot (h 1) (h i)) hD
  have hY (i : Fin 5) := contDiffAt_liftY (h 0) (h 1)
    (contDiffAt_dot (h 0) (h i)) (contDiffAt_dot (h 1) (h i)) hD
  have hn (i : Fin 5) := contDiffAt_normalPart (h 0) (h 1) (h i) hD
  have hr (i : Fin 5) := contDiffAt_cdiv (contDiffAt_dot (hn i) (hn 4))
    (contDiffAt_dot (hn 4) (hn 4)) hb
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hX 2
  · exact hY 2
  · exact hX 3
  · exact hY 3
  · exact hX 4
  · exact hY 4
  · exact hr 2
  · exact hr 3
lemma contDiffAt_vectorCoefficients {J : TwoJet n}
    (hD : gramDet (J 0) (J 1) ≠ 0)
    (hb : normalPart (J 0) (J 1) (J 4) ⬝ᵥ normalPart (J 0) (J 1) (J 4) ≠ 0) :
    ContDiffAt ℝ ∞ vectorCoefficients J := by
  have h (i : Fin 5) : ContDiffAt ℝ ∞ (fun A : TwoJet n => A i) J := contDiffAt_apply ℝ (Ambient n) i J
  have hn (i : Fin 5) := contDiffAt_normalPart (h 0) (h 1) (h i) hD
  have ht (a b : ℂ) := contDiffAt_tangentLift (h 0) (h 1)
    (ux := fun _ => a) (uy := fun _ => b) contDiffAt_const contDiffAt_const hD
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hn 2
  · exact hn 3
  · exact ht 1 0
  · exact ht 0 1
  · exact ((contDiffAt_dot (hn 4) (hn 4)).fun_inv hb).smul (hn 4)
lemma Domain.smoothCoefficients {V : Set (TwoJet n)} (h : Domain V) :
    ContDiffOn ℝ ∞ coefficients V := by
  intro J hJ
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | inl i => exact contDiffAt_pi.mp (contDiffAt_scalarCoefficients (h.determinant J hJ) (h.good J hJ)) i
  | inr i =>
    exact contDiffAt_pi.mp
      (contDiffAt_pi.mp (contDiffAt_vectorCoefficients (h.determinant J hJ) (h.good J hJ)) i.1) i.2
end LowJet
lemma contDiffOn_twoJet {n : ℕ} {G : Field n} {U : Set Base} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) : ContDiffOn ℝ ∞ (twoJet G) U := by
  intro p hp
  have h := (hG p hp).contDiffAt (hU.mem_nhds hp)
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_coordDeriv h dx
  · exact contDiffAt_coordDeriv h dy
  · exact contDiffAt_coordDeriv (contDiffAt_coordDeriv h dx) dx
  · exact contDiffAt_coordDeriv (contDiffAt_coordDeriv h dy) dx
  · exact contDiffAt_coordDeriv (contDiffAt_coordDeriv h dy) dy
lemma modeDomain_of_twoJet {n : ℕ} {G : Field n} {U : Set Base} {V : Set (TwoJet n)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hV : LowJet.Domain V)
    (hGV : MapsTo (twoJet G) U V) : ModeDomain G U :=
  by
  refine ⟨hU, hG, ?_, ?_⟩
  · intro p hp
    exact hV.determinant (twoJet G p) (hGV hp)
  · intro p hp
    exact hV.good (twoJet G p) (hGV hp)
theorem compact_reconstructionCoefficientBound {n : ℕ} {U : Set Base}
    (hU : IsOpen U) {Ω K : Set (TwoJet n)} (hΩ : LowJet.Domain Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (G : Field n) (s C : ℝ), 0 < s → 1 ≤ C →
      ContDiffOn ℝ ∞ G U → MapsTo (twoJet G) U K →
      WeightedBound U s m C (twoJet G) →
      ReconstructionCoefficientBound G U s m ((m.factorial : ℝ) * D * C ^ m) := by
  obtain ⟨D, hD, hbD⟩ := smooth_compact_weighted_bound hU.uniqueDiffOn hΩ.isOpen.uniqueDiffOn
    hK hKΩ hΩ.smoothCoefficients m
  refine ⟨D, hD, ?_⟩
  intro G s C hs hC hG hGK hb
  have ht := contDiffOn_twoJet hU hG
  have hGΩ : MapsTo (twoJet G) U Ω := fun p hp => hKΩ (hGK hp)
  have hc := hbD (twoJet G) s C hs hC ht hGK hb
  have hsm : ContDiffOn ℝ ∞ (LowJet.coefficients ∘ twoJet G) U :=
    hΩ.smoothCoefficients.comp ht hGΩ
  have hn : 0 ≤ (m.factorial : ℝ) * D * C ^ m :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hD))
      (pow_nonneg (zero_le_one.trans hC) _)
  have hscalar (i : Fin 8) := hc.component hU.uniqueDiffOn hs.le hn hsm (Sum.inl i)
  have hvector (i : Fin 5) : WeightedBound U s m ((m.factorial : ℝ) * D * C ^ m)
      (fun p => LowJet.vectorCoefficients (twoJet G p) i) := by
    apply WeightedBound.pi hU.uniqueDiffOn hs hn
    · intro a
      exact contDiffOn_pi.mp hsm (Sum.inr (i, a))
    · intro a
      exact hc.component hU.uniqueDiffOn hs.le hn hsm (Sum.inr (i, a))
  exact ⟨⟨⟨hscalar 0, hscalar 1, hscalar 2, hscalar 3, hscalar 4, hscalar 5,
    hscalar 6, hscalar 7⟩, hvector 0, hvector 1⟩, hvector 2, hvector 3, hvector 4⟩
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
public abbrev RealTwoJet := Fin 5 → RVec 4
public def realTwoJet (F : RField 4) (p : Base) : RealTwoJet :=
  ![coordDeriv dx F p, coordDeriv dy F p, coordDeriv dx (coordDeriv dx F) p,
    coordDeriv dx (coordDeriv dy F) p, coordDeriv dy (coordDeriv dy F) p]
public def normalFromJet (J : RealTwoJet) : RVec 4 :=
  NormalFrame.unitPerp (J 0) (J 1) (realNormalPart (J 0) (J 1) (J 4))
public structure RealJetDomain (Ω : Set RealTwoJet) : Prop where
  isOpen : IsOpen Ω
  determinant : ∀ J ∈ Ω, NormalFrame.gramDet (J 0) (J 1) ≠ 0
  good : ∀ J ∈ Ω, realNormalPart (J 0) (J 1) (J 4) ≠ 0
lemma contDiffAt_realNormalPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y W : E → RVec 4} {p : E} (hX : ContDiffAt ℝ ∞ X p)
    (hY : ContDiffAt ℝ ∞ Y p) (hW : ContDiffAt ℝ ∞ W p)
    (hD : NormalFrame.gramDet (X p) (Y p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => realNormalPart (X q) (Y q) (W q)) p := by
  have hx := (complexifyCLM 4).contDiff.contDiffAt.comp p hX
  have hy := (complexifyCLM 4).contDiff.contDiffAt.comp p hY
  have hw := (complexifyCLM 4).contDiff.contDiffAt.comp p hW
  have hd : gramDet (complexify (X p)) (complexify (Y p)) ≠ 0 := by
    rw [complexify_gram]; exact Complex.ofReal_ne_zero.mpr hD
  have hh := LowJet.contDiffAt_normalPart hx hy hw hd
  apply contDiffAt_pi.mpr
  intro i
  have hi := Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.mp hh i)
  convert hi using 1
  funext q
  exact congrArg Complex.re (congrFun (complexify_normalPart (X q) (Y q) (W q)) i)
lemma RealJetDomain.smoothNormal {Ω : Set RealTwoJet} (hΩ : RealJetDomain Ω) :
    ContDiffOn ℝ ∞ normalFromJet Ω := by
  intro J hJ
  have hslot (i : Fin 5) : ContDiffAt ℝ ∞ (fun K : RealTwoJet => K i) J :=
    (ContinuousLinearMap.proj i : RealTwoJet →L[ℝ] RVec 4).contDiff.contDiffAt
  have hb := contDiffAt_realNormalPart (hslot 0) (hslot 1) (hslot 4) (hΩ.determinant J hJ)
  have hn := realNormalPart_perp (J 0) (J 1) (J 4) (hΩ.determinant J hJ)
  exact (NormalFrame.contDiffAt_unitPerp (hslot 0) (hslot 1) hb
    (hΩ.determinant J hJ) (hΩ.good J hJ) hn.1 hn.2).contDiffWithinAt
lemma contDiff_realTwoJet {F : RField 4} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (realTwoJet F) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_real_coordDeriv hF dx
  · exact contDiff_real_coordDeriv hF dy
  · exact contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dx) dx
  · exact contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dx
  · exact contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy
theorem compact_freeNormal_bound {U : Set Base} (hU : IsOpen U) {Ω K : Set RealTwoJet}
    (hΩ : RealJetDomain Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : RField 4) (s C : ℝ), 0 < s → 1 ≤ C →
      ContDiff ℝ ∞ F → MapsTo (realTwoJet F) U K → WeightedBound U s m C (realTwoJet F) →
      WeightedBound U s m ((m.factorial : ℝ) * D * C ^ m) (freeNormal F) := by
  obtain ⟨D, hD, hbD⟩ := smooth_compact_weighted_bound hU.uniqueDiffOn hΩ.isOpen.uniqueDiffOn
    hK hKΩ hΩ.smoothNormal m
  refine ⟨D, hD, ?_⟩
  intro F s C hs hC hF hFK hb
  exact hbD (realTwoJet F) s C hs hC (contDiff_realTwoJet hF).contDiffOn hFK hb
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes
open Set Polynomial
public def secondQuadratic {n : ℕ} (B : Fin 3 → RVec n) (v : Base) : RVec n :=
  v.1 ^ 2 • B 0 + (2 * v.1 * v.2) • B 1 + v.2 ^ 2 • B 2
public def Good {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base) : Prop :=
  ξ ≠ 0 ∧ secondQuadratic B (-ξ.2, ξ.1) ≠ 0
lemma secondQuadratic_smul {n : ℕ} (B : Fin 3 → RVec n) (v : Base) (w : ℝ) :
    secondQuadratic B (w • v) = w ^ 2 • secondQuadratic B v := by
  ext i
  simp only [secondQuadratic, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma finite_bad_slopes {n : ℕ} {B : Fin 3 → RVec n} (hB : B ≠ 0) :
    Set.Finite {t : ℝ | secondQuadratic B (-t, 1) = 0} := by
  classical
  have hex : ∃ j i, B j i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hB (funext fun j => funext fun i => hn j i)
  obtain ⟨j, i, hji⟩ := hex
  let p : ℝ[X] := C (B 0 i) * X ^ 2 - C (2 * B 1 i) * X + C (B 2 i)
  have hp : p ≠ 0 := by
    intro hz
    have h0 := congrArg (fun P : ℝ[X] => P.coeff 0) hz
    have h1 := congrArg (fun P : ℝ[X] => P.coeff 1) hz
    have h2 := congrArg (fun P : ℝ[X] => P.coeff 2) hz
    simp [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow] at h0 h1 h2
    fin_cases j <;> simp_all
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  have hi := congrFun ht i
  simp only [secondQuadratic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    neg_sq, one_pow, mul_one, one_mul] at hi
  change p.eval t = 0
  simp only [p, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  nlinarith [hi]
lemma exists_interval_avoiding {a b : ℝ} (hab : a < b) {T : Set ℝ} (hT : T.Finite) :
    ∃ t ∈ Ioo a b, t ∉ T := by
  by_contra hn
  push Not at hn
  exact (Set.Ioo_infinite hab) (hT.subset hn)
lemma finite_affine_preimage {T : Set ℝ} (hT : T.Finite) {a b : ℝ} (ha : a ≠ 0) :
    ( (fun t : ℝ => a * t + b) ⁻¹' T).Finite := by
  apply hT.preimage
  intro x hx y hy he
  exact mul_left_cancel₀ ha (by linarith)
lemma choose_three_avoiding {T : Set ℝ} (hT : T.Finite)
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    ∃ t₀ ∈ Ioo a₀ b₀, ∃ t₁ ∈ Ioo a₁ b₁, ∃ t₂ ∈ Ioo a₂ b₂,
      t₀ ∉ T ∧ t₁ ∉ T ∧ t₂ ∉ T ∧ (t₀ + 2*t₁)/3 ∉ T ∧ 2*t₁-t₀ ∉ T ∧
      (t₀ + 4*t₂)/5 ∉ T ∧ (4*t₂-t₀)/3 ∉ T ∧ (t₁ + 2*t₂)/3 ∉ T ∧ 2*t₂-t₁ ∉ T := by
  obtain ⟨t₀, ht₀, hn₀⟩ := exists_interval_avoiding h₀ hT
  let T₁ := T ∪ ((fun t : ℝ => (2/3)*t + t₀/3) ⁻¹' T) ∪
    ((fun t : ℝ => 2*t + (-t₀)) ⁻¹' T)
  have hT₁ : T₁.Finite := (hT.union (finite_affine_preimage hT (by norm_num))).union
    (finite_affine_preimage hT (by norm_num))
  obtain ⟨t₁, ht₁, hn₁⟩ := exists_interval_avoiding h₁ hT₁
  have hn₁a : t₁ ∉ T := fun hh => hn₁ (Or.inl (Or.inl hh))
  have hn₁b : (t₀ + 2*t₁)/3 ∉ T := by
    intro hh
    apply hn₁
    left; right
    change (2/3)*t₁ + t₀/3 ∈ T
    convert hh using 1; ring
  have hn₁c : 2*t₁-t₀ ∉ T := by
    intro hh
    apply hn₁
    right
    change 2*t₁ + (-t₀) ∈ T
    simpa only [sub_eq_add_neg] using hh
  let T₂ := T ∪ ((fun t : ℝ => (4/5)*t + t₀/5) ⁻¹' T) ∪
    ((fun t : ℝ => (4/3)*t + (-t₀/3)) ⁻¹' T) ∪
    ((fun t : ℝ => (2/3)*t + t₁/3) ⁻¹' T) ∪
    ((fun t : ℝ => 2*t + (-t₁)) ⁻¹' T)
  have hT₂ : T₂.Finite := (((hT.union (finite_affine_preimage hT (by norm_num))).union
    (finite_affine_preimage hT (by norm_num))).union
    (finite_affine_preimage hT (by norm_num))).union (finite_affine_preimage hT (by norm_num))
  obtain ⟨t₂, ht₂, hn₂⟩ := exists_interval_avoiding h₂ hT₂
  have hn₂a : t₂ ∉ T := fun hh => hn₂ (Or.inl (Or.inl (Or.inl (Or.inl hh))))
  have hn₂b : (t₀ + 4*t₂)/5 ∉ T := by
    intro hh
    apply hn₂
    left; left; left; right
    change (4/5)*t₂ + t₀/5 ∈ T
    convert hh using 1; ring
  have hn₂c : (4*t₂-t₀)/3 ∉ T := by
    intro hh
    apply hn₂
    left; left; right
    change (4/3)*t₂ + (-t₀/3) ∈ T
    convert hh using 1; ring
  have hn₂d : (t₁ + 2*t₂)/3 ∉ T := by
    intro hh
    apply hn₂
    left; right
    change (2/3)*t₂ + t₁/3 ∈ T
    convert hh using 1; ring
  have hn₂e : 2*t₂-t₁ ∉ T := by
    intro hh
    apply hn₂
    right
    change 2*t₂ + (-t₁) ∈ T
    simpa only [sub_eq_add_neg] using hh
  exact ⟨t₀, ht₀, t₁, ht₁, t₂, ht₂, hn₀, hn₁a, hn₂a, hn₁b, hn₁c,
    hn₂b, hn₂c, hn₂d, hn₂e⟩
theorem choose_three_good_slopes {n : ℕ} {B : Fin 3 → RVec n} (hB : B ≠ 0)
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    ∃ t₀ ∈ Ioo a₀ b₀, ∃ t₁ ∈ Ioo a₁ b₁, ∃ t₂ ∈ Ioo a₂ b₂,
      secondQuadratic B (-t₀, 1) ≠ 0 ∧ secondQuadratic B (-t₁, 1) ≠ 0 ∧
      secondQuadratic B (-t₂, 1) ≠ 0 ∧
      secondQuadratic B (-((t₀ + 2*t₁)/3), 1) ≠ 0 ∧
      secondQuadratic B (-(2*t₁-t₀), 1) ≠ 0 ∧
      secondQuadratic B (-((t₀ + 4*t₂)/5), 1) ≠ 0 ∧
      secondQuadratic B (-((4*t₂-t₀)/3), 1) ≠ 0 ∧
      secondQuadratic B (-((t₁ + 2*t₂)/3), 1) ≠ 0 ∧
      secondQuadratic B (-(2*t₂-t₁), 1) ≠ 0 := by
  exact choose_three_avoiding (finite_bad_slopes hB) h₀ h₁ h₂
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.PhaseMean
open Set
public def covectorSquare (ξ : Base) : PhaseMean.Tensor := ![ξ.1 ^ 2, ξ.1 * ξ.2, ξ.2 ^ 2]
public def basisCoefficient (t u v : ℝ) : PhaseMean.Tensor →L[ℝ] ℝ :=
  (((t - u) * (t - v))⁻¹) •
    ((ContinuousLinearMap.proj 2 : PhaseMean.Tensor →L[ℝ] ℝ) -
      (u + v) • ContinuousLinearMap.proj 1 + (u * v) • ContinuousLinearMap.proj 0)
lemma basisCoefficient_apply (t u v : ℝ) (H : PhaseMean.Tensor) :
    basisCoefficient t u v H = (H 2 - (u + v) * H 1 + u * v * H 0) / ((t - u) * (t - v)) := by
  simp only [basisCoefficient, smul_apply, add_apply,
    sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_mul_inv]
  ring
lemma covectorSquare_smul (w : ℝ) (ξ : Base) :
    covectorSquare (w • ξ) = w ^ 2 • covectorSquare ξ := by
  ext i
  fin_cases i <;> simp [covectorSquare, smul_eq_mul] <;> ring
lemma three_slope_decomposition {t₀ t₁ t₂ : ℝ} (h₀₁ : t₀ ≠ t₁)
    (h₀₂ : t₀ ≠ t₂) (h₁₂ : t₁ ≠ t₂) (H : PhaseMean.Tensor) :
    basisCoefficient t₀ t₁ t₂ H • covectorSquare (1, t₀) +
      basisCoefficient t₁ t₀ t₂ H • covectorSquare (1, t₁) +
      basisCoefficient t₂ t₀ t₁ H • covectorSquare (1, t₂) = H := by
  have h10 : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  have h20 : t₂ - t₀ ≠ 0 := sub_ne_zero.mpr h₀₂.symm
  have h21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h01 : t₀ - t₁ ≠ 0 := sub_ne_zero.mpr h₀₁
  have h02 : t₀ - t₂ ≠ 0 := sub_ne_zero.mpr h₀₂
  have h12 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  ext i
  fin_cases i <;>
    simp [Pi.add_apply, basisCoefficient_apply, covectorSquare] <;>
    field_simp [h10, h20, h21, h01, h02, h12] <;> ring
lemma normalized_numerators_positive {x₀ x₁ x₂ : ℝ}
    (h₀ : x₀ ∈ Ioo (-3 : ℝ) (-2)) (h₁ : x₁ ∈ Ioo (-(1/4) : ℝ) (1/4))
    (h₂ : x₂ ∈ Ioo (2 : ℝ) 3) :
    0 < 1 + x₁*x₂ ∧ 1 + x₀*x₂ < 0 ∧ 0 < 1 + x₀*x₁ := by
  have hx₂ : 0 < x₂ := by linarith [h₂.1]
  have hx₀ : 0 < -x₀ := by linarith [h₀.2]
  have hp₁ := mul_pos (show 0 < x₁ + 1/4 by linarith [h₁.1]) hx₂
  have hp₂ := mul_pos (show 0 < -x₀ - 2 by linarith [h₀.2]) hx₂
  have hp₃ := mul_pos (show 0 < 1/4 - x₁ by linarith [h₁.2]) hx₀
  constructor
  · nlinarith [h₂.2]
  constructor
  · nlinarith [h₂.1]
  · nlinarith [h₀.1]
lemma positive_center_parameters {H : PhaseMean.Tensor} (h₀ : 0 < H 0)
    (hdet : 0 < H 0 * H 2 - (H 1) ^ 2) :
    ∃ β r : ℝ, 0 < r ∧ H 1 = H 0 * β ∧ H 2 = H 0 * (β ^ 2 + r ^ 2) := by
  let β := H 1 / H 0
  let D := H 2 / H 0 - β ^ 2
  have hD : 0 < D := by
    have he : D = (H 0 * H 2 - (H 1) ^ 2) / (H 0) ^ 2 := by
      dsimp [D, β]
      field_simp
    rw [he]
    exact div_pos hdet (sq_pos_of_pos h₀)
  refine ⟨β, Real.sqrt D, Real.sqrt_pos.2 hD, ?_, ?_⟩
  · dsimp [β]
    field_simp
  · rw [Real.sq_sqrt hD.le]
    dsimp [D]
    field_simp
    ring
lemma shifted_numerator (H : PhaseMean.Tensor) {β r : ℝ}
    (h₁ : H 1 = H 0 * β) (h₂ : H 2 = H 0 * (β ^ 2 + r ^ 2)) (u v : ℝ) :
    H 2 - ((β + r*u) + (β + r*v)) * H 1 + (β + r*u)*(β + r*v)*H 0 =
      H 0 * r ^ 2 * (1 + u*v) := by
  rw [h₁, h₂]
  ring
lemma shifted_basis_positive {H : PhaseMean.Tensor} (h₀ : 0 < H 0)
    {β r x₀ x₁ x₂ : ℝ} (hr : 0 < r)
    (h₁ : H 1 = H 0 * β) (h₂ : H 2 = H 0 * (β ^ 2 + r ^ 2))
    (hx₀ : x₀ ∈ Ioo (-3 : ℝ) (-2)) (hx₁ : x₁ ∈ Ioo (-(1/4) : ℝ) (1/4))
    (hx₂ : x₂ ∈ Ioo (2 : ℝ) 3) :
    0 < basisCoefficient (β+r*x₀) (β+r*x₁) (β+r*x₂) H ∧
    0 < basisCoefficient (β+r*x₁) (β+r*x₀) (β+r*x₂) H ∧
    0 < basisCoefficient (β+r*x₂) (β+r*x₀) (β+r*x₁) H := by
  have hnum := normalized_numerators_positive hx₀ hx₁ hx₂
  have h01 : β+r*x₀ < β+r*x₁ := by nlinarith [hx₀.2, hx₁.1]
  have h12 : β+r*x₁ < β+r*x₂ := by nlinarith [hx₁.2, hx₂.1]
  have hp : 0 < H 0 * r ^ 2 := mul_pos h₀ (sq_pos_of_pos hr)
  simp only [basisCoefficient_apply, shifted_numerator H h₁ h₂]
  refine ⟨div_pos (mul_pos hp hnum.1) (mul_pos_of_neg_of_neg (sub_neg.mpr h01)
    (sub_neg.mpr (h01.trans h12))), ?_, ?_⟩
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp hnum.2.1)
      (mul_neg_of_pos_of_neg (sub_pos.mpr h01) (sub_neg.mpr h12))
  · exact div_pos (mul_pos hp hnum.2.2)
      (mul_pos (sub_pos.mpr (h01.trans h12)) (sub_pos.mpr h12))
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.PhaseMean Set
lemma good_weighted {n : ℕ} {B : Fin 3 → RVec n} {t w : ℝ}
    (hw : w ≠ 0) (ht : secondQuadratic B (-t, 1) ≠ 0) : Good B (w, w*t) := by
  constructor
  · intro hz
    exact hw (congrArg Prod.fst hz)
  · have he : (-(w*t), w) = w • (-t, (1 : ℝ)) := by
      ext <;> simp
    rw [he, secondQuadratic_smul]
    exact smul_ne_zero (pow_ne_zero 2 hw) ht
theorem positive_good_slopes {n : ℕ} {B : Fin 3 → RVec n} (hB : B ≠ 0)
    {H : PhaseMean.Tensor} (h₀ : 0 < H 0) (hdet : 0 < H 0 * H 2 - (H 1)^2) :
    ∃ t₀ t₁ t₂ : ℝ, t₀ < t₁ ∧ t₁ < t₂ ∧
      0 < basisCoefficient t₀ t₁ t₂ H ∧ 0 < basisCoefficient t₁ t₀ t₂ H ∧
      0 < basisCoefficient t₂ t₀ t₁ H ∧
      secondQuadratic B (-t₀, 1) ≠ 0 ∧ secondQuadratic B (-t₁, 1) ≠ 0 ∧
      secondQuadratic B (-t₂, 1) ≠ 0 ∧
      secondQuadratic B (-((t₀ + 2*t₁)/3), 1) ≠ 0 ∧
      secondQuadratic B (-(2*t₁-t₀), 1) ≠ 0 ∧
      secondQuadratic B (-((t₀ + 4*t₂)/5), 1) ≠ 0 ∧
      secondQuadratic B (-((4*t₂-t₀)/3), 1) ≠ 0 ∧
      secondQuadratic B (-((t₁ + 2*t₂)/3), 1) ≠ 0 ∧
      secondQuadratic B (-(2*t₂-t₁), 1) ≠ 0 := by
  obtain ⟨β, r, hr, h₁, h₂⟩ := positive_center_parameters h₀ hdet
  let T : Set ℝ := (fun x : ℝ => r*x + β) ⁻¹' {t : ℝ | secondQuadratic B (-t, 1) = 0}
  have hT : T.Finite := finite_affine_preimage (finite_bad_slopes hB) hr.ne'
  obtain ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, hn₀, hn₁, hn₂, hn₃, hn₄, hn₅, hn₆, hn₇, hn₈⟩ :=
    choose_three_avoiding hT (show (-3 : ℝ) < -2 by norm_num)
      (show (-(1/4) : ℝ) < 1/4 by norm_num) (show (2 : ℝ) < 3 by norm_num)
  have hn : ∀ {x : ℝ}, x ∉ T → secondQuadratic B (-(β+r*x), 1) ≠ 0 := by
    intro x hx
    simpa only [T, mem_preimage, mem_ofPred_eq, add_comm] using hx
  have hpos := shifted_basis_positive h₀ hr h₁ h₂ hx₀ hx₁ hx₂
  refine ⟨β+r*x₀, β+r*x₁, β+r*x₂, ?_, ?_, hpos.1, hpos.2.1, hpos.2.2,
    hn hn₀, hn hn₁, hn hn₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hx₀.2, hx₁.1]
  · nlinarith [hx₁.2, hx₂.1]
  · convert hn hn₃ using 1
    congr 2
    ring
  · convert hn hn₄ using 1
    congr 2
    ring
  · convert hn hn₅ using 1
    congr 2
    ring
  · convert hn hn₆ using 1
    congr 2
    ring
  · convert hn hn₇ using 1
    congr 2
    ring
  · convert hn hn₈ using 1
    congr 2
    ring
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.PhaseMean Set
lemma good_neg {n : ℕ} {B : Fin 3 → RVec n} {ξ : Base} (h : Good B ξ) : Good B (-ξ) := by
  constructor
  · exact neg_ne_zero.mpr h.1
  · have he : (-(-ξ).2, (-ξ).1) = (-1 : ℝ) • (-ξ.2, ξ.1) := by ext <;> simp
    rw [he, secondQuadratic_smul]
    simpa using h.2
theorem positive_good_phase_data {n : ℕ} {B : Fin 3 → RVec n} (hB : B ≠ 0)
    {H₀ : PhaseMean.Tensor} (h₀ : 0 < H₀ 0) (hdet : 0 < H₀ 0 * H₀ 2 - (H₀ 1)^2) :
    ∃ (ξ : Fin 3 → Base) (Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ),
      (∀ H, ∑ i : Fin 3, Q i H • covectorSquare (ξ i) = H) ∧
      (∀ i, 0 < Q i H₀) ∧ (∀ i, Good B (ξ i)) ∧
      (∀ i j, i ≠ j → Good B (ξ i + ξ j) ∧ Good B (ξ i - ξ j)) := by
  obtain ⟨t₀, t₁, t₂, h01, h12, hp₀, hp₁, hp₂, hg₀, hg₁, hg₂, hg₃, hg₄, hg₅, hg₆, hg₇, hg₈⟩ :=
    positive_good_slopes hB h₀ hdet
  let ξ : Fin 3 → Base := ![(1, t₀), (2, 2*t₁), (4, 4*t₂)]
  let Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ :=
    ![basisCoefficient t₀ t₁ t₂, (1/4 : ℝ) • basisCoefficient t₁ t₀ t₂,
      (1/16 : ℝ) • basisCoefficient t₂ t₀ t₁]
  have hξ₁ : ξ 1 = (2 : ℝ) • (1, t₁) := by ext <;> simp [ξ]
  have hξ₂ : ξ 2 = (4 : ℝ) • (1, t₂) := by ext <;> simp [ξ]
  have h03 : Good B (ξ 0 + ξ 1) := by
    convert good_weighted (B := B) (w := 3) (by norm_num) hg₃ using 1
    ext <;> simp [ξ] <;> ring
  have h04 : Good B (ξ 1 - ξ 0) := by
    convert good_weighted (B := B) (w := 1) (by norm_num) hg₄ using 1
    ext <;> simp [ξ]
    ring
  have h05 : Good B (ξ 0 + ξ 2) := by
    convert good_weighted (B := B) (w := 5) (by norm_num) hg₅ using 1
    ext <;> simp [ξ] <;> ring
  have h06 : Good B (ξ 2 - ξ 0) := by
    convert good_weighted (B := B) (w := 3) (by norm_num) hg₆ using 1
    ext <;> simp [ξ] <;> ring
  have h07 : Good B (ξ 1 + ξ 2) := by
    convert good_weighted (B := B) (w := 6) (by norm_num) hg₇ using 1
    ext <;> simp [ξ] <;> ring
  have h08 : Good B (ξ 2 - ξ 1) := by
    convert good_weighted (B := B) (w := 2) (by norm_num) hg₈ using 1
    ext <;> simp [ξ] <;> ring
  refine ⟨ξ, Q, ?_, ?_, ?_, ?_⟩
  · intro H
    rw [Fin.sum_univ_three, hξ₁, hξ₂, covectorSquare_smul, covectorSquare_smul]
    convert three_slope_decomposition h01.ne (h01.trans h12).ne h12.ne H using 1
    ext i
    simp [Q, ξ, Pi.smul_apply, smul_smul, smul_eq_mul]
    ring
  · intro i
    fin_cases i <;> simp [Q]
    · exact hp₀
    · positivity
    · positivity
  · intro i
    fin_cases i
    · simpa [ξ] using good_weighted (w := 1) (by norm_num) hg₀
    · simpa [ξ] using good_weighted (w := 2) (by norm_num) hg₁
    · simpa [ξ] using good_weighted (w := 4) (by norm_num) hg₂
  · intro i j hij
    have h40 := good_neg h04
    have h60 := good_neg h06
    have h80 := good_neg h08
    simp only [neg_sub] at h40 h60 h80
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.PhaseMean Set
lemma continuous_secondQuadratic {n : ℕ} :
    Continuous (fun z : (Fin 3 → RVec n) × Base => secondQuadratic z.1 z.2) := by
  unfold secondQuadratic
  fun_prop
lemma isOpen_good {X : Type*} [TopologicalSpace X] {n : ℕ}
    {B : X → Fin 3 → RVec n} {ξ : X → Base} (hB : Continuous B) (hξ : Continuous ξ) :
    IsOpen {p : X | Good (B p) (ξ p)} := by
  change IsOpen ({p : X | ξ p ≠ 0} ∩
    {p : X | secondQuadratic (B p) (-(ξ p).2, (ξ p).1) ≠ 0})
  apply (isOpen_ne_fun hξ continuous_const).inter
  apply isOpen_ne_fun _ continuous_const
  exact continuous_secondQuadratic.comp (hB.prodMk ((hξ.snd.neg).prodMk hξ.fst))
theorem positive_good_local_data {X : Type*} [TopologicalSpace X] {n : ℕ}
    {B : X → Fin 3 → RVec n} {H₀ : X → PhaseMean.Tensor} (hB : Continuous B)
    (hH : Continuous H₀) (p : X) (hpB : B p ≠ 0)
    (hpH : 0 < H₀ p 0) (hpdet : 0 < H₀ p 0 * H₀ p 2 - (H₀ p 1)^2) :
    ∃ (ξ : Fin 3 → Base) (Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ) (U : Set X),
      IsOpen U ∧ p ∈ U ∧
      (∀ H, ∑ i : Fin 3, Q i H • covectorSquare (ξ i) = H) ∧
      (∀ x ∈ U, (∀ i, 0 < Q i (H₀ x)) ∧ (∀ i, Good (B x) (ξ i)) ∧
        (∀ i j, i ≠ j → Good (B x) (ξ i + ξ j) ∧ Good (B x) (ξ i - ξ j))) := by
  obtain ⟨ξ, Q, hdec, hpos, hgood, hcross⟩ := positive_good_phase_data hpB hpH hpdet
  let U : Set X := {x | (∀ i, 0 < Q i (H₀ x)) ∧ (∀ i, Good (B x) (ξ i)) ∧
    (∀ i j, i ≠ j → Good (B x) (ξ i + ξ j) ∧ Good (B x) (ξ i - ξ j))}
  have hU : IsOpen U := by
    apply IsOpen.and
    · simp only [ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt continuous_const ((Q i).continuous.comp hH)
    apply IsOpen.and
    · simp only [ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_good hB continuous_const
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro hij
    exact (isOpen_good hB continuous_const).and (isOpen_good hB continuous_const)
  exact ⟨ξ, Q, U, hU, ⟨hpos, hgood, hcross⟩, hdec, fun _ hx => hx⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.NormalFrame
lemma gramDet_change_basis (X Y : RVec 4) (a b c d : ℝ) :
    NormalFrame.gramDet (a • X + b • Y) (c • X + d • Y) =
      (a*d-b*c)^2 * NormalFrame.gramDet X Y := by
  simp only [NormalFrame.gramDet, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm Y X]
  ring
lemma realNormalPart_linear (X Y : RVec 4) :
    IsLinearMap ℝ (realNormalPart X Y) := by
  constructor
  · intro W Z
    ext i
    simp [realNormalPart, dotProduct_add, Pi.add_apply]
    ring
  · intro s W
    ext i
    simp [realNormalPart, dotProduct_smul, Pi.smul_apply]
    ring
lemma realNormalPart_of_perp (X Y W : RVec 4) (hX : X ⬝ᵥ W = 0) (hY : Y ⬝ᵥ W = 0) :
    realNormalPart X Y W = W := by simp [realNormalPart, hX, hY]
lemma realNormalPart_self_left (X Y : RVec 4) (hD : NormalFrame.gramDet X Y ≠ 0) :
    realNormalPart X Y X = 0 := by
  have hxy : Y ⬝ᵥ X = X ⬝ᵥ Y := dotProduct_comm _ _
  have ha : ((Y ⬝ᵥ Y) * (X ⬝ᵥ X) - (X ⬝ᵥ Y) * (Y ⬝ᵥ X)) /
      NormalFrame.gramDet X Y = 1 := by
    rw [hxy]
    convert div_self hD using 1
    unfold NormalFrame.gramDet
    ring
  have hb : (X ⬝ᵥ X) * (Y ⬝ᵥ X) - (X ⬝ᵥ Y) * (X ⬝ᵥ X) = 0 := by rw [hxy]; ring
  simp [realNormalPart, ha, hb]
lemma realNormalPart_self_right (X Y : RVec 4) (hD : NormalFrame.gramDet X Y ≠ 0) :
    realNormalPart X Y Y = 0 := by
  have ha : (Y ⬝ᵥ Y) * (X ⬝ᵥ Y) - (X ⬝ᵥ Y) * (Y ⬝ᵥ Y) = 0 := by ring
  have hb : ((X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) * (X ⬝ᵥ Y)) /
      NormalFrame.gramDet X Y = 1 := by
    convert div_self hD using 1
    unfold NormalFrame.gramDet
    ring
  simp [realNormalPart, ha, hb]
lemma realNormalPart_change_basis (X Y W : RVec 4) (a b c d : ℝ)
    (hD : NormalFrame.gramDet X Y ≠ 0) (hdet : a*d-b*c ≠ 0) :
    realNormalPart (a • X + b • Y) (c • X + d • Y) W = realNormalPart X Y W := by
  let Z := realNormalPart (a • X + b • Y) (c • X + d • Y) W
  have hD' : NormalFrame.gramDet (a • X + b • Y) (c • X + d • Y) ≠ 0 := by
    rw [gramDet_change_basis]
    exact mul_ne_zero (pow_ne_zero 2 hdet) hD
  obtain ⟨hAZ, hBZ⟩ := realNormalPart_perp (a • X + b • Y) (c • X + d • Y) W hD'
  change (a • X + b • Y) ⬝ᵥ Z = 0 at hAZ
  change (c • X + d • Y) ⬝ᵥ Z = 0 at hBZ
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hAZ hBZ
  have hXZ : X ⬝ᵥ Z = 0 := by
    apply (mul_eq_zero.mp (show (a*d-b*c) * (X ⬝ᵥ Z) = 0 by
      linear_combination d * hAZ - b * hBZ)).resolve_left hdet
  have hYZ : Y ⬝ᵥ Z = 0 := by
    apply (mul_eq_zero.mp (show (a*d-b*c) * (Y ⬝ᵥ Z) = 0 by
      linear_combination a * hBZ - c * hAZ)).resolve_left hdet
  have hlin := realNormalPart_linear X Y
  have hA : realNormalPart X Y (a • X + b • Y) = 0 := by
    rw [hlin.map_add, hlin.map_smul, hlin.map_smul, realNormalPart_self_left _ _ hD,
      realNormalPart_self_right _ _ hD, smul_zero, smul_zero, add_zero]
  have hB : realNormalPart X Y (c • X + d • Y) = 0 := by
    rw [hlin.map_add, hlin.map_smul, hlin.map_smul, realNormalPart_self_left _ _ hD,
      realNormalPart_self_right _ _ hD, smul_zero, smul_zero, add_zero]
  have he : realNormalPart X Y Z = realNormalPart X Y W := by
    dsimp [Z]
    conv_lhs => arg 3; unfold realNormalPart
    rw [hlin.map_sub, hlin.map_sub, hlin.map_smul, hlin.map_smul, hA, hB]
    simp
  exact (realNormalPart_of_perp X Y Z hXZ hYZ).symm.trans he
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseGeometry Set
lemma real_second_coordDeriv {n : ℕ} {F : RField n} {p : Base}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) p) (v w : Base) :
    coordDeriv v (coordDeriv w F) p = fderiv ℝ (fderiv ℝ F) p v w := by
  have h := (hF.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  change (fderiv ℝ (fun q => (fderiv ℝ F q) w) p) v = _
  rw [h]
  simp
lemma real_second_coordDeriv_comm {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) : coordDeriv v (coordDeriv w F) p = coordDeriv w (coordDeriv v F) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  rw [real_second_coordDeriv hd, real_second_coordDeriv hd]
  exact second_derivative_symmetric
    (fun q => (hF.differentiable (by simp) q).hasFDerivAt) hd.hasFDerivAt v w
lemma base_eq_basis (v : Base) : v = v.1 • dx + v.2 • dy := by ext <;> simp [dx,dy]
lemma coordDeriv_eq_basis {n : ℕ} (F : RField n) (v p : Base) :
    coordDeriv v F p = v.1 • coordDeriv dx F p + v.2 • coordDeriv dy F p := by
  conv_lhs => arg 1; rw [base_eq_basis v]
  simp [coordDeriv]
lemma second_coordDeriv_quadratic {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F)
    (v p : Base) : coordDeriv v (coordDeriv v F) p =
      (v.1^2) • coordDeriv dx (coordDeriv dx F) p +
      (2*v.1*v.2) • coordDeriv dx (coordDeriv dy F) p +
      (v.2^2) • coordDeriv dy (coordDeriv dy F) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hsym := real_second_coordDeriv_comm hF p dy dx
  simp only [real_second_coordDeriv hd] at hsym ⊢
  conv_lhs => arg 2; rw [base_eq_basis v]
  conv_lhs => arg 1; arg 2; rw [base_eq_basis v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    hsym]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma coordDeriv_comp_linear {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F)
    (e : Base →L[ℝ] Base) (v p : Base) :
    coordDeriv v (F ∘ e) p = coordDeriv (e v) F (e p) := by
  simp only [coordDeriv, fderiv_comp p (hF.differentiable (by simp) _) e.differentiableAt,
    e.fderiv, ContinuousLinearMap.comp_apply]
lemma second_coordDeriv_comp_linear {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F)
    (e : Base →L[ℝ] Base) (v w p : Base) :
    coordDeriv v (coordDeriv w (F ∘ e)) p =
      coordDeriv (e v) (coordDeriv (e w) F) (e p) := by
  have he : coordDeriv w (F ∘ e) = (coordDeriv (e w) F) ∘ e := by
    funext q; exact coordDeriv_comp_linear hF e w q
  rw [he, coordDeriv_comp_linear (contDiff_real_coordDeriv hF (e w))]
public def realSecondForm (F : RField 4) (v w : Base) (p : Base) : RVec 4 :=
  realNormalPart (coordDeriv dx F p) (coordDeriv dy F p) (coordDeriv v (coordDeriv w F) p)
public def realSecondTensor (F : RField 4) (p : Base) : Fin 3 → RVec 4 :=
  ![realSecondForm F dx dx p, realSecondForm F dx dy p, realSecondForm F dy dy p]
lemma realSecondForm_quadratic {F : RField 4} (hF : ContDiff ℝ ∞ F) (v p : Base) :
    realSecondForm F v v p = secondQuadratic (realSecondTensor F p) v := by
  unfold realSecondForm
  rw [second_coordDeriv_quadratic hF]
  have hlin := realNormalPart_linear (coordDeriv dx F p) (coordDeriv dy F p)
  rw [hlin.map_add, hlin.map_add, hlin.map_smul, hlin.map_smul, hlin.map_smul]
  simp [secondQuadratic, realSecondTensor, realSecondForm]
lemma gramDet_comp_linear {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (e : Base →L[ℝ] Base) (p : Base) :
    NormalFrame.gramDet (coordDeriv dx (F ∘ e) p) (coordDeriv dy (F ∘ e) p) =
    ((e dx).1 * (e dy).2 - (e dx).2 * (e dy).1)^2 *
      NormalFrame.gramDet (coordDeriv dx F (e p)) (coordDeriv dy F (e p)) := by
  rw [coordDeriv_comp_linear hF, coordDeriv_comp_linear hF,
    coordDeriv_eq_basis F (e dx), coordDeriv_eq_basis F (e dy), gramDet_change_basis]
lemma realSecondForm_comp_linear {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (e : Base →L[ℝ] Base) (v w p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F (e p)) (coordDeriv dy F (e p)) ≠ 0)
    (hdet : (e dx).1 * (e dy).2 - (e dx).2 * (e dy).1 ≠ 0) :
    realSecondForm (F ∘ e) v w p = realSecondForm F (e v) (e w) (e p) := by
  unfold realSecondForm
  rw [coordDeriv_comp_linear hF, coordDeriv_comp_linear hF, second_coordDeriv_comp_linear hF,
    coordDeriv_eq_basis F (e dx), coordDeriv_eq_basis F (e dy), realNormalPart_change_basis]
  · exact hD
  · exact hdet
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseGeometry Set
lemma second_coordDeriv_bilinear {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (v w p : Base) : coordDeriv v (coordDeriv w F) p =
      (v.1*w.1) • coordDeriv dx (coordDeriv dx F) p +
      (v.1*w.2+v.2*w.1) • coordDeriv dx (coordDeriv dy F) p +
      (v.2*w.2) • coordDeriv dy (coordDeriv dy F) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hsym := real_second_coordDeriv_comm hF p dy dx
  simp only [real_second_coordDeriv hd] at hsym ⊢
  conv_lhs => arg 2; rw [base_eq_basis w]
  conv_lhs => arg 1; arg 2; rw [base_eq_basis v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    hsym]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma realSecondForm_bilinear {F : RField 4} (hF : ContDiff ℝ ∞ F) (v w p : Base) :
    realSecondForm F v w p =
      (v.1*w.1) • realSecondTensor F p 0 +
      (v.1*w.2+v.2*w.1) • realSecondTensor F p 1 +
      (v.2*w.2) • realSecondTensor F p 2 := by
  unfold realSecondForm
  rw [second_coordDeriv_bilinear hF]
  have hlin := realNormalPart_linear (coordDeriv dx F p) (coordDeriv dy F p)
  rw [hlin.map_add, hlin.map_add, hlin.map_smul, hlin.map_smul, hlin.map_smul]
  simp [realSecondTensor, realSecondForm]
lemma realSecondTensor_ne_zero_iff {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base) :
    realSecondTensor F p ≠ 0 ↔ ∃ v w : Base, realSecondForm F v w p ≠ 0 := by
  constructor
  · intro hB
    by_contra hh
    push Not at hh
    apply hB
    ext i
    fin_cases i <;> simp [realSecondTensor, hh]
  · rintro ⟨v,w,hvw⟩ hB
    apply hvw
    rw [realSecondForm_bilinear hF, hB]
    simp
theorem actual_positive_phase_data {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : Base) (hB : ∃ v w : Base, realSecondForm F v w p ≠ 0)
    (H : PhaseMean.Tensor) (hH0 : 0 < H 0) (hHdet : 0 < H 0 * H 2 - (H 1)^2) :
    ∃ (ξ : Fin 3 → Base) (Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ),
      (∀ A, ∑ i, Q i A • covectorSquare (ξ i) = A) ∧
      (∀ i, 0 < Q i H) ∧
      (∀ i, Good (realSecondTensor F p) (ξ i)) ∧
      (∀ i j, i ≠ j → Good (realSecondTensor F p) (ξ i + ξ j) ∧
        Good (realSecondTensor F p) (ξ i - ξ j)) :=
  positive_good_phase_data ((realSecondTensor_ne_zero_iff hF p).mpr hB) hH0 hHdet
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
lemma gramDet_ne_zero_of_injective (A : Base →L[ℝ] RVec 4) (hA : Function.Injective A) :
    NormalFrame.gramDet (A dx) (A dy) ≠ 0 := by
  let X := A dx
  let Y := A dy
  have hX : X ≠ 0 := by
    intro hx
    have he : dx = 0 := hA (by simpa [X] using hx)
    exact one_ne_zero (congrArg Prod.fst he)
  have hXX : X ⬝ᵥ X ≠ 0 := (dotProduct_self_eq_zero).not.mpr hX
  intro hD
  let v : Base := -(X ⬝ᵥ Y) • dx + (X ⬝ᵥ X) • dy
  have hv : A v = -(X ⬝ᵥ Y) • X + (X ⬝ᵥ X) • Y := by simp [v,X,Y]
  have hsq : A v ⬝ᵥ A v = (X ⬝ᵥ X) * NormalFrame.gramDet X Y := by
    rw [hv]
    simp only [NormalFrame.gramDet, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm Y X]
    ring
  have hz : A v = 0 := dotProduct_self_eq_zero.mp (by rw [hsq]; change _ * NormalFrame.gramDet (A dx) (A dy) = 0; rw [hD,mul_zero])
  have hv0 : v = 0 := hA (by simpa using hz)
  have hy0 := congrArg Prod.snd hv0
  exact hXX (by simpa [v,dx,dy] using hy0)
lemma injective_of_gramDet_ne_zero (A : Base →L[ℝ] RVec 4)
    (hD : NormalFrame.gramDet (A dx) (A dy) ≠ 0) : Function.Injective A := by
  have hz : ∀ v : Base, A v = 0 → v = 0 := by
    intro v hv
    have hb : A v = v.1 • A dx + v.2 • A dy := by
      calc A v = A (v.1 • dx + v.2 • dy) := congrArg A (base_eq_basis v)
           _ = _ := by simp
    have hx := congrArg (fun W => A dx ⬝ᵥ W) hv
    have hy := congrArg (fun W => A dy ⬝ᵥ W) hv
    rw [hb] at hx hy
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      dotProduct_comm (A dy) (A dx)] at hx hy
    have hvx : v.1 = 0 := by
      apply (mul_eq_zero.mp (show NormalFrame.gramDet (A dx) (A dy) * v.1 = 0 by
        unfold NormalFrame.gramDet
        linear_combination (A dy ⬝ᵥ A dy) * hx - (A dx ⬝ᵥ A dy) * hy)).resolve_left hD
    have hvy : v.2 = 0 := by
      apply (mul_eq_zero.mp (show NormalFrame.gramDet (A dx) (A dy) * v.2 = 0 by
        unfold NormalFrame.gramDet
        linear_combination (A dx ⬝ᵥ A dx) * hy - (A dx ⬝ᵥ A dy) * hx)).resolve_left hD
    exact Prod.ext hvx hvy
  intro p q hpq
  exact sub_eq_zero.mp (hz (p-q) (by simpa using sub_eq_zero.mpr hpq))
lemma gramDet_ne_zero_iff_injective (A : Base →L[ℝ] RVec 4) :
    NormalFrame.gramDet (A dx) (A dy) ≠ 0 ↔ Function.Injective A :=
  ⟨injective_of_gramDet_ne_zero A, gramDet_ne_zero_of_injective A⟩
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseGeometry Set Filter
lemma contDiffAt_realSecondTensor {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    ContDiffAt ℝ ∞ (realSecondTensor F) p := by
  have hx := (contDiff_real_coordDeriv hF dx).contDiffAt (x := p)
  have hy := (contDiff_real_coordDeriv hF dy).contDiffAt (x := p)
  have hb (v w : Base) : ContDiffAt ℝ ∞ (fun q => realSecondForm F v w q) p :=
    contDiffAt_realNormalPart hx hy
      (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF w) v).contDiffAt hD
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hb dx dx
  · exact hb dx dy
  · exact hb dy dy
lemma continuous_gramDet_field {F : RField 4} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun p => NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p)) := by
  have hx := (contDiff_real_coordDeriv hF dx).continuous
  have hy := (contDiff_real_coordDeriv hF dy).continuous
  unfold NormalFrame.gramDet dotProduct
  fun_prop
lemma good_eventually {X : Type*} [TopologicalSpace X] {n : ℕ}
    {B : X → Fin 3 → RVec n} {ξ : X → Base} {p : X}
    (hB : ContinuousAt B p) (hξ : ContinuousAt ξ p) (hg : Good (B p) (ξ p)) :
    ∀ᶠ q in 𝓝 p, Good (B q) (ξ q) := by
  have ho : IsOpen {z : (Fin 3 → RVec n) × Base | Good z.1 z.2} :=
    isOpen_good continuous_fst continuous_snd
  exact (hB.prodMk hξ).preimage_mem_nhds (ho.mem_nhds hg)
theorem actual_local_phase_data {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {H : Base → PhaseMean.Tensor} {p : Base} (hH : ContinuousAt H p)
    (hImm : Function.Injective (fderiv ℝ F p))
    (hB : ∃ v w : Base, realSecondForm F v w p ≠ 0)
    (hH0 : 0 < H p 0) (hHdet : 0 < H p 0 * H p 2 - (H p 1)^2) :
    ∃ (ξ : Fin 3 → Base) (Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ) (U : Set Base),
      IsOpen U ∧ p ∈ U ∧
      (∀ A, ∑ i, Q i A • covectorSquare (ξ i) = A) ∧
      (∀ x ∈ U, Function.Injective (fderiv ℝ F x) ∧
        (∀ i, 0 < Q i (H x)) ∧ (∀ i, Good (realSecondTensor F x) (ξ i)) ∧
        (∀ i j, i ≠ j → Good (realSecondTensor F x) (ξ i + ξ j) ∧
          Good (realSecondTensor F x) (ξ i - ξ j))) := by
  obtain ⟨ξ,Q,hdec,hpos,hgood,hcross⟩ := actual_positive_phase_data hF p hB (H p) hH0 hHdet
  have hD : NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0 :=
    gramDet_ne_zero_of_injective (fderiv ℝ F p) hImm
  have hbc := (contDiffAt_realSecondTensor hF p hD).continuousAt
  have hde : ∀ᶠ x in 𝓝 p, NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0 :=
    (continuous_gramDet_field hF).continuousAt.eventually_ne hD
  have hpe : ∀ᶠ x in 𝓝 p, ∀ i, 0 < Q i (H x) := by
    rw [Filter.eventually_all]
    intro i
    exact (show ContinuousAt (fun x => Q i (H x)) p from
      (Q i).continuous.continuousAt.comp hH).eventually_const_lt (hpos i)
  have hge : ∀ᶠ x in 𝓝 p, ∀ i, Good (realSecondTensor F x) (ξ i) := by
    rw [Filter.eventually_all]
    intro i
    exact good_eventually hbc continuousAt_const (hgood i)
  have hce : ∀ᶠ x in 𝓝 p, ∀ i j, i ≠ j → Good (realSecondTensor F x) (ξ i + ξ j) ∧
      Good (realSecondTensor F x) (ξ i - ξ j) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro hij
    exact (good_eventually hbc continuousAt_const (hcross i j hij).1).and
      (good_eventually hbc continuousAt_const (hcross i j hij).2)
  have he := hde.and (hpe.and (hge.and hce))
  obtain ⟨U,hUs,hU,hpU⟩ := mem_nhds_iff.mp he
  refine ⟨ξ, Q, U, hU, hpU, hdec, fun x hx => ?_⟩
  obtain ⟨hd,hp,hg,hc⟩ := hUs hx
  exact ⟨injective_of_gramDet_ne_zero (fderiv ℝ F x) hd, hp, hg, hc⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open Set Function Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem smooth_extension_near {F : M → V} {U : Set M} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F U) {p : M} (hp : p ∈ U) :
    ∃ G : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G ∧
      HasCompactSupport G ∧ tsupport G ⊆ U ∧ G =ᶠ[𝓝 p] F := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    (hU.mem_nhds hp)
  let G : M → V := fun q => b q • F q
  have hs : tsupport G ⊆ tsupport b := tsupport_smul_subset_left _ _
  refine ⟨G, ?_, ?_, hs.trans hb, ?_⟩
  · apply contMDiff_of_tsupport
    intro q hq
    exact b.contMDiffAt.smul ((hF q (hb (hs hq))).contMDiffAt
      (hU.mem_nhds (hb (hs hq))))
  · exact b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport G) hs
  · filter_upwards [b.eventuallyEq_one] with q hq
    simp only [G, hq, Pi.one_apply, one_smul]
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseGeometry Set Filter
lemma coordDeriv_eventuallyEq {n : ℕ} {F G : RField n} {p : Base}
    (h : F =ᶠ[𝓝 p] G) (v : Base) : coordDeriv v F =ᶠ[𝓝 p] coordDeriv v G := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
  exact congrArg (fun A : Base →L[ℝ] RVec n => A v) hq
lemma realSecondForm_eventuallyEq {F G : RField 4} {p : Base}
    (h : F =ᶠ[𝓝 p] G) (v w : Base) :
    (fun q => realSecondForm F v w q) =ᶠ[𝓝 p] (fun q => realSecondForm G v w q) := by
  filter_upwards [coordDeriv_eventuallyEq h dx, coordDeriv_eventuallyEq h dy,
    coordDeriv_eventuallyEq (coordDeriv_eventuallyEq h w) v] with q hx hy hxy
  simp only [realSecondForm, hx, hy, hxy]
lemma realSecondTensor_eventuallyEq {F G : RField 4} {p : Base}
    (h : F =ᶠ[𝓝 p] G) : realSecondTensor F =ᶠ[𝓝 p] realSecondTensor G := by
  filter_upwards [realSecondForm_eventuallyEq h dx dx, realSecondForm_eventuallyEq h dx dy,
    realSecondForm_eventuallyEq h dy dy] with q hxx hxy hyy
  ext i
  fin_cases i <;> simp [realSecondTensor, hxx, hxy, hyy]
theorem actual_local_phase_data_on {F : RField 4} {O : Set Base}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    {H : Base → PhaseMean.Tensor} {p : Base} (hp : p ∈ O) (hH : ContinuousAt H p)
    (hImm : Function.Injective (fderiv ℝ F p))
    (hB : ∃ v w : Base, realSecondForm F v w p ≠ 0)
    (hH0 : 0 < H p 0) (hHdet : 0 < H p 0 * H p 2 - (H p 1)^2) :
    ∃ (G : RField 4) (ξ : Fin 3 → Base)
      (Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ) (U : Set Base),
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ EqOn G F U ∧
      (∀ A, ∑ i, Q i A • covectorSquare (ξ i) = A) ∧
      (∀ x ∈ U, Function.Injective (fderiv ℝ F x) ∧
        (∀ i, 0 < Q i (H x)) ∧ (∀ i, Good (realSecondTensor F x) (ξ i)) ∧
        (∀ i j, i ≠ j → Good (realSecondTensor F x) (ξ i + ξ j) ∧
          Good (realSecondTensor F x) (ξ i - ξ j))) := by
  obtain ⟨G,hG,hGc,hGsp,he⟩ := smooth_extension_near hO hF.contMDiffOn hp
  have heir := he.fderiv_eq (𝕜 := ℝ)
  have hGi : Function.Injective (fderiv ℝ G p) := by rw [heir]; exact hImm
  have hGB : ∃ v w : Base, realSecondForm G v w p ≠ 0 := by
    obtain ⟨v,w,hvw⟩ := hB
    exact ⟨v,w,by rwa [(realSecondForm_eventuallyEq he v w).eq_of_nhds]⟩
  obtain ⟨ξ,Q,V,hV,hpV,hdec,hdata⟩ := actual_local_phase_data hG.contDiff hH hGi hGB hH0 hHdet
  have hnb : ∀ᶠ x in 𝓝 p, x ∈ O ∧ x ∈ V ∧ G x = F x ∧
      fderiv ℝ G x = fderiv ℝ F x ∧ realSecondTensor G x = realSecondTensor F x := by
    filter_upwards [hO.mem_nhds hp, hV.mem_nhds hpV, he, he.fderiv (𝕜 := ℝ),
      realSecondTensor_eventuallyEq he] with x hxO hxV hx hd hb
    exact ⟨hxO,hxV,hx,hd,hb⟩
  obtain ⟨U,hUs,hU,hpU⟩ := mem_nhds_iff.mp hnb
  refine ⟨G,ξ,Q,U,hG.contDiff,hGc,hU,hpU,fun x hx => (hUs hx).1,
    fun x hx => (hUs hx).2.2.1,hdec,?_⟩
  intro x hx
  obtain ⟨hxO,hxV,he,hd,hb⟩ := hUs hx
  have hh := hdata x hxV
  rwa [hd,hb] at hh
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open Set Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
theorem exists_smooth_square_partition (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : (Set.univ : Set M) ⊆ ⋃ i, U i) :
    ∃ ψ : ι → M → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ U i) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i p, 0 ≤ ψ i p) ∧ (∀ p, ∑ i, (ψ i p)^2 = 1) := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, E) isClosed_univ U hU hcover
  let σ : M → ℝ := fun p => ∑ i, (ρ i p)^2
  have hsum (p : M) : ∑ i, ρ i p = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ p)
  have hσ (p : M) : 0 < σ p := by
    have hnon : 0 ≤ σ p := Finset.sum_nonneg (fun i _ => sq_nonneg (ρ i p))
    by_contra hn
    have hz : σ p = 0 := le_antisymm (not_lt.mp hn) hnon
    have hi : ∀ i, ρ i p = 0 := by
      intro i
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => sq_nonneg (ρ j p))).mp hz i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hs
    have hf := hsum p
    simp only [hi, Finset.sum_const_zero] at hf
    norm_num at hf
  have hsmoothσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ := by
    exact contMDiff_finsetSum (fun i _ => (ρ i).contMDiff.pow 2)
  have hsmoothsqrt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun p => Real.sqrt (σ p)) := by
    intro p
    exact (Real.contDiffAt_sqrt (hσ p).ne').contMDiffAt.comp p (hsmoothσ p)
  let ψ : ι → M → ℝ := fun i p => ρ i p / Real.sqrt (σ p)
  have hψsupp (i : ι) : tsupport (ψ i) ⊆ tsupport (ρ i) := by
    apply closure_mono
    intro p hp
    simp only [Function.mem_support] at hp ⊢
    exact fun hn => hp (by simp [ψ, hn])
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ρ i).contMDiff.div₀ hsmoothsqrt (fun p => (Real.sqrt_pos.mpr (hσ p)).ne')
  · intro i
    exact (hψsupp i).trans (hρ i)
  · intro i
    exact (isClosed_tsupport (ψ i)).isCompact
  · intro i p
    exact div_nonneg (ρ.nonneg i p) (Real.sqrt_nonneg _)
  · intro p
    calc
      ∑ i, (ψ i p)^2 = (∑ i, (ρ i p)^2) / (Real.sqrt (σ p))^2 := by
        simp only [ψ, div_pow, Finset.sum_div]
      _ = σ p / σ p := by rw [Real.sq_sqrt (hσ p).le]
      _ = 1 := div_self (hσ p).ne'
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open Set Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
theorem exists_finite_smooth_square_partition (U : M → Set M)
    (hU : ∀ p, IsOpen (U p)) (hp : ∀ p, p ∈ U p) :
    ∃ (t : Finset M) (ψ : t → M → ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ U i) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i p, 0 ≤ ψ i p) ∧ (∀ p, ∑ i, (ψ i p)^2 = 1) := by
  classical
  have hc : (univ : Set M) ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, hp p⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU hc
  have hct : (univ : Set M) ⊆ ⋃ i : t, U i := by
    intro p _
    obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hpi⟩
  obtain ⟨ψ,hψ⟩ := exists_smooth_square_partition (E := E) (fun i : t => U i)
    (fun i => hU i) hct
  exact ⟨t,ψ,hψ⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public structure PhasePatch (F : M → Space) (H : Base → PhaseMean.Tensor) (p : M) where
  G : RField 4
  ξ : Fin 3 → Base
  Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ
  O : Set Base
  V : Set M
  smooth : ContDiff ℝ ∞ G
  compact : HasCompactSupport G
  openO : IsOpen O
  centerO : coordinateCenter p ∈ O
  subdomain : O ⊆ coordinateDomain p
  agrees : EqOn G (coordinateMap F p) O
  openV : IsOpen V
  centerV : p ∈ V
  sourceV : V ⊆ (chartAt Plane p).source
  mapsV : ∀ q ∈ V, planeCoordinates (chartAt Plane p q) ∈ O
  decomposition : ∀ A, ∑ i, Q i A • covectorSquare (ξ i) = A
  admissible : ∀ x ∈ O, Function.Injective (fderiv ℝ (coordinateMap F p) x) ∧
    (∀ i, 0 < Q i (H x)) ∧ (∀ i, Good (realSecondTensor (coordinateMap F p) x) (ξ i)) ∧
    (∀ i j, i ≠ j → Good (realSecondTensor (coordinateMap F p) x) (ξ i + ξ j) ∧
      Good (realSecondTensor (coordinateMap F p) x) (ξ i - ξ j))
theorem exists_phasePatch {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (p : M) (hImm : Function.Injective (mfderiv planeModel spaceModel F p))
    (hB : ∃ v w : Base, realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0)
    {H : Base → PhaseMean.Tensor} (hH : ContinuousAt H (coordinateCenter p))
    (hH0 : 0 < H (coordinateCenter p) 0)
    (hHdet : 0 < H (coordinateCenter p) 0 * H (coordinateCenter p) 2 -
      (H (coordinateCenter p) 1)^2) : Nonempty (PhasePatch F H p) := by
  obtain ⟨G,ξ,Q,O,hG,hGc,hO,hpO,hsub,heq,hdec,ha⟩ := actual_local_phase_data_on
    (coordinateDomain_open p) (coordinateMap_smoothOn hF p) (coordinateCenter_mem p)
    hH (coordinateMap_immersion_center hF p hImm) hB hH0 hHdet
  let V : Set M := (chartAt Plane p).source ∩
    (chartAt Plane p) ⁻¹' (planeCoordinates ⁻¹' O)
  refine ⟨⟨G,ξ,Q,O,V,hG,hGc,hO,hpO,hsub,heq,?_,?_,?_,?_,hdec,ha⟩⟩
  · exact (chartAt Plane p).isOpen_inter_preimage (hO.preimage planeCoordinates.continuous)
  · refine ⟨mem_chart_source Plane p, ?_⟩
    simpa [coordinateCenter, planeModel] using hpO
  · exact fun q hq => hq.1
  · exact fun q hq => hq.2
variable [T2Space M] [CompactSpace M]
theorem exists_finite_phase_patches {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (hB : ∀ p, ∃ v w : Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0)
    (H : M → Base → PhaseMean.Tensor)
    (hH : ∀ p, ContinuousAt (H p) (coordinateCenter p))
    (hH0 : ∀ p, 0 < H p (coordinateCenter p) 0)
    (hHdet : ∀ p, 0 < H p (coordinateCenter p) 0 * H p (coordinateCenter p) 2 -
      (H p (coordinateCenter p) 1)^2) :
    ∃ (P : ∀ p, PhasePatch F (H p) p) (t : Finset M) (ψ : t → M → ℝ),
      (∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ (P i).V) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i p, 0 ≤ ψ i p) ∧ (∀ p, ∑ i, (ψ i p)^2 = 1) := by
  classical
  let P : ∀ p, PhasePatch F (H p) p := fun p =>
    Classical.choice (exists_phasePatch hF p (hImm p) (hB p) (hH p) (hH0 p) (hHdet p))
  obtain ⟨t,ψ,hψ⟩ := exists_finite_smooth_square_partition (E := Plane)
    (fun p => (P p).V) (fun p => (P p).openV) (fun p => (P p).centerV)
  exact ⟨P,t,ψ,hψ⟩
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem finite_metric_phase_patches (g : SmoothMetric M) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (hB : ∀ p, ∃ v w : Base,
      realSecondForm (coordinateMap F p) v w (coordinateCenter p) ≠ 0) :
    ∃ (P : ∀ p, PhasePatch F (coordinateMetric g p) p)
        (t : Finset M) (ψ : t → M → ℝ),
      (∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ (P i).V) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i p, 0 ≤ ψ i p) ∧ (∀ p, ∑ i, (ψ i p)^2 = 1) := by
  exact exists_finite_phase_patches hF hImm hB (coordinateMetric g)
    (coordinateMetric_continuousAt_center g)
    (fun p => (coordinateMetric_positive_center g p).1)
    (fun p => (coordinateMetric_positive_center g p).2)
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open Set PhaseGeometry SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
public def chartCoordinates (p : M) : M → Base := planeCoordinates ∘ chartAt Plane p
public def chartSupport (p : M) (ψ : M → ℝ) : Set Base := chartCoordinates p '' tsupport ψ
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
lemma chartCoordinates_continuousOn (p : M) :
    ContinuousOn (chartCoordinates p) (chartAt Plane p).source :=
  planeCoordinates.continuous.comp_continuousOn (chartAt Plane p).continuousOn
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
lemma chartCoordinates_center (p : M) : chartCoordinates p p = coordinateCenter p := by
  simp [chartCoordinates,coordinateCenter,planeModel]
theorem exists_fixed_convex_coordinate_cover :
    ∃ (t : Finset M) (r : t → ℝ) (ψ : t → M → ℝ),
      (∀ i : t, 0 < r i) ∧
      (∀ i : t, Metric.closedBall (coordinateCenter (i : M)) (r i) ⊆ coordinateDomain (i : M)) ∧
      (∀ i : t, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i)) ∧
      (∀ i : t, HasCompactSupport (ψ i)) ∧
      (∀ i : t, tsupport (ψ i) ⊆ (chartAt Plane (i : M)).source) ∧
      (∀ i : t, IsCompact (chartSupport (i : M) (ψ i))) ∧
      (∀ i : t, chartSupport (i : M) (ψ i) ⊆ Metric.ball (coordinateCenter (i : M)) (r i/2)) ∧
      (∀ (i : t) p, 0 ≤ ψ i p) ∧ (∀ p, ∑ i, (ψ i p)^2 = 1) := by
  classical
  have hrad (p : M) : ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (coordinateCenter p) r ⊆ coordinateDomain p := by
    obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (coordinateDomain_open p)
      (coordinateCenter p) (coordinateCenter_mem p)
    refine ⟨R/2,half_pos hR,fun x hx => hball ?_⟩
    exact lt_of_le_of_lt hx (half_lt_self hR)
  choose r hr hdomain using hrad
  let V (p : M) : Set M := (chartAt Plane p).source ∩
    chartCoordinates p ⁻¹' Metric.ball (coordinateCenter p) (r p/2)
  have hV (p : M) : IsOpen (V p) :=
    (chartAt Plane p).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage planeCoordinates.continuous)
  have hpV (p : M) : p ∈ V p := by
    refine ⟨mem_chart_source Plane p,?_⟩
    change dist (chartCoordinates p p) (coordinateCenter p) < r p/2
    rw [chartCoordinates_center,dist_self]
    exact half_pos (hr p)
  obtain ⟨t,ψ,hsmooth,hsupport,hcompact,hnonneg,hsquares⟩ :=
    exists_finite_smooth_square_partition (E := Plane) V hV hpV
  refine ⟨t,fun i => r i,ψ,fun i => hr i,fun i => hdomain i,hsmooth,hcompact,?_,?_,?_,hnonneg,hsquares⟩
  · exact fun i x hx => (hsupport i hx).1
  · intro i
    exact (hcompact i).image_of_continuousOn ((chartCoordinates_continuousOn (i : M)).mono
      (fun x hx => (hsupport i hx).1))
  · intro i x hx
    obtain ⟨q,hq,rfl⟩ := hx
    exact (hsupport i hq).2
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open Set Function Filter PhaseGeometry SmallModes RealModes PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
omit [T2Space M] [CompactSpace M] in
lemma chartCoordinates_smoothOn (p : M) :
    ContMDiffOn planeModel 𝓘(ℝ, SmallModes.Base) ∞ (chartCoordinates p) (chartAt Plane p).source :=
  planeCoordinates.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
public def refinedCutoff (p : M) (ψ : M → ℝ) (s : Finset Index) (h : ℝ) (a : Index) : M → ℝ :=
  fun q => ψ q * normalizedCutoff s h a (chartCoordinates p q)
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
lemma refinedCutoff_tsupport_outer (p : M) (ψ : M → ℝ) (s : Finset Index) (h : ℝ) (a : Index) :
    tsupport (refinedCutoff p ψ s h a) ⊆ tsupport ψ := tsupport_mul_subset_left
omit [T2Space M] [CompactSpace M] in
lemma refinedCutoff_smooth (p : M) {ψ : M → ℝ} (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ)
    (hsource : tsupport ψ ⊆ (chartAt Plane p).source)
    {s : Finset Index} {h : ℝ} (hh : 0 < h)
    (hcover : chartSupport p ψ ⊆ coverRegion s h) (a : Index) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff p ψ s h a) := by
  apply contMDiff_of_tsupport
  intro q hq
  have hqψ := refinedCutoff_tsupport_outer p ψ s h a hq
  have hqc : chartCoordinates p q ∈ coverRegion s h := hcover ⟨q,hqψ,rfl⟩
  have hc := (chartCoordinates_smoothOn p q (hsource hqψ)).contMDiffAt
    ((chartAt Plane p).open_source.mem_nhds (hsource hqψ))
  have hn := (normalizedCutoff_smooth hh (fun x hx => coverRegion_covers s h hx) a
    (chartCoordinates p q) hqc).contDiffAt ((coverRegion_open s h).mem_nhds hqc)
  exact (hψ q).mul (hn.contMDiffAt.comp q hc)
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
lemma refinedCutoff_hasCompactSupport (p : M) (ψ : M → ℝ) (s : Finset Index) (h : ℝ) (a : Index)
    (hψ : HasCompactSupport ψ) : HasCompactSupport (refinedCutoff p ψ s h a) :=
  hψ.of_isClosed_subset (isClosed_tsupport _) (refinedCutoff_tsupport_outer p ψ s h a)
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
lemma refinedCutoff_tsupport_inner (p : M) {ψ : M → ℝ}
    (hsource : tsupport ψ ⊆ (chartAt Plane p).source)
    (s : Finset Index) (h : ℝ) (a : Index) :
    tsupport (refinedCutoff p ψ s h a) ⊆
      (chartCoordinates p) ⁻¹' tsupport (normalizedCutoff s h a) := by
  intro q hq
  have hqψ := refinedCutoff_tsupport_outer p ψ s h a hq
  have hc := (chartCoordinates_continuousOn p q (hsource hqψ)).continuousAt
    ((chartAt Plane p).open_source.mem_nhds (hsource hqψ))
  by_contra hn
  have heq := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc
  have hz : refinedCutoff p ψ s h a =ᶠ[𝓝 q] 0 := by
    filter_upwards [heq] with x hx
    simp only [refinedCutoff,Pi.zero_apply,Function.comp_apply] at hx ⊢
    rw [hx,mul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hq
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
lemma refinedCutoff_squares (p : M) (ψ : M → ℝ) {s : Finset Index} {h : ℝ}
    (hh : 0 < h) (hcover : chartSupport p ψ ⊆ coverRegion s h) (q : M) :
    ∑ a ∈ s, (refinedCutoff p ψ s h a q)^2 = (ψ q)^2 := by
  by_cases hq : ψ q = 0
  · simp [refinedCutoff,hq]
  · have hqc := hcover ⟨q,subset_closure hq,rfl⟩
    have hsum := normalizedCutoff_squares (s := s) (h := h) (x := chartCoordinates p q)
      (zero_lt_one.trans_le (squareSum_ge_one hh (coverRegion_covers s h hqc)))
    simp only [refinedCutoff,mul_pow,← Finset.mul_sum,hsum,mul_one]
omit [T2Space M] [CompactSpace M] in
theorem global_grid_square_partition {ι : Type*} [Fintype ι]
    (p : ι → M) (ψ : ι → M → ℝ) (hsmooth : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsquares : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (s : ι → Finset Index) (h : ℝ) (hh : 0 < h)
    (hcover : ∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) h) :
    (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) h a)) ∧
    (∀ i a, HasCompactSupport (refinedCutoff (p i) (ψ i) (s i) h a)) ∧
    (∀ i a, tsupport (refinedCutoff (p i) (ψ i) (s i) h a) ⊆ tsupport (ψ i) ∩
      chartCoordinates (p i) ⁻¹' tsupport (normalizedCutoff (s i) h a)) ∧
    (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) h a q)^2 = 1) := by
  refine ⟨fun i a => refinedCutoff_smooth (p i) (hsmooth i) (hsource i) hh (hcover i) a,
    fun i a => refinedCutoff_hasCompactSupport (p i) (ψ i) (s i) h a (hcompact i),?_,?_⟩
  · exact fun i a q hq => ⟨refinedCutoff_tsupport_outer (p i) (ψ i) (s i) h a hq,
      refinedCutoff_tsupport_inner (p i) (hsource i) (s i) h a hq⟩
  · intro q
    simp_rw [refinedCutoff_squares _ _ hh (hcover _) q]
    exact hsquares q
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open Set PhaseGeometry SmallModes RealModes PhaseGrid
lemma finite_positive_threshold {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ i, z ≤ v i := by
  classical
  let s : Finset ℝ := insert 1 (Finset.univ.image v)
  have hs : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs,?_,Finset.min'_le s 1 (Finset.mem_insert_self _ _),?_⟩
  · have hm := s.min'_mem hs
    simp only [s,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hm
    rcases hm with he | ⟨i,hi⟩
    · rw [he]; norm_num
    · rw [← hi]; exact hv i
  · intro i
    exact Finset.min'_le s (v i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem exists_manifold_polynomial_square_partition :
    ∃ (t : Finset M) (r : t → ℝ) (ψ : t → M → ℝ),
    ∃ z₀ D : ℝ, ∃ J : ℕ → ℝ,
      0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ (∀ j, 1 ≤ J j) ∧
      (∀ i : t, 0 < r i) ∧
      (∀ i : t, Metric.closedBall (coordinateCenter (i : M)) (r i) ⊆ coordinateDomain (i : M)) ∧
      (∀ i : t, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i)) ∧
      (∀ z : ℝ, 0 < z → z ≤ z₀ → ∃ s : t → Finset Index,
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i : t, chartSupport (i : M) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i : t, coverRegion (s i) (z^6) ⊆ Metric.ball (coordinateCenter (i : M)) (r i)) ∧
        (∀ (i : t) a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (i : M) (ψ i) (s i) (z^6) a)) ∧
        (∀ (i : t) a, HasCompactSupport (refinedCutoff (i : M) (ψ i) (s i) (z^6) a)) ∧
        (∀ (i : t) a, tsupport (refinedCutoff (i : M) (ψ i) (s i) (z^6) a) ⊆ tsupport (ψ i) ∩
          chartCoordinates (i : M) ⁻¹' tsupport (normalizedCutoff (s i) (z^6) a)) ∧
        (∀ (i : t) a j x, x ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) x‖ ≤ J j/z^(6*j)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (i : M) (ψ i) (s i) (z^6) a q)^2 = 1)) := by
  classical
  obtain ⟨t,r,ψ,hr,hdomain,hψ,hcompact,hsource,hK,hKsub,hnonneg,hsquares⟩ :=
    exists_fixed_convex_coordinate_cover (M := M)
  have hlocal (i : t) := compact_polynomial_square_partition (hK i)
    (Metric.isOpen_ball (x := coordinateCenter (i : M)) (ε := r i))
    ((hKsub i).trans (Metric.ball_subset_ball (show r i/2 ≤ r i by linarith [hr i])))
  choose zi Di Ji hzi hzi1 hDi hJi hpart using hlocal
  obtain ⟨z₀,hz₀,hz₀1,hzi0⟩ := finite_positive_threshold zi hzi
  let D : ℝ := 1 + ∑ i, Di i
  let J (j : ℕ) : ℝ := 1 + ∑ i, Ji i j
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ i, Di i := Finset.sum_nonneg (fun i _ => (hDi i).le)
    change 0 < 1 + ∑ i, Di i
    linarith
  have hJ (j : ℕ) : 1 ≤ J j := by
    have hh : 0 ≤ ∑ i, Ji i j := Finset.sum_nonneg (fun i _ => zero_le_one.trans (hJi i j))
    change 1 ≤ 1 + ∑ i, Ji i j
    linarith
  refine ⟨t,r,ψ,z₀,D,J,hz₀,hz₀1,hD,hJ,hr,hdomain,hψ,?_⟩
  intro z hz hzsmall
  have hd (i : t) := hpart i z hz (hzsmall.trans (hzi0 i))
  choose s hcard hopen hinner houter hsub hsmooth hderiv hsum hsupp using hd
  obtain ⟨hsm,hcomp,hsp,hsq⟩ := global_grid_square_partition (fun i : t => (i : M)) ψ
    hψ hsource hcompact hsquares s (z^6) (pow_pos hz _) hinner
  refine ⟨s,?_,hinner,houter,hsm,hcomp,hsp,?_,hsq⟩
  · calc
      (∑ i, ((s i).card : ℝ)) ≤ ∑ i, Di i / z^12 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = (∑ i, Di i)/z^12 := (Finset.sum_div _ _ _).symm
      _ ≤ D/z^12 := div_le_div_of_nonneg_right (by dsimp [D]; linarith) (pow_pos hz _).le
  · intro i a j x hx
    apply (hderiv i a j x hx).trans
    apply div_le_div_of_nonneg_right _ (pow_pos hz _).le
    have hi : Ji i j ≤ ∑ k, Ji k j := Finset.single_le_sum
      (fun k _ => zero_le_one.trans (hJi k j)) (Finset.mem_univ i)
    change Ji i j ≤ 1 + ∑ k, Ji k j
    linarith
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
lemma coordDeriv_comp_smooth {n : ℕ} {F : RField n} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (w p : Base) :
    coordDeriv w (F ∘ φ) p = fderiv ℝ F (φ p) (coordDeriv w φ p) := by
  simp only [coordDeriv,fderiv_comp p (hF.differentiable (by simp) _) (hφ.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
lemma second_coordDeriv_comp_smooth {n : ℕ} {F : RField n} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (v w p : Base) :
    coordDeriv v (coordDeriv w (F ∘ φ)) p =
      coordDeriv (fderiv ℝ φ p v) (coordDeriv (fderiv ℝ φ p w) F) (φ p) +
      fderiv ℝ F (φ p) (coordDeriv v (coordDeriv w φ) p) := by
  have hDF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  have hD1 := ((hDF.differentiable (by simp)) (φ p)).hasFDerivAt.comp p
    ((hφ.differentiable (by simp)) p).hasFDerivAt
  have hD2 := ((contDiffAt_coordDeriv (p := p) hφ.contDiffAt w).differentiableAt (by simp)).hasFDerivAt
  have hp := hD1.clm_apply hD2
  have he : (fun q => (fderiv ℝ F ∘ φ) q (coordDeriv w φ q)) = coordDeriv w (F ∘ φ) := by
    funext q
    exact (coordDeriv_comp_smooth hF hφ w q).symm
  rw [he] at hp
  have heval := congrArg (fun L => L v) hp.fderiv
  rw [real_second_coordDeriv ((hDF.differentiable (by simp)) (φ p))]
  simpa only [coordDeriv,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,add_comm] using heval
lemma realNormalPart_fderiv {F : RField 4} (p v : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    realNormalPart (coordDeriv dx F p) (coordDeriv dy F p) (fderiv ℝ F p v) = 0 := by
  change realNormalPart (coordDeriv dx F p) (coordDeriv dy F p) (coordDeriv v F p) = 0
  conv_lhs => arg 3; rw [coordDeriv_eq_basis F v p]
  have hl := realNormalPart_linear (coordDeriv dx F p) (coordDeriv dy F p)
  rw [hl.map_add,hl.map_smul,hl.map_smul,realNormalPart_self_left _ _ hD,
    realNormalPart_self_right _ _ hD,smul_zero,smul_zero,add_zero]
lemma realSecondForm_comp_smooth {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (v w p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : (fderiv ℝ φ p dx).1*(fderiv ℝ φ p dy).2-
      (fderiv ℝ φ p dx).2*(fderiv ℝ φ p dy).1 ≠ 0) :
    realSecondForm (F ∘ φ) v w p =
      realSecondForm F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p) := by
  unfold realSecondForm
  rw [coordDeriv_comp_smooth hF hφ,coordDeriv_comp_smooth hF hφ,
    second_coordDeriv_comp_smooth hF hφ]
  change realNormalPart (coordDeriv (fderiv ℝ φ p dx) F (φ p))
    (coordDeriv (fderiv ℝ φ p dy) F (φ p)) _ = _
  rw [coordDeriv_eq_basis F (fderiv ℝ φ p dx),coordDeriv_eq_basis F (fderiv ℝ φ p dy),
    realNormalPart_change_basis _ _ _ _ _ _ _ hD hdet]
  rw [(realNormalPart_linear _ _).map_add,realNormalPart_fderiv _ _ hD,add_zero]
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
public def coordDet (A : Base →L[ℝ] Base) : ℝ :=
  (A dx).1*(A dy).2-(A dx).2*(A dy).1
public def pullCovector (A : Base →L[ℝ] Base) (ξ : Base) : Base :=
  (ξ.1*(A dx).1+ξ.2*(A dx).2,ξ.1*(A dy).1+ξ.2*(A dy).2)
lemma linear_apply_basis (A : Base →L[ℝ] Base) (v : Base) :
    A v = v.1 • A dx + v.2 • A dy := by
  calc A v = A (v.1 • dx + v.2 • dy) := congrArg A (base_eq_basis v)
       _ = _ := by simp
lemma rotated_pullCovector (A : Base →L[ℝ] Base) (ξ : Base) :
    A (-(pullCovector A ξ).2,(pullCovector A ξ).1) = coordDet A • (-ξ.2,ξ.1) := by
  rw [linear_apply_basis]
  ext <;> simp [pullCovector,coordDet,Prod.smul_mk] <;> ring
lemma phase_length_comp_smooth {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (ξ p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) :
    secondQuadratic (realSecondTensor (F ∘ φ) p)
      (-(pullCovector (fderiv ℝ φ p) ξ).2,(pullCovector (fderiv ℝ φ p) ξ).1) =
      (coordDet (fderiv ℝ φ p))^2 •
        secondQuadratic (realSecondTensor F (φ p)) (-ξ.2,ξ.1) := by
  rw [← realSecondForm_quadratic (hF.comp hφ),realSecondForm_comp_smooth hF hφ _ _ _ hD hdet,
    rotated_pullCovector,realSecondForm_quadratic hF,secondQuadratic_smul]
lemma norm_phase_length_comp_smooth {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (ξ p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) :
    ‖secondQuadratic (realSecondTensor (F ∘ φ) p)
      (-(pullCovector (fderiv ℝ φ p) ξ).2,(pullCovector (fderiv ℝ φ p) ξ).1)‖ =
      (coordDet (fderiv ℝ φ p))^2 *
        ‖secondQuadratic (realSecondTensor F (φ p)) (-ξ.2,ξ.1)‖ := by
  rw [phase_length_comp_smooth hF hφ ξ p hD hdet,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
lemma norm_realSecondForm_le {F : RField 4} (hF : ContDiff ℝ ∞ F) (v w p : Base) :
    ‖realSecondForm F v w p‖ ≤ 4*‖realSecondTensor F p‖*‖v‖*‖w‖ := by
  have h11 : |v.1*w.1| ≤ ‖v‖*‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_fst_le v) (by simpa using norm_fst_le w)
      (abs_nonneg _) (norm_nonneg _)
  have h22 : |v.2*w.2| ≤ ‖v‖*‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_snd_le v) (by simpa using norm_snd_le w)
      (abs_nonneg _) (norm_nonneg _)
  have h12 : |v.1*w.2+v.2*w.1| ≤ 2*‖v‖*‖w‖ := by
    have ha : |v.1*w.2| ≤ ‖v‖*‖w‖ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_fst_le v) (by simpa using norm_snd_le w)
        (abs_nonneg _) (norm_nonneg _)
    have hb : |v.2*w.1| ≤ ‖v‖*‖w‖ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_snd_le v) (by simpa using norm_fst_le w)
        (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (v.1*w.2) (v.2*w.1)]
  rw [realSecondForm_bilinear hF]
  calc
    _ ≤ (‖(v.1*w.1) • realSecondTensor F p 0‖+
        ‖(v.1*w.2+v.2*w.1) • realSecondTensor F p 1‖)+
        ‖(v.2*w.2) • realSecondTensor F p 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖v‖*‖w‖*‖realSecondTensor F p‖+
        (2*‖v‖*‖w‖)*‖realSecondTensor F p‖)+‖v‖*‖w‖*‖realSecondTensor F p‖ := by
      simp only [norm_smul,Real.norm_eq_abs]
      gcongr
      · exact norm_le_pi_norm _ 0
      · exact norm_le_pi_norm _ 1
      · exact norm_le_pi_norm _ 2
    _ = _ := by ring
lemma norm_realSecondTensor_comp_smooth {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) :
    ‖realSecondTensor (F ∘ φ) p‖ ≤
      4*‖realSecondTensor F (φ p)‖*‖fderiv ℝ φ p‖^2 := by
  have hbound (v : Base) (hv : ‖v‖ = 1) : ‖fderiv ℝ φ p v‖ ≤ ‖fderiv ℝ φ p‖ := by
    simpa only [hv,mul_one] using (fderiv ℝ φ p).le_opNorm v
  have hx : ‖dx‖ = 1 := by simp [dx,Prod.norm_def]
  have hy : ‖dy‖ = 1 := by simp [dy,Prod.norm_def]
  have hb (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖realSecondForm (F ∘ φ) v w p‖ ≤ 4*‖realSecondTensor F (φ p)‖*‖fderiv ℝ φ p‖^2 := by
    rw [realSecondForm_comp_smooth hF hφ _ _ _ hD hdet]
    calc
      _ ≤ 4*‖realSecondTensor F (φ p)‖*‖fderiv ℝ φ p v‖*‖fderiv ℝ φ p w‖ :=
        norm_realSecondForm_le hF _ _ _
      _ ≤ 4*‖realSecondTensor F (φ p)‖*‖fderiv ℝ φ p‖*‖fderiv ℝ φ p‖ := by
        gcongr
        · exact hbound v hv
        · exact hbound w hw
      _ = _ := by ring
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact hb dx dx hx hx
  · exact hb dx dy hx hy
  · exact hb dy dy hy hy
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry Set Filter
lemma coordDet_comp (A B : Base →L[ℝ] Base) :
    coordDet (A.comp B) = coordDet A * coordDet B := by
  simp only [coordDet,ContinuousLinearMap.comp_apply]
  rw [linear_apply_basis A (B dx),linear_apply_basis A (B dy)]
  simp
  ring
lemma coordDet_id : coordDet (ContinuousLinearMap.id ℝ Base) = 1 := by
  simp [coordDet,dx,dy]
lemma continuous_coordDet : Continuous coordDet := by
  unfold coordDet
  fun_prop
lemma coordDet_fderiv_ne_zero_of_local_inverse {φ ψ : Base → Base} {U V : Set Base}
    (hU : IsOpen U) (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ U)
    (hψ : ContDiffOn ℝ ∞ ψ V) (hmap : MapsTo φ U V)
    (hinv : EqOn (ψ ∘ φ) id U) {p : Base} (hp : p ∈ U) :
    coordDet (fderiv ℝ φ p) ≠ 0 := by
  have hφp := ((hφ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hψp := ((hψ (φ p) (hmap hp)).contDiffAt (hV.mem_nhds (hmap hp))).differentiableAt (by simp)
  have he : ψ ∘ φ =ᶠ[𝓝 p] id := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hinv hq
  have hcomp : (fderiv ℝ ψ (φ p)).comp (fderiv ℝ φ p) = ContinuousLinearMap.id ℝ Base := by
    rw [← fderiv_comp p hψp hφp,he.fderiv_eq,fderiv_id]
  have hdet := congrArg coordDet hcomp
  rw [coordDet_comp,coordDet_id] at hdet
  intro hz
  simp [hz] at hdet
theorem compact_chart_jacobian_bounds {φ ψ : Base → Base} {U V K : Set Base}
    (hU : IsOpen U) (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ U)
    (hψ : ContDiffOn ℝ ∞ ψ V) (hmap : MapsTo φ U V)
    (hinv : EqOn (ψ ∘ φ) id U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ p ∈ K, d ≤ |coordDet (fderiv ℝ φ p)| ∧ ‖fderiv ℝ φ p‖ ≤ C := by
  have hD : ContinuousOn (fderiv ℝ φ) K :=
    (hφ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU
  have hd : ContinuousOn (fun p => |coordDet (fderiv ℝ φ p)|) K :=
    (continuous_coordDet.comp_continuousOn hD).abs
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hD
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hm⟩ := hK.exists_isMinOn hn hd
    refine ⟨|coordDet (fderiv ℝ φ p)|,|C|+1,abs_pos.mpr ?_,by positivity,?_⟩
    · exact coordDet_fderiv_ne_zero_of_local_inverse hU hV hφ hψ hmap hinv (hKU hp)
    · intro q hq
      exact ⟨hm hq,(hC q hq).trans (by linarith [le_abs_self C])⟩
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun p hp => False.elim (hn ⟨p,hp⟩)⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def coordinateChart (p : M) : OpenPartialHomeomorph M SmallModes.Base :=
  (chartAt Plane p).trans planeCoordinates.toHomeomorph.toOpenPartialHomeomorph
lemma coordinateChart_source (p : M) :
    (coordinateChart p).source = (chartAt Plane p).source := by
  simp [coordinateChart]
lemma coordinateChart_apply (p q : M) : coordinateChart p q = chartCoordinates p q := rfl
lemma coordinateChart_symm_apply (p : M) (x : SmallModes.Base) :
    (coordinateChart p).symm x = coordinateInverse p x := by
  simp [coordinateChart,coordinateInverse,planeModel]
lemma coordinateChart_target (p : M) :
    (coordinateChart p).target = coordinateDomain p := by
  simp [coordinateChart,coordinateDomain,planeModel]
variable [IsManifold planeModel ∞ M]
lemma coordinateChart_smoothOn (p : M) :
    ContMDiffOn planeModel 𝓘(ℝ,SmallModes.Base) ∞ (coordinateChart p) (coordinateChart p).source := by
  rw [coordinateChart_source]
  exact planeCoordinates.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
lemma coordinateChart_symm_smoothOn (p : M) :
    ContMDiffOn 𝓘(ℝ,SmallModes.Base) planeModel ∞ (coordinateChart p).symm (coordinateChart p).target := by
  have he : ((coordinateChart p).symm : SmallModes.Base → M) = coordinateInverse p := by
    funext x; exact coordinateChart_symm_apply p x
  rw [he,coordinateChart_target]
  exact coordinateInverse_smoothOn p
public def coordinateTransition (q p : M) : OpenPartialHomeomorph SmallModes.Base SmallModes.Base :=
  (coordinateChart p).symm.trans (coordinateChart q)
lemma coordinateTransition_smoothOn (q p : M) :
    ContDiffOn ℝ ∞ (coordinateTransition q p) (coordinateTransition q p).source := by
  apply ContMDiffOn.contDiffOn
  exact (coordinateChart_smoothOn q).comp
    ((coordinateChart_symm_smoothOn p).mono (fun x hx => hx.1)) (fun x hx => hx.2)
omit [IsManifold planeModel ∞ M] in
lemma coordinateTransition_symm (q p : M) :
    (coordinateTransition q p).symm = coordinateTransition p q := by
  simp [coordinateTransition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
lemma coordinateTransition_symm_smoothOn (q p : M) :
    ContDiffOn ℝ ∞ (coordinateTransition q p).symm (coordinateTransition q p).target := by
  have h := coordinateTransition_smoothOn p q
  rw [← coordinateTransition_symm q p] at h
  exact h
theorem coordinateTransition_compact_bounds (q p : M) {K : Set SmallModes.Base}
    (hK : IsCompact K) (hKs : K ⊆ (coordinateTransition q p).source) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ x ∈ K, d ≤ |coordDet (fderiv ℝ (coordinateTransition q p) x)| ∧
        ‖fderiv ℝ (coordinateTransition q p) x‖ ≤ C := by
  let e := coordinateTransition q p
  exact compact_chart_jacobian_bounds e.open_source e.open_target
    (coordinateTransition_smoothOn q p) (coordinateTransition_symm_smoothOn q p)
    e.mapsTo (fun x hx => e.left_inv hx) hK hKs
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
lemma norm_iteratedFDeriv_exp_real (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j Complex.exp z‖ = ‖Complex.exp z‖ := by
  have h : ContDiffAt ℂ (j : ℕ∞ω) Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  simp only [Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
lemma norm_unitMode (τ : ℝ) (p : Base) : ‖unitMode τ p‖ = 1 := by
  have he : Complex.I / (τ : ℂ) * (p.1 : ℂ) = ((p.1 / τ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold unitMode
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I (p.1 / τ)
lemma contDiff_unitMode (τ : ℝ) : ContDiff ℝ ∞ (unitMode τ) := by
  have hL : ContDiff ℝ ∞ (fun p : Base => (Complex.I / (τ : ℂ)) * (p.1 : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff
  exact hL.cexp
lemma weighted_unitMode {U : Set Base} (hU : IsOpen U) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    WeightedBound U τ m 1 (unitMode τ) := by
  let L : Base →L[ℝ] ℂ := (Complex.I / (τ : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hL : ‖L‖ ≤ τ⁻¹ := by
    apply L.opNorm_le_bound (inv_nonneg.mpr hτ.le)
    intro p
    change ‖Complex.I / (τ : ℂ) * (p.1 : ℂ)‖ ≤ _
    simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hτ.le,
      one_div]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (inv_nonneg.mpr hτ.le)
  intro j hj p hp
  rw [iteratedFDerivWithin_of_isOpen j hU hp]
  have he : unitMode τ = Complex.exp ∘ L := rfl
  rw [he, L.iteratedFDeriv_comp_right (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)) p
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
  have hh := (iteratedFDeriv ℝ j Complex.exp (L p)).norm_compContinuousLinearMap_le
    (fun _ : Fin j => L)
  have hnorm : ‖iteratedFDeriv ℝ j Complex.exp (L p)‖ = 1 := by
    rw [norm_iteratedFDeriv_exp_real]
    exact norm_unitMode τ p
  rw [hnorm] at hh
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul] at hh
  calc
    _ ≤ τ ^ j * ‖L‖ ^ j := mul_le_mul_of_nonneg_left hh (pow_nonneg hτ.le _)
    _ ≤ τ ^ j * (τ⁻¹) ^ j := by gcongr
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ.ne', one_pow]
lemma contDiffOn_oscillate {n : ℕ} {U : Set Base} {Z : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (τ : ℝ) : ContDiffOn ℝ ∞ (oscillate τ Z) U :=
  (contDiff_unitMode τ).contDiffOn.smul hZ
lemma weighted_oscillate {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {τ s C : ℝ} {m : ℕ} {Z : Field n} (hτ : 0 < τ) (hτs : τ ≤ s)
    (hC : 0 ≤ C) (hZ : ContDiffOn ℝ ∞ Z U) (hb : WeightedBound U s m C Z) :
    WeightedBound U τ m (2 ^ m * C) (oscillate τ Z) := by
  have hs : 0 ≤ s := hτ.le.trans hτs
  have hz := hb.shrink_scale hτ.le hτs
  apply WeightedBound.pi hU.uniqueDiffOn hτ (by positivity)
  · intro i
    exact contDiffOn_pi.mp (contDiffOn_oscillate hZ τ) i
  · intro i
    have hh := (weighted_unitMode hU hτ m).mul hU.uniqueDiffOn hτ.le (by norm_num) hC
      (contDiff_unitMode τ).contDiffOn (contDiffOn_pi.mp hZ i)
      (hz.component hU.uniqueDiffOn hτ.le hC hZ i)
    simpa only [mul_one, oscillate, Pi.smul_apply, smul_eq_mul] using hh
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.WeightedEstimates
public def forcedModeConstant (n m : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => initialConstant n m K
  | q + 1 => forcedModeConstant n m K q +
      initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1)
lemma forcedModeConstant_nonneg (n m q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ forcedModeConstant n m K q := by
  induction q with
  | zero => exact initialConstant_nonneg _ _ hK
  | succ q ih => exact add_nonneg ih (mul_nonneg (initialConstant_nonneg _ _ hK)
      (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _))
theorem weighted_modeApprox {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {G V : Field n} (hG : ContDiff ℝ ∞ G) {U : Set Base} (h : ModeDomain G U)
    {s K C : ℝ} {f : Tensor} (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hf : ContDiffOn ℝ ∞ f U)
    (hVsm : ContDiffOn ℝ ∞ V U)
    (hX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0)
    (hY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0)
    (hV : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0) (q m : ℕ)
    (hc : ReconstructionCoefficientBound G U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 1) C f)
    (hbV : WeightedBound U s (m + q + 1) C V) :
    WeightedBound U s m (forcedModeConstant n m K q * C)
      (modeApprox τ G V f q) := by
  induction q with
  | zero =>
    simpa only [Nat.add_zero, forcedModeConstant, modeApprox] using
      weighted_initialAmplitude hτ h hs hτs hs1 hK hC hc hf hVsm hb hbV
  | succ q ih =>
    have hi := ih (hc.mono_order (by omega)) (hb.mono_order (by omega))
      (hbV.mono_order (by omega))
    have hm : m + 1 + q + 1 = m + (q + 1) + 1 := by omega
    have hce : ReconstructionCoefficientBound G U s (m + 1 + q + 1) K := hm ▸ hc
    have hbe : WeightedBound U s (m + 1 + q + 1) C f := hm ▸ hb
    have hbVe : WeightedBound U s (m + 1 + q + 1) C V := hm ▸ hbV
    have hr := weighted_residual_modeApprox hτ hG h hs hs1 hK hC hf hVsm
      hX hY hV q (m + 1) hce.toFullModeCoefficientBound hbe hbVe
    have hrsm := contDiffOn_residual τ h (contDiffOn_modeApprox τ h hVsm hf q) hf
    have hn : 0 ≤ fullErrorConstant n (m + 1 + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C :=
      mul_nonneg (mul_nonneg (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _)
        (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
    have hp := weighted_initialAmplitude hτ h hs hτs hs1 hK hn
      (hc.mono_order (by omega)) hrsm (V := fun _ => 0) contDiffOn_const hr
      ((weightedBound_zero U s (m + 1)).mono_const hn)
    have hp' : WeightedBound U s m
        (initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * C)
        (zeroParametrix τ G (residual τ G f (modeApprox τ G V f q))) := by
      apply hp.mono_const
      have hpow : (τ / s) ^ (q + 1) ≤ 1 := pow_le_one₀ (div_nonneg hτ.le hs.le)
        ((div_le_one hs).2 hτs)
      calc
        _ = (initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s) ^ (q + 1) := by ring
        _ ≤ _ := mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (initialConstant_nonneg _ _ hK)
            (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _)) hC) hpow
    have hpSm := contDiffOn_initialAmplitude τ h (V := fun _ => 0) contDiffOn_const hrsm
    have hh := hi.sub h.isOpen.uniqueDiffOn hs.le
      (contDiffOn_modeApprox τ h hVsm hf q) hpSm hp'
    have he : forcedModeConstant n m K q * C +
        initialConstant n m K * fullErrorConstant n (m + 1 + q) K ^ (q + 1) * C =
        forcedModeConstant n m K (q + 1) * C := by
      simp only [forcedModeConstant]; ring
    rw [he] at hh
    exact hh
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (realPartCLM)
lemma norm_realPartCLM_le (n : ℕ) : ‖realPartCLM n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 fun i =>
    ((Complex.abs_re_le_norm (Z i)).trans (norm_le_pi_norm Z i))
public def realOsc (τ : ℝ) {n : ℕ} (Z : Field n) : RField n :=
  fun p => QuadraticMean.realPart (oscillate τ Z p)
lemma realOsc_eq_displacement (τ : ℝ) {n : ℕ} (Z : Field n) :
    realOsc τ Z = ClosedSurfaceR4.QuadraticMean.displacement τ Prod.fst Z := by
  funext p
  unfold realOsc ClosedSurfaceR4.QuadraticMean.displacement
    ClosedSurfaceR4.QuadraticMean.realMode oscillate
  congr 2
  simp only [unitMode, ClosedSurfaceR4.QuadraticMean.phase, Complex.ofReal_div]
  congr 1
  ring
lemma contDiffOn_realOsc {n : ℕ} {U : Set Base} {Z : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (τ : ℝ) : ContDiffOn ℝ ∞ (realOsc τ Z) U :=
  (realPartCLM n).contDiff.comp_contDiffOn (contDiffOn_oscillate hZ τ)
lemma weighted_realPart {n : ℕ} {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} {Z : Field n} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hZ : ContDiffOn ℝ ∞ Z U) (hb : WeightedBound U s m C Z) :
    WeightedBound U s m C (fun p => QuadraticMean.realPart (Z p)) := by
  have hh := hb.linear hU hs hZ (realPartCLM n)
  exact hh.mono_const (mul_le_of_le_one_left hC (norm_realPartCLM_le n))
lemma weighted_realOsc {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {τ s C : ℝ} {m : ℕ} {Z : Field n} (hτ : 0 < τ) (hτs : τ ≤ s)
    (hC : 0 ≤ C) (hZ : ContDiffOn ℝ ∞ Z U) (hb : WeightedBound U s m C Z) :
    WeightedBound U τ m (2 ^ m * C) (realOsc τ Z) :=
  weighted_realPart hU.uniqueDiffOn hτ.le (mul_nonneg (by positivity) hC)
    (contDiffOn_oscillate hZ τ) (weighted_oscillate hU hτ hτs hC hZ hb)
lemma coordDeriv_realPart {n : ℕ} {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (v : Base) :
    coordDeriv v (fun q => QuadraticMean.realPart (Z q)) p = QuadraticMean.realPart (coordDeriv v Z p) := by
  exact congrArg (fun A : Base →L[ℝ] RVec n => A v)
    (((realPartCLM n).hasFDerivAt.comp p hZ.hasFDerivAt).fderiv)
lemma complexify_dot_realPart {n : ℕ} (X : RVec n) (Z : Ambient n) :
    (complexify X ⬝ᵥ Z).re = X ⬝ᵥ QuadraticMean.realPart Z := by
  simp [dotProduct, QuadraticMean.realPart, Complex.mul_re]
public def realMetric {n : ℕ} (F : RField n) (v w p : Base) : ℝ :=
  coordDeriv v F p ⬝ᵥ coordDeriv w F p
public def realLinearized {n : ℕ} (F U : RField n) (v w p : Base) : ℝ :=
  coordDeriv v F p ⬝ᵥ coordDeriv w U p + coordDeriv w F p ⬝ᵥ coordDeriv v U p
lemma realMetric_add {n : ℕ} {F U : RField n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hU : DifferentiableAt ℝ U p) (v w : Base) :
    realMetric (fun q => F q + U q) v w p =
      realMetric F v w p + realLinearized F U v w p + realMetric U v w p := by
  unfold realMetric realLinearized
  rw [partial_add hF hU v, partial_add hF hU w]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (coordDeriv v U p)]
  ring
lemma realLinearized_realPart {n : ℕ} {F : RField n} {Z : Field n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    realLinearized F (fun q => QuadraticMean.realPart (Z q)) v w p =
      (linearizedMetric (fun q => complexify (F q)) Z v w p).re := by
  simp only [realLinearized, linearizedMetric, coordDeriv_realPart hZ,
    coordDeriv_complexify hF, Complex.add_re, complexify_dot_realPart]
lemma realLinearized_realOsc {n : ℕ} {F : RField n} {Z : Field n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) (v w : Base) :
    realLinearized F (realOsc τ Z) v w p =
      (unitMode τ p * conjugatedMetric τ (fun q => complexify (F q)) Z v w p).re := by
  have hO : DifferentiableAt ℝ (oscillate τ Z) p := by
    unfold oscillate
    exact (unitMode_hasFDerivAt τ p).differentiableAt.smul hZ
  unfold realOsc
  rw [realLinearized_realPart hF hO, linearizedMetric_oscillate τ hZ]
public def realMetricTensor {n : ℕ} (F : RField n) : Base → Fin 3 → ℝ :=
  fun p => ![realMetric F dx dx p, realMetric F dx dy p, realMetric F dy dy p]
public def realLinearizedTensor {n : ℕ} (F U : RField n) : Base → Fin 3 → ℝ :=
  fun p => ![realLinearized F U dx dx p, realLinearized F U dx dy p,
    realLinearized F U dy dy p]
lemma realLinearized_residual {n : ℕ} {F : RField n} {Z : Field n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) (f : Tensor) :
    realLinearizedTensor F (realOsc τ Z) p - realOsc τ f p =
      realOsc τ (SmallModes.residual τ (fun q => complexify (F q)) f Z) p := by
  ext i
  fin_cases i <;>
    simp [realLinearizedTensor, realLinearized_realOsc hF hZ, realOsc, QuadraticMean.realPart,
      oscillate, SmallModes.residual, conjugatedD, tensorOf, mul_sub, Matrix.vecHead, Matrix.vecTail]
theorem real_finite_forced_mode {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F)
    {U : Set Base} (h : ModeDomain (fun p => complexify (F p)) U)
    {τ s K C : ℝ} {f : SmallModes.Tensor} (hτ : 0 < τ) (hs : 0 < s)
    (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 1) C f) :
    let Z := modeApprox τ (fun p => complexify (F p)) (fun _ => 0) f q
    ContDiffOn ℝ ∞ (realOsc τ Z) U ∧
    WeightedBound U τ m (2 ^ m * (forcedModeConstant n m K q * C)) (realOsc τ Z) ∧
    WeightedBound U τ m
      (2 ^ m * (fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C))
      (fun p => realLinearizedTensor F (realOsc τ Z) p - realOsc τ f p) := by
  dsimp only
  have hm := contDiffOn_modeApprox τ h (V := fun _ => 0) contDiffOn_const hf q
  have hz : WeightedBound U s (m + q + 1) C (fun _ : Base => (0 : Ambient n)) :=
    (weightedBound_zero U s _).mono_const hC
  have hX : ∀ p ∈ U, coordDeriv dx (fun p => complexify (F p)) p ⬝ᵥ (0 : Ambient n) = 0 := by
    intro p hp; simp
  have hY : ∀ p ∈ U, coordDeriv dy (fun p => complexify (F p)) p ⬝ᵥ (0 : Ambient n) = 0 := by
    intro p hp; simp
  have hV : ∀ p ∈ U, goodSecond (fun p => complexify (F p)) p ⬝ᵥ (0 : Ambient n) = 0 := by
    intro p hp; simp
  have ha := weighted_modeApprox hτ (contDiff_complexify hF) h hs hτs hs1 hK hC
    hf (V := fun _ => 0) contDiffOn_const hX hY hV q m hc hb hz
  have hr := weighted_residual_modeApprox hτ (contDiff_complexify hF) h hs hs1 hK hC
    hf (V := fun _ => 0) contDiffOn_const hX hY hV q m hc.toFullModeCoefficientBound hb hz
  refine ⟨contDiffOn_realOsc hm τ, weighted_realOsc h.isOpen hτ hτs
    (mul_nonneg (forcedModeConstant_nonneg n m q hK) hC) hm ha, ?_⟩
  have hsmooth := contDiffOn_residual τ h hm hf
  have hn : 0 ≤ fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C :=
    mul_nonneg (mul_nonneg (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _)
      (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
  have hr' := weighted_realOsc h.isOpen hτ hτs hn hsmooth hr
  apply hr'.congr
  intro p hp
  exact realLinearized_residual (hF.differentiable (by simp) p)
    (((hm p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp)) τ f
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.WeightedEstimates
lemma WeightedBound.enlarge_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {s C : ℝ} {m : ℕ} {f : E → F}
    (h : WeightedBound U s m C f) (hC : 0 ≤ C) {c : ℝ} (hc : 1 ≤ c) :
    WeightedBound U (c * s) m (c ^ m * C) f := by
  intro j hj p hp
  calc
    _ = c ^ j * (s ^ j * ‖iteratedFDerivWithin ℝ j f U p‖) := by rw [mul_pow]; ring
    _ ≤ c ^ j * C := mul_le_mul_of_nonneg_left (h j hj p hp) (pow_nonneg (by linarith) _)
    _ ≤ c ^ m * C := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hj) hC
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.PhaseMean (firstDirection secondDirection)
lemma realMetricTensor_apply {n : ℕ} (F : RField n) (p : Base) (i : Fin 3) :
    realMetricTensor F p i = realMetric F (firstDirection i) (secondDirection i) p := by
  fin_cases i <;> rfl
lemma realLinearizedTensor_apply {n : ℕ} (F U : RField n) (p : Base) (i : Fin 3) :
    realLinearizedTensor F U p i = realLinearized F U (firstDirection i) (secondDirection i) p := by
  fin_cases i <;> rfl
public def zeroTensor {n : ℕ} (τ : ℝ) (Z : Field n) : Base → Fin 3 → ℝ :=
  fun p i => QuadraticMean.zeroPair (gradientAmplitude τ Z (firstDirection i) p)
    (gradientAmplitude τ Z (secondDirection i) p)
public def doubleTensor {n : ℕ} (τ : ℝ) (Z : Field n) : SmallModes.Tensor :=
  fun p i => (gradientAmplitude τ Z (firstDirection i) p ⬝ᵥ
    gradientAmplitude τ Z (secondDirection i) p) / 2
lemma coordDeriv_realOsc {n : ℕ} {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) (v : Base) :
    coordDeriv v (realOsc τ Z) p = QuadraticMean.realMode (p.1 / τ)
      (gradientAmplitude τ Z v p) := by
  rw [realOsc_eq_displacement]
  exact (QuadraticMean.derivative_displacement differentiableAt_fst hZ τ v).trans
    (congrArg (QuadraticMean.realMode (p.1 / τ)) (gradientAmplitude_eq τ Z v p).symm)
lemma unitMode_half (τ : ℝ) (p : Base) :
    unitMode (τ / 2) p = QuadraticMean.phase (2 * (p.1 / τ)) := by
  simp only [unitMode, QuadraticMean.phase, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div]
  congr 1
  by_cases ht : τ = 0
  · simp [ht]
  · have ht' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    field_simp
lemma realMetric_realOsc {n : ℕ} {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) :
    realMetricTensor (realOsc τ Z) p = zeroTensor τ Z p + realOsc (τ / 2) (doubleTensor τ Z) p := by
  ext i
  rw [realMetricTensor_apply, realMetric, coordDeriv_realOsc hZ, coordDeriv_realOsc hZ,
    QuadraticMean.realMode_self_phase]
  simp only [Pi.add_apply, zeroTensor, QuadraticMean.zeroPair, realOsc, QuadraticMean.realPart,
    oscillate, Pi.smul_apply, smul_eq_mul, doubleTensor, unitMode_half]
  rw [← mul_div_assoc (QuadraticMean.phase (2 * (p.1 / τ)))
    (gradientAmplitude τ Z (firstDirection i) p ⬝ᵥ gradientAmplitude τ Z (secondDirection i) p)
    (2 : ℂ), Complex.div_ofNat_re]
lemma contDiffOn_doubleTensor {n : ℕ} {U : Set Base} (hU : IsOpen U) {Z : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (τ : ℝ) : ContDiffOn ℝ ∞ (doubleTensor τ Z) U := by
  apply contDiffOn_pi.mpr
  intro i
  have ha := contDiffOn_gradientAmplitude hU hZ τ (firstDirection i)
  have hb := contDiffOn_gradientAmplitude hU hZ τ (secondDirection i)
  change ContDiffOn ℝ ∞ (fun p => (∑ j, gradientAmplitude τ Z (firstDirection i) p j *
    gradientAmplitude τ Z (secondDirection i) p j) / 2) U
  exact (ContDiffOn.sum fun j _ => (contDiffOn_pi.mp ha j).mul (contDiffOn_pi.mp hb j)).div_const 2
lemma weighted_gradientAmplitude {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {Z : Field n} {τ s C : ℝ} {m : ℕ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s)
    (hC : 0 ≤ C) (hZ : ContDiffOn ℝ ∞ Z U) (hb : WeightedBound U s (m + 1) C Z)
    (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m (2 * C / τ) (gradientAmplitude τ Z v) := by
  have hd := hb.directional hU hs hZ v
  have hd' : WeightedBound U s m (C / τ) (coordDeriv v Z) := by
    apply hd.mono_const
    calc
      _ ≤ C / s := by simpa using mul_le_of_le_one_left (div_nonneg hC hs.le) hv
      _ ≤ C / τ := div_le_div_of_nonneg_left hC hτ hτs
  have hz := (hb.mono_order (show m ≤ m + 1 by omega)).complex_smul_pi
    hU.uniqueDiffOn hs hC hZ (Complex.I / (τ : ℂ) * (v.1 : ℂ))
  have hn : ‖Complex.I / (τ : ℂ) * (v.1 : ℂ)‖ ≤ 1 / τ := by
    rw [norm_mul, norm_div]
    simp only [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  have hz' : WeightedBound U s m (C / τ)
      (fun p => (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • Z p) := by
    apply hz.mono_const
    calc
      _ ≤ (1 / τ) * C := mul_le_mul_of_nonneg_right hn hC
      _ = C / τ := by ring
  have hzs : ContDiffOn ℝ ∞ (fun p => (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • Z p) U := by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c := Complex.I / (τ : ℂ) * (v.1 : ℂ))).smul hZ
  change WeightedBound U s m (2 * C / τ)
    (fun p => coordDeriv v Z p + (Complex.I / (τ : ℂ) * (v.1 : ℂ)) • Z p)
  convert hd'.add hU.uniqueDiffOn hs.le (contDiffOn_coordDeriv_vector hU hZ v) hzs hz' using 1
  ring
lemma contDiffOn_dot {n : ℕ} {U : Set Base} {X Y : Field n}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (fun p => X p ⬝ᵥ Y p) U := by
  exact ContDiffOn.sum fun i _ => (contDiffOn_pi.mp hX i).mul (contDiffOn_pi.mp hY i)
lemma norm_firstDirection (i : Fin 3) : ‖firstDirection i‖ ≤ 1 := by
  fin_cases i <;> norm_num [firstDirection, dx, dy, Prod.norm_def]
lemma norm_secondDirection (i : Fin 3) : ‖secondDirection i‖ ≤ 1 := by
  fin_cases i <;> norm_num [secondDirection, dx, dy, Prod.norm_def]
lemma weighted_doubleTensor {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {Z : Field n} {τ s C : ℝ} {m : ℕ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s)
    (hC : 0 ≤ C) (hZ : ContDiffOn ℝ ∞ Z U) (hb : WeightedBound U s (m + 1) C Z) :
    WeightedBound U s m ((n : ℝ) * (2 ^ m * (2 * C / τ) * (2 * C / τ)))
      (doubleTensor τ Z) := by
  have hn : 0 ≤ (n : ℝ) * (2 ^ m * (2 * C / τ) * (2 * C / τ)) := by positivity
  apply WeightedBound.pi hU.uniqueDiffOn hs hn
  · intro i
    exact ((contDiffOn_dot (contDiffOn_gradientAmplitude hU hZ τ (firstDirection i))
      (contDiffOn_gradientAmplitude hU hZ τ (secondDirection i)))).div_const 2
  · intro i
    have ha := weighted_gradientAmplitude hU hτ hs hτs hC hZ hb _ (norm_firstDirection i)
    have hb' := weighted_gradientAmplitude hU hτ hs hτs hC hZ hb _ (norm_secondDirection i)
    have ha' := contDiffOn_gradientAmplitude hU hZ τ (firstDirection i)
    have hb'' := contDiffOn_gradientAmplitude hU hZ τ (secondDirection i)
    have hd := ha.dot hU.uniqueDiffOn hs.le (by positivity) (by positivity) ha' hb'' hb'
    have hh := hd.const_mul hU.uniqueDiffOn (contDiffOn_dot ha' hb'') (1 / 2 : ℂ)
    apply (hh.congr (fun p _ => by dsimp only [doubleTensor]; ring)).mono_const
    simp only [norm_div, norm_one, Complex.norm_ofNat, Fintype.card_fin] at *
    nlinarith
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.WeightedEstimates
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WeightedBound.mul_real {U : Set E} (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ}
    {f g : E → ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (2 ^ m * C * D) (fun x => f x * g x) := by
  intro j hj x hx
  calc
    _ ≤ s ^ j * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖) := by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n := j) (N := ∞) hf hg hU hx
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    _ ≤ 2 ^ j * C * D := weighted_binomial_bound hs hC hD j _ _
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun i hi => hbf i (hi.trans hj) x hx) (fun i hi => hbg i (hi.trans hj) x hx)
    _ ≤ _ := by gcongr; norm_num
lemma WeightedBound.dot_real {ι : Type*} [Fintype ι] {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C D : ℝ} {m : ℕ} {f g : E → ι → ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m ((Fintype.card ι : ℝ) * (2 ^ m * C * D))
      (fun x => dotProduct (f x) (g x)) := by
  have hfsm (i : ι) := contDiffOn_pi.mp hf i
  have hgsm (i : ι) := contDiffOn_pi.mp hg i
  have hh := WeightedBound.finset_sum hU hs Finset.univ (fun _ : ι => 2 ^ m * C * D)
    (fun i x => f x i * g x i) (fun i _ => (hfsm i).mul (hgsm i)) (fun i _ =>
      (hbf.component hU hs hC hf i).mul_real hU hs hC hD (hfsm i) (hgsm i)
        (hbg.component hU hs hD hg i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dotProduct] using hh
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.PhaseMean
lemma base_decomposition (v : Base) : v = v.1 • dx + v.2 • dy := by
  ext <;> simp [dx, dy]
lemma derivative_base_decomposition {n : ℕ} (F : RField n) (p v : Base) :
    coordDeriv v F p = v.1 • coordDeriv dx F p + v.2 • coordDeriv dy F p := by
  unfold coordDeriv
  conv_lhs => rw [base_decomposition v]
  simp only [map_add, map_smul]
lemma evaluate_realMetricTensor {n : ℕ} (F : RField n) (p v w : Base) :
    evaluate (realMetricTensor F p) v w = realMetric F v w p := by
  rw [realMetric, derivative_base_decomposition F p v, derivative_base_decomposition F p w]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  unfold evaluate
  simp only [realMetricTensor_apply, firstDirection, secondDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, realMetric]
  rw [dotProduct_comm (coordDeriv dy F p) (coordDeriv dx F p)]
  ring
lemma evaluate_realLinearizedTensor {n : ℕ} (F X : RField n) (p v w : Base) :
    evaluate (realLinearizedTensor F X p) v w = realLinearized F X v w p := by
  simp only [realLinearized, derivative_base_decomposition F p v,
    derivative_base_decomposition F p w, derivative_base_decomposition X p v,
    derivative_base_decomposition X p w]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  unfold evaluate
  simp only [realLinearizedTensor_apply, firstDirection, secondDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, realLinearized]
  ring
lemma realMetricTensor_comp {n : ℕ} {F : RField n} {χ : Base → Base} {p : Base}
    (hF : DifferentiableAt ℝ F (χ p)) (hχ : DifferentiableAt ℝ χ p) :
    realMetricTensor (F ∘ χ) p = pullbackField χ p (realMetricTensor F (χ p)) := by
  ext i
  rw [realMetricTensor_apply]
  change realMetric (F ∘ χ) (firstDirection i) (secondDirection i) p =
    evaluate (realMetricTensor F (χ p))
      (fderiv ℝ χ p (firstDirection i)) (fderiv ℝ χ p (secondDirection i))
  rw [evaluate_realMetricTensor]
  simp only [realMetric, coordDeriv, fderiv_comp p hF hχ, ContinuousLinearMap.comp_apply]
lemma realLinearizedTensor_comp {n : ℕ} {F X : RField n} {χ : Base → Base} {p : Base}
    (hF : DifferentiableAt ℝ F (χ p)) (hX : DifferentiableAt ℝ X (χ p))
    (hχ : DifferentiableAt ℝ χ p) :
    realLinearizedTensor (F ∘ χ) (X ∘ χ) p =
      pullbackField χ p (realLinearizedTensor F X (χ p)) := by
  ext i
  rw [realLinearizedTensor_apply]
  change realLinearized (F ∘ χ) (X ∘ χ) (firstDirection i) (secondDirection i) p =
    evaluate (realLinearizedTensor F X (χ p))
      (fderiv ℝ χ p (firstDirection i)) (fderiv ℝ χ p (secondDirection i))
  rw [evaluate_realLinearizedTensor]
  simp only [realLinearized, coordDeriv, fderiv_comp p hF hχ, fderiv_comp p hX hχ,
    ContinuousLinearMap.comp_apply]
lemma realOsc_comp {n : ℕ} (τ : ℝ) (Z : Field n) (χ : Base → Base) :
    realOsc τ Z ∘ χ = QuadraticMean.displacement τ (fun p => (χ p).1) (Z ∘ χ) := by
  funext p
  rw [realOsc_eq_displacement]
  rfl
lemma realLinearized_residual_comp {n : ℕ} {F X : RField n} {χ : Base → Base}
    (H : Base → PhaseMean.Tensor) {p : Base} (hF : DifferentiableAt ℝ F (χ p))
    (hX : DifferentiableAt ℝ X (χ p)) (hχ : DifferentiableAt ℝ χ p) :
    realLinearizedTensor (F ∘ χ) (X ∘ χ) p - pullbackField χ p (H (χ p)) =
      pullbackField χ p (realLinearizedTensor F X (χ p) - H (χ p)) := by
  rw [realLinearizedTensor_comp hF hX hχ, map_sub]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes (Base dx dy)
open ClosedSurfaceR4.QuadraticMean (realMode)
open ClosedSurfaceR4.RealModes (base_decomposition)
public abbrev ComplexTensor := Fin 3 → ℂ
public def complexEvaluate (A : ComplexTensor) (v w : Base) : ℂ :=
  A 0 * (v.1 : ℂ) * (w.1 : ℂ) +
    A 1 * ((v.1 : ℂ) * (w.2 : ℂ) + (v.2 : ℂ) * (w.1 : ℂ)) +
    A 2 * (v.2 : ℂ) * (w.2 : ℂ)
public def complexPullback (J : Base →L[ℝ] Base) : ComplexTensor →L[ℂ] ComplexTensor :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A i => complexEvaluate A (J (firstDirection i)) (J (secondDirection i))
    map_add' := by intro A B; ext i; simp only [complexEvaluate, Pi.add_apply]; ring
    map_smul' := by intro c A; ext i; simp only [complexEvaluate, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring }
public def complexPullbackField (χ : Base → Base) (p : Base) : ComplexTensor →L[ℂ] ComplexTensor :=
  complexPullback (fderiv ℝ χ p)
lemma complexPullback_apply (J : Base →L[ℝ] Base) (A : ComplexTensor) (i : Fin 3) :
    complexPullback J A i = complexEvaluate A (J (firstDirection i)) (J (secondDirection i)) := rfl
lemma complexEvaluate_pullback (J : Base →L[ℝ] Base) (A : ComplexTensor) (v w : Base) :
    complexEvaluate (complexPullback J A) v w = complexEvaluate A (J v) (J w) := by
  have hv : J v = v.1 • J dx + v.2 • J dy := by
    conv_lhs => rw [base_decomposition v]
    simp only [map_add, map_smul]
  have hw : J w = w.1 • J dx + w.2 • J dy := by
    conv_lhs => rw [base_decomposition w]
    simp only [map_add, map_smul]
  rw [hv, hw]
  simp only [complexEvaluate, complexPullback_apply, firstDirection, secondDirection,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring
lemma complexPullback_comp (J K : Base →L[ℝ] Base) (A : ComplexTensor) :
    complexPullback J (complexPullback K A) = complexPullback (K.comp J) A := by
  ext i
  rw [complexPullback_apply, complexEvaluate_pullback, complexPullback_apply]
  rfl
lemma complexPullback_id (A : ComplexTensor) :
    complexPullback (ContinuousLinearMap.id ℝ Base) A = A := by
  ext i
  fin_cases i <;> simp [complexPullback_apply, complexEvaluate, firstDirection,
    secondDirection, dx, dy]
lemma realPart_complexPullback (J : Base →L[ℝ] Base) (A : ComplexTensor) :
    ClosedSurfaceR4.QuadraticMean.realPart (complexPullback J A) = pullback J (ClosedSurfaceR4.QuadraticMean.realPart A) := by
  ext i
  change (complexEvaluate A _ _).re = evaluate (ClosedSurfaceR4.QuadraticMean.realPart A) _ _
  simp [complexEvaluate, evaluate, ClosedSurfaceR4.QuadraticMean.realPart, Complex.mul_re]
lemma realMode_complexPullback (J : Base →L[ℝ] Base) (A : ComplexTensor) (θ : ℝ) :
    realMode θ (complexPullback J A) = pullback J (realMode θ A) := by
  unfold realMode
  rw [← map_smul, realPart_complexPullback]
lemma complexPullbackField_inverse {χ e : Base → Base} {p : Base}
    (hχ : DifferentiableAt ℝ χ p) (he : DifferentiableAt ℝ e (χ p))
    (hinv : e ∘ χ =ᶠ[nhds p] id) (A : ComplexTensor) :
    complexPullbackField χ p (complexPullbackField e (χ p) A) = A := by
  unfold complexPullbackField
  rw [complexPullback_comp, ← fderiv_comp p he hχ,
    hinv.fderiv_eq, fderiv_id, complexPullback_id]
lemma oscillating_pullback_inverse {χ e : Base → Base} {p : Base}
    (hχ : DifferentiableAt ℝ χ p) (he : DifferentiableAt ℝ e (χ p))
    (hinv : e ∘ χ =ᶠ[nhds p] id) (A : ComplexTensor) (θ : ℝ) :
    pullbackField χ p (realMode θ (complexPullbackField e (χ p) A)) = realMode θ A := by
  change pullback (fderiv ℝ χ p) _ = _
  rw [← realMode_complexPullback]
  exact congrArg (realMode θ) (complexPullbackField_inverse hχ he hinv A)
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes (Base Field coordDeriv)
lemma contDiffOn_complexEvaluate {U : Set Base} {A : Base → ComplexTensor}
    {v w : Base → Base} (hA : ContDiffOn ℝ ∞ A U) (hv : ContDiffOn ℝ ∞ v U)
    (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun p => complexEvaluate (A p) (v p) (w p)) U := by
  have hvc := Complex.ofRealCLM.contDiff.comp_contDiffOn hv.fst
  have hvd := Complex.ofRealCLM.contDiff.comp_contDiffOn hv.snd
  have hwc := Complex.ofRealCLM.contDiff.comp_contDiffOn hw.fst
  have hwd := Complex.ofRealCLM.contDiff.comp_contDiffOn hw.snd
  have h0 := ((contDiffOn_pi.mp hA 0).mul hvc).mul hwc
  have h1 := (contDiffOn_pi.mp hA 1).mul ((hvc.mul hwd).add (hvd.mul hwc))
  have h2 := ((contDiffOn_pi.mp hA 2).mul hvd).mul hwd
  exact (h0.add h1).add h2
lemma contDiffOn_complexPullbackField_apply {U : Set Base} (hU : IsOpen U)
    {A : Base → ComplexTensor} {e : Base → Base}
    (hA : ContDiffOn ℝ ∞ A U) (he : ContDiffOn ℝ ∞ e U) :
    ContDiffOn ℝ ∞ (fun p => complexPullbackField e p (A p)) U := by
  apply contDiffOn_pi.mpr
  intro i
  exact contDiffOn_complexEvaluate hA
    (ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU he (firstDirection i))
    (ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU he (secondDirection i))
public def coordinateTarget (e : Base → Base) (A : Base → ComplexTensor) : Base → ComplexTensor :=
  fun p => complexPullbackField e p (A (e p))
lemma contDiffOn_coordinateTarget {U V : Set Base} (hV : IsOpen V)
    {A : Base → ComplexTensor} {e : Base → Base}
    (hA : ContDiffOn ℝ ∞ A U) (he : ContDiffOn ℝ ∞ e V) (heU : Set.MapsTo e V U) :
    ContDiffOn ℝ ∞ (coordinateTarget e A) V :=
  contDiffOn_complexPullbackField_apply hV (hA.comp he heU) he
end ClosedSurfaceR4.PhaseMean
end
end
end OAI
section
open Bundle Manifold
open scoped ContDiff Topology
open OMA.S_mo_78026 (Plane Space I₂ I₄)
universe u
private theorem mo78026_shrink
    (h : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
      (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
      ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
        (∀ p, Function.Injective (mfderiv I₂ I₄ F p)) ∧
        ∀ p (v w : TangentSpace I₂ p),
          inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)) :
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
      (∀ p, Function.Injective (mfderiv I₂ I₄ F p)) ∧
      ∀ p (v w : TangentSpace I₂ p),
        inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w := by
  have : Small.{0} M := by
    obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis M
    have hinj : Function.Injective (fun p : M => {U : B | p ∈ U.val}) := by
      intro p q hpq
      by_contra hne
      obtain ⟨V, W, hVopen, _, hpV, hqW, hdisj⟩ := t2_separation hne
      obtain ⟨U, hUB, hpU, hUV⟩ := hBbasis.isOpen_iff.mp hVopen p hpV
      have hmem : (⟨U, hUB⟩ : B) ∈ {U : B | p ∈ U.val} := hpU
      dsimp only at hpq; rw [hpq] at hmem
      exact Set.disjoint_left.mp hdisj (hUV hmem) hqW
    have : Countable B := hBcount.to_subtype
    exact small_of_injective hinj
  let e : M ≃ Shrink.{0} M := equivShrink M
  letI tS : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced e.symm inferInstance
  let he : M ≃ₜ Shrink.{0} M :=
    { e with
      continuous_toFun := continuous_induced_rng.mpr (by
        convert (continuous_id : Continuous (id : M → M)) using 1
        funext x; exact e.symm_apply_apply x)
      continuous_invFun := continuous_induced_dom }
  have : T2Space (Shrink.{0} M) := he.symm.isEmbedding.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := he.symm.isEmbedding.secondCountableTopology
  have : CompactSpace (Shrink.{0} M) := he.compactSpace
  letI cS : ChartedSpace Plane (Shrink.{0} M) :=
    { atlas := (fun φ : OpenPartialHomeomorph M Plane => he.symm.toOpenPartialHomeomorph.trans φ) '' atlas Plane M
      chartAt := fun x => he.symm.toOpenPartialHomeomorph.trans (chartAt Plane (e.symm x))
      mem_chart_source := fun x => ⟨trivial, mem_chart_source Plane (e.symm x)⟩
      chart_mem_atlas := fun x => ⟨chartAt Plane (e.symm x), chart_mem_atlas Plane (e.symm x), rfl⟩ }
  have hcm : ∀ {φ ψ : OpenPartialHomeomorph M Plane},
      (he.symm.toOpenPartialHomeomorph.trans φ).symm.trans (he.symm.toOpenPartialHomeomorph.trans ψ) =
        φ.symm.trans ψ := by
    intro φ ψ
    ext y
    · simp [
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]
    · simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
    · simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
  have : HasGroupoid (Shrink.{0} M) (contDiffGroupoid ∞ I₂) := by
    refine ⟨?_⟩
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    rw [hcm]
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ I₂) hφ hψ
  have : IsManifold I₂ ∞ (Shrink.{0} M) := ⟨⟩
  have hhe_smooth : ContMDiff I₂ I₂ ∞ (he : M → Shrink.{0} M) := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨he.continuous.continuousAt, ?_⟩
    rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, contDiffWithinAt_univ]
    refine (contDiffAt_id (x := extChartAt I₂ p p)).congr_of_eventuallyEq ?_
    have ht : (chartAt Plane p).target ∈ 𝓝 ((chartAt Plane p) p) :=
      (chartAt Plane p).open_target.mem_nhds (mem_chart_target Plane p)
    filter_upwards [ht] with y hy
    change (chartAt Plane (e.symm (e p))) (e.symm (e ((chartAt Plane p).symm y))) = y
    simp [(chartAt Plane p).right_inv hy]
  have hhe_symm_smooth : ContMDiff I₂ I₂ ∞ (he.symm : Shrink.{0} M → M) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨he.symm.continuous.continuousAt, ?_⟩
    rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, contDiffWithinAt_univ]
    refine (contDiffAt_id (x := extChartAt I₂ x x)).congr_of_eventuallyEq ?_
    have ht : (chartAt Plane (e.symm x)).target ∈ 𝓝 ((chartAt Plane (e.symm x)) (e.symm x)) :=
      (chartAt Plane (e.symm x)).open_target.mem_nhds (mem_chart_target Plane (e.symm x))
    filter_upwards [ht] with y hy
    change (chartAt Plane (e.symm x)) (e.symm (he ((chartAt Plane (e.symm x)).symm y))) = y
    simp [he, (chartAt Plane (e.symm x)).right_inv hy]
  have htcc : ∀ (a b y : Shrink.{0} M),
      tangentCoordChange I₂ a b y = tangentCoordChange I₂ (e.symm a) (e.symm b) (e.symm y) := by
    intro a b y
    have hch : ∀ z : Shrink.{0} M, (chartAt Plane z : Shrink.{0} M → Plane) = (chartAt Plane (e.symm z)) ∘ e.symm := fun _ => rfl
    have hchs : ∀ z : Shrink.{0} M, ((chartAt Plane z).symm : Plane → Shrink.{0} M) = e ∘ (chartAt Plane (e.symm z)).symm := fun _ => rfl
    simp only [tangentCoordChange, tangentBundleCore_coordChange, achart, extChartAt,
      I₂, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, id_eq, Function.comp_def, hch, hchs]
    congr 1; funext z
    exact congrArg (chartAt Plane (e.symm b)) (e.symm_apply_apply _)
  let g' : ContMDiffRiemannianMetric I₂ ∞ Plane (fun x : Shrink.{0} M ↦ TangentSpace I₂ x) :=
    { inner := fun x => g.inner (e.symm x)
      symm := fun x v w => g.symm (e.symm x) v w
      pos := fun x v hv => g.pos (e.symm x) v hv
      isVonNBounded := fun x => g.isVonNBounded (e.symm x)
      contMDiff := by
        intro x
        refine (contMDiffAt_section (IB := I₂) (n := ∞) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
          (E := fun y : Shrink.{0} M => TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ) x).mpr ?_
        have hgp := (contMDiffAt_section (IB := I₂) (n := ∞) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
          (E := fun q : M => TangentSpace I₂ q →L[ℝ] TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).mp
          (g.contMDiff (e.symm x))
        refine (hgp.comp x (hhe_symm_smooth x)).congr_of_eventuallyEq ?_
        have hmem : (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
            (fun y : Shrink.{0} M => TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ) x).baseSet ∈ 𝓝 x :=
          (trivializationAt _ _ x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x)
        filter_upwards [hmem] with y hy
        ext v w
        simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          ContinuousLinearMap.comp_apply, Function.comp_apply]
        have hys : y ∈ (chartAt Plane x).source := by
          have : y ∈ (trivializationAt Plane (TangentSpace I₂) x).baseSet := hy.1
          simpa only [TangentBundle.trivializationAt_baseSet] using this
        have hys' : e.symm y ∈ (chartAt Plane (e.symm x)).source := hys.2
        have hsym : ∀ u : Plane,
            (trivializationAt Plane (TangentSpace I₂) x).symmL ℝ y u =
            (trivializationAt Plane (TangentSpace I₂) (e.symm x)).symmL ℝ (e.symm y) u := by
          intro u
          rw [TangentBundle.symmL_trivializationAt_eq_core hys,
              TangentBundle.symmL_trivializationAt_eq_core hys']
          exact congrFun (congrArg DFunLike.coe (htcc x y y)) u
        have hclm : ∀ L : TangentSpace I₂ y →L[ℝ] ℝ,
            (trivializationAt (Plane →L[ℝ] ℝ) (fun z : Shrink.{0} M => TangentSpace I₂ z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y L =
            (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y) L := by
          intro L
          ext u
          have h1 : y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun z : Shrink.{0} M => TangentSpace I₂ z →L[ℝ] ℝ) x).baseSet := hy.2
          have h2 : e.symm y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).baseSet := ⟨hys', trivial⟩
          rw [Trivialization.continuousLinearMapAt_apply, Trivialization.continuousLinearMapAt_apply,
              Trivialization.coe_linearMapAt_of_mem _ h1, Trivialization.coe_linearMapAt_of_mem _ h2]
          simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
            ContinuousLinearMap.comp_apply, hsym]
          rfl
        rw [hclm]
        change ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y)
          (g.inner (e.symm y) ((trivializationAt Plane (TangentSpace I₂) x).symmL ℝ y v))) w =
          ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y)
          (g.inner (e.symm y) ((trivializationAt Plane (TangentSpace I₂) (e.symm x)).symmL ℝ (e.symm y) v))) w
        rw [hsym] }
  obtain ⟨F', hF's, hF'i, hF'iso⟩ := h (Shrink.{0} M) g'
  have hmf : ∀ p : M, mfderiv I₂ I₄ (F' ∘ he) p = mfderiv I₂ I₄ F' (he p) := by
    intro p
    rw [mfderiv_comp p (hF's.mdifferentiable (by simp) (he p)) (hhe_smooth.mdifferentiable (by simp) p)]
    have hid : mfderiv I₂ I₂ he p = ContinuousLinearMap.id ℝ Plane := by
      have heq : writtenInExtChartAt I₂ I₂ p he =ᶠ[𝓝 (extChartAt I₂ p p)] id := by
        have ht : (chartAt Plane p).target ∈ 𝓝 ((chartAt Plane p) p) :=
          (chartAt Plane p).open_target.mem_nhds (mem_chart_target Plane p)
        filter_upwards [ht] with y hy
        change (chartAt Plane (e.symm (e p))) (e.symm (e ((chartAt Plane p).symm y))) = y
        simp [(chartAt Plane p).right_inv hy]
      have hmd : MDifferentiableAt I₂ I₂ (he : M → Shrink.{0} M) p :=
        hhe_smooth.mdifferentiable (by simp) p
      have hfd : fderivWithin ℝ (writtenInExtChartAt I₂ I₂ p (he : M → Shrink.{0} M))
          (Set.range (I₂ : Plane → Plane)) (extChartAt I₂ p p) = ContinuousLinearMap.id ℝ Plane := by
        rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, fderivWithin_univ]
        exact ((hasFDerivAt_id _).congr_of_eventuallyEq heq).fderiv
      exact (show HasMFDerivAt I₂ I₂ (he : M → Shrink.{0} M) p (ContinuousLinearMap.id ℝ Plane) from ⟨hmd.continuousAt, by rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id]; exact hasFDerivWithinAt_univ.mpr ((hasFDerivAt_id _).congr_of_eventuallyEq heq)⟩).mfderiv
    rw [hid]
    ext v; rfl
  refine ⟨F' ∘ he, hF's.comp hhe_smooth, fun p => by rw [hmf]; exact hF'i (he p),
    fun p v w => by rw [hmf]; exact (hF'iso (he p) v w).trans (congrArg (fun q => g.inner q v w) (e.symm_apply_apply p))⟩

end

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m1 : Prop := ∀ {h : ℝ}, 0 < h → ∀ (s : Finset OAI.ClosedSurfaceR4.PhaseGrid.Index) (x : OAI.ClosedSurfaceR4.PhaseGrid.Base), {a ∈ s | x ∈ tsupport (OAI.ClosedSurfaceR4.PhaseGrid.cutoff h a)}.card ≤ 36
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1
def H1 : Prop := OAI.SM.m1
def H2 : Prop := OAI.SM.m1 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → type_of% @OMA.S_mo_78026.main :=
  fun h1 h2 M _ _ _ _ _ _ _ g => mo78026_shrink (h2 h1) M g
end OMA.R_mo_78026_R1
end
